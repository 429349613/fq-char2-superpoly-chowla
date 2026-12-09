import SuperPolyChar2.Part32d1aAxisSubgroupsAndCrossColl

/-!
# Frontier 5A-2 — Part 35a1: Uniform Moving-Shift Direction Selection & Case A Cross-Collision

This module provides the two shift-uniform upgrades to `Part32c1` and `Part32d1a` needed for
arbitrary moving shifts (`∀ i, (h i).natDegree < n`) over every characteristic-2 finite field `K`:

1. **Uniform Moving-Shift Direction Selection (`exists_generic_directions_unif`)**:
   - `r0TargetUnif d k n = O(log(k^2 * n + d^2 * k^3 + d))` (completely independent of `h`).
   - Excludes `S_shift = ⋃_{i₁ ≠ i₂} {p ∈ monicIrred(r₀) : p ∣ h i₁ + h i₂}` (`|S_shift| ≤ k^2 * n`),
     guaranteeing `¬ (π_j ∣ h i₁ + h i₂)` (hence `axisD (π_j) (h i₁ + h i₂) ≠ 0`) and all `2×2`
     and `3×3` determinants nonzero.
2. **Moving-Shift Cross-Collision Bound (`cross_collision_avg_le_unif`)**:
   - Drops all `Hmax` constraints (`hHlt`, `hr0H`, `hh_H`).
   - Replaces Case A (`ε₁ = ε₂, i₁ ≠ i₂`) by a union bound over large primes
     `P ∣ axisD π_j (h i₁ + h i₂)` (`deg P > j₀`, at most `dD` primes) combined with
     `Part32d.prob_axisD_le`, preserving the exact `(k * 2^j)^2 * dD * q^{-j₀}` density bound.
-/

namespace SuperPolyChar2.Part35

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2D
open SuperPolyChar2.Part32a
open SuperPolyChar2.Part32b
open SuperPolyChar2.Part32c
open SuperPolyChar2.Part32d
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (degreeLT F n) := fintypeDegreeLTK F n

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n

/-! ## Section 1: Uniform Moving-Shift Direction Selection (`exists_generic_directions_unif`) -/

/-- Shift-independent target irreducible degree `r₀^{unif}(d, k, n) = O(log(k^2 n + d^2 k^3 + d))`,
parity-adjusted so `r₀ ≡ 1 (mod 2)` if `n` is even and `0 (mod 2)` if `n` is odd. -/
def r0TargetUnif (d k n : ℕ) : ℕ :=
  let base := 2 * (Nat.log 2 (k ^ 2 * n + d ^ 2 * k ^ 3 + d + 1) + 1) + 12
  if base % 2 == (if decide (Even n) then 1 else 0) then base else base + 1

theorem r0TargetUnif_parity (d k n : ℕ) :
    r0TargetUnif d k n % 2 = if decide (Even n) then 1 else 0 := by
  unfold r0TargetUnif
  set base := 2 * (Nat.log 2 (k ^ 2 * n + d ^ 2 * k ^ 3 + d + 1) + 1) + 12
  cases hb : decide (Even n)
  · dsimp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h : base % 2 = 0
    · simp [h]
    · simp [beq_iff_eq, h]; omega
  · dsimp only [↓reduceIte]
    by_cases h : base % 2 = 1
    · simp [h]
    · simp [beq_iff_eq, h]; omega

theorem r0TargetUnif_ge_base (d k n : ℕ) :
    2 * (Nat.log 2 (k ^ 2 * n + d ^ 2 * k ^ 3 + d + 1) + 1) + 12 ≤ r0TargetUnif d k n := by
  unfold r0TargetUnif; dsimp only; split_ifs <;> omega

theorem r0TargetUnif_le_base_add_one (d k n : ℕ) :
    r0TargetUnif d k n ≤ 2 * (Nat.log 2 (k ^ 2 * n + d ^ 2 * k ^ 3 + d + 1) + 1) + 13 := by
  unfold r0TargetUnif; dsimp only; split_ifs <;> omega

/-- Uniform moving-shift irreducible count lower bound:
`k^2 * n + d^2 * k^3 + d < I_q(r0TargetUnif d k n)`. -/
theorem card_monicIrred_r0TargetUnif_gt {d k n : ℕ} (_hd : 1 ≤ d) (_hk : 1 ≤ k) (_hn : 1 ≤ n) :
    k ^ 2 * n + d ^ 2 * k ^ 3 + d < Iq K (r0TargetUnif d k n) := by
  set r0 := r0TargetUnif d k n
  set M := k ^ 2 * n + d ^ 2 * k ^ 3 + d + 1
  set c := Nat.log 2 M + 1
  have hr0_ge : 2 * c + 12 ≤ r0 := r0TargetUnif_ge_base d k n
  have hr0_le : r0 ≤ 2 * c + 13 := r0TargetUnif_le_base_add_one d k n
  have hr0_pos : 1 ≤ r0 := by omega
  have hM_lt : M < 2 ^ c := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  have hc_le : c ≤ 2 ^ c := le_of_lt Nat.lt_two_pow_self
  have h1_pow : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  have h2r0_lt : 2 * r0 < 2 ^ (c + 12) := by
    have h1 : 2 * r0 ≤ 4 * c + 26 := by omega
    have h2 : 4 * c + 26 ≤ 30 * 2 ^ c := by omega
    have h3 : 30 * 2 ^ c < 2 ^ 12 * 2 ^ c := Nat.mul_lt_mul_of_pos_right (by decide : 30 < 2 ^ 12) (by omega)
    have h4 : 2 ^ 12 * 2 ^ c = 2 ^ (c + 12) := by rw [← pow_add, add_comm]
    omega
  have hpow_ge : 2 ^ (c + 12) * 2 ^ c ≤ qK K ^ r0 := by
    have h1 : 2 ^ (c + 12) * 2 ^ c = 2 ^ (2 * c + 12) := by rw [← pow_add]; congr 1; ring
    rw [h1]
    calc 2 ^ (2 * c + 12) ≤ 2 ^ r0 := Nat.pow_le_pow_right (by decide) hr0_ge
      _ ≤ qK K ^ r0 := Nat.pow_le_pow_left (two_le_qK (K := K)) r0
  have hstrict : 2 * r0 * (M - 1) < qK K ^ r0 := by
    calc 2 * r0 * (M - 1)
        ≤ 2 * r0 * 2 ^ c := Nat.mul_le_mul_left _ (by omega)
      _ < 2 ^ (c + 12) * 2 ^ c := Nat.mul_lt_mul_of_pos_right h2r0_lt (by omega)
      _ ≤ qK K ^ r0 := hpow_ge
  have hlow := Iq_lower_bound (K := K) hr0_pos
  have hmul_lt : 2 * r0 * (M - 1) < 2 * r0 * Iq K r0 := by
    calc 2 * r0 * (M - 1) < qK K ^ r0 := hstrict
      _ ≤ 2 * (r0 * Iq K r0) := hlow
      _ = 2 * r0 * Iq K r0 := by ring
  have hlt := Nat.lt_of_mul_lt_mul_left hmul_lt
  dsimp only [M] at hlt
  omega

theorem axisD_ne_zero_of_not_dvd {π G : K[X]} (hπi : Irreducible π) (hndvd : ¬ (π ∣ G)) :
    axisD π G ≠ 0 := by
  intro h0
  have hid := axis_frob_identity π G
  rw [h0, zero_pow (by decide), mul_zero, add_zero] at hid
  have hPr : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπi
  obtain ⟨Q, hQ⟩ := hPr.dvd_of_dvd_pow ⟨G, hid.symm⟩
  apply hndvd
  refine ⟨Q ^ 2, ?_⟩
  apply mul_left_cancel₀ hπi.ne_zero
  rw [hid, hQ]; ring

private theorem axis3x3Det_unique_bad_irred_of_not_dvd {π₁ π₂ h₁ h₂ h₃ : K[X]}
    (h1m : π₁.Monic) (h1i : Irreducible π₁) (h2m : π₂.Monic) (h2i : Irreducible π₂)
    (h12 : π₁ ≠ π₂) (h13_ndvd : ¬ (π₁ ∣ h₃ + h₁))
    {p q : K[X]} (hpm : p.Monic) (hpi : Irreducible p) (hqm : q.Monic) (hqi : Irreducible q)
    (hp0 : axis3x3Det π₁ π₂ p h₁ h₂ h₃ = 0)
    (hq0 : axis3x3Det π₁ π₂ q h₁ h₂ h₃ = 0) : p = q := by
  set A : K[X] := axisDet π₁ π₂ * split1K (h₃ + h₁) + split1K π₁ * axisD π₂ (h₂ + h₁)
  set B : K[X] := axisDet π₁ π₂ * split0K (h₃ + h₁) + split0K π₁ * axisD π₂ (h₂ + h₁)
  have hlin : ∀ π : K[X], axis3x3Det π₁ π₂ π h₁ h₂ h₃ = A * split0K π + B * split1K π := fun π => by
    unfold axis3x3Det axisDet; rw [axisD_eq π (h₃ + h₁)]; dsimp only [A, B]; unfold axisDet; ring
  have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
    by_contra hboth; push Not at hboth
    have htwo : (2 : K[X]) = 0 := two_eq_zero_polyK
    have hcomb : split0K π₁ * A + split1K π₁ * B = axisDet π₁ π₂ * axisD π₁ (h₃ + h₁) := by
      dsimp only [A, B]; rw [axisD_eq π₁ (h₃ + h₁)]
      calc split0K π₁ * (axisDet π₁ π₂ * split1K (h₃ + h₁) + split1K π₁ * axisD π₂ (h₂ + h₁)) +
            split1K π₁ * (axisDet π₁ π₂ * split0K (h₃ + h₁) + split0K π₁ * axisD π₂ (h₂ + h₁))
          = axisDet π₁ π₂ * (split0K π₁ * split1K (h₃ + h₁) + split1K π₁ * split0K (h₃ + h₁)) +
            (2 : K[X]) * (split0K π₁ * split1K π₁ * axisD π₂ (h₂ + h₁)) := by ring
        _ = axisDet π₁ π₂ * (split0K π₁ * split1K (h₃ + h₁) + split1K π₁ * split0K (h₃ + h₁)) := by
            rw [htwo, zero_mul, add_zero]
    rw [hboth.1, hboth.2, mul_zero, mul_zero, add_zero] at hcomb
    have hdet_ne : axisDet π₁ π₂ ≠ 0 := axisDet_ne_zero_of_monic_irred_ne h1m h1i h2m h2i h12
    have hD_ne : axisD π₁ (h₃ + h₁) ≠ 0 := axisD_ne_zero_of_not_dvd h1i h13_ndvd
    exact mul_ne_zero hdet_ne hD_ne hcomb.symm
  rw [hlin p] at hp0; rw [hlin q] at hq0
  have hdet_zero : axisDet p q = 0 := by
    have htwo : (2 : K[X]) = 0 := two_eq_zero_polyK
    rcases hAB_ne with hA | hB
    · apply mul_left_cancel₀ hA; rw [mul_zero]
      unfold axisDet
      linear_combination split1K q * hp0 + split1K p * hq0 -
        (B * split1K p * split1K q) * htwo
    · apply mul_left_cancel₀ hB; rw [mul_zero]
      unfold axisDet
      linear_combination split0K q * hp0 + split0K p * hq0 -
        (A * split0K p * split0K q) * htwo
  by_contra hne
  exact axisDet_ne_zero_of_monic_irred_ne hpm hpi hqm hqi hne hdet_zero

omit [Fintype K] [CharP K 2] in
theorem card_irredSuppK_le_natDegree_35a {G : K[X]} (hG0 : G ≠ 0) :
    (irredSuppK G).card ≤ G.natDegree := by
  have hprod_dvd : (∏ P ∈ irredSuppK G, P) ∣ G := by
    refine Finset.prod_dvd_of_coprime ?_ (fun P hP => ((mem_irredSuppK_iff hG0).mp hP).2.2)
    intro P hP Q hQ hne
    exact (irreducible_of_mem_irredSuppK hP).coprime_iff_not_dvd.mpr (fun hd =>
      hne (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hP) (monic_of_mem_irredSuppK hQ)
        (prime_of_mem_irredSuppK hP) (prime_of_mem_irredSuppK hQ) hd))
  have hdeg_le := Polynomial.natDegree_le_of_dvd hprod_dvd hG0
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => monic_of_mem_irredSuppK hP)] at hdeg_le
  calc (irredSuppK G).card = ∑ _P ∈ irredSuppK G, 1 := by simp
    _ ≤ ∑ P ∈ irredSuppK G, P.natDegree :=
        Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP))
    _ ≤ G.natDegree := hdeg_le

/-- **Proposition 2.2 (`exists_generic_directions_unif`)**:
For all `d ≥ 1`, `k ≥ 1`, `n ≥ 1`, and EVERY injective moving-shift tuple `h : Fin k → K[X]` with
`∀ i, (h i).natDegree < n`, there exist `d` pairwise distinct monic irreducibles `π : Fin d → K[X]`
of degree `r0TargetUnif d k n` such that:
1. `∀ j, ∀ i₁ ≠ i₂, ¬ (π j ∣ h i₁ + h i₂)` (so `axisD (π j) (h i₁ + h i₂) ≠ 0`),
2. all pairwise `2×2` determinants `axisDet` are nonzero, and
3. all `3×3` determinants `axis3x3Det` (for distinct indices and distinct shifts) are nonzero. -/
theorem exists_generic_directions_unif {d k n : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (h : Fin k → K[X]) (hinj : Function.Injective h)
    (hh_lt : ∀ i, (h i).natDegree < n) :
    ∃ π : Fin d → K[X],
      (∀ j, (π j).Monic ∧ Irreducible (π j) ∧ (π j).natDegree = r0TargetUnif d k n) ∧
      Function.Injective π ∧
      (∀ j : Fin d, ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → ¬ (π j ∣ h i₁ + h i₂)) ∧
      (∀ a b : Fin d, a ≠ b → axisDet (π a) (π b) ≠ 0) ∧
      (∀ a b c : Fin d, a ≠ b → a ≠ c → b ≠ c →
        ∀ ia ib ic : Fin k, ia ≠ ib → ia ≠ ic → ib ≠ ic →
          axis3x3Det (π a) (π b) (π c) (h ia) (h ib) (h ic) ≠ 0) := by
  set r0 := r0TargetUnif d k n
  set Pset := monicIrredFinsetK K r0
  have hcard : k ^ 2 * n + d ^ 2 * k ^ 3 + d < Pset.card :=
    card_monicIrred_r0TargetUnif_gt (K := K) hd hk hn
  let Sshift : Finset K[X] := (univ : Finset (Fin k × Fin k)).biUnion (fun p =>
    if p.1 ≠ p.2 then Pset.filter (fun q => q ∣ h p.1 + h p.2) else ∅)
  have hshift_le : Sshift.card ≤ k ^ 2 * n := by
    refine Finset.card_biUnion_le.trans ?_
    have hterm : ∀ p : Fin k × Fin k,
        (if p.1 ≠ p.2 then Pset.filter (fun q => q ∣ h p.1 + h p.2) else ∅).card ≤ n := by
      rintro ⟨i₁, i₂⟩; dsimp only
      split_ifs with hne
      · have hG0 : h i₁ + h i₂ ≠ 0 := fun h0 => hne (hinj (add_eq_zero_iff_eq_polyK.mp h0))
        have hsub : Pset.filter (fun q => q ∣ h i₁ + h i₂) ⊆ irredSuppK (h i₁ + h i₂) := by
          intro q hq
          have hm := Finset.mem_filter.mp hq
          have hqm := mem_monicIrredFinsetK.mp hm.1
          exact (mem_irredSuppK_iff hG0).mpr ⟨hqm.1, hqm.2.2, hm.2⟩
        have hdeg : (h i₁ + h i₂).natDegree < n :=
          (Polynomial.natDegree_add_le _ _).trans_lt (max_lt (hh_lt i₁) (hh_lt i₂))
        exact ((Finset.card_le_card hsub).trans (card_irredSuppK_le_natDegree_35a hG0)).trans (le_of_lt hdeg)
      · simp
    calc _ ≤ ∑ _p : Fin k × Fin k, n := Finset.sum_le_sum (fun p _ => hterm p)
      _ = k ^ 2 * n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]; ring
  have hstep : ∀ m : ℕ, m ≤ d →
      ∃ π : Fin m → K[X],
        (∀ j, π j ∈ Pset) ∧
        Function.Injective π ∧
        (∀ j : Fin m, ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → ¬ (π j ∣ h i₁ + h i₂)) ∧
        (∀ a b c : Fin m, a ≠ b → a ≠ c → b ≠ c →
          ∀ ia ib ic : Fin k, ia ≠ ib → ia ≠ ic → ib ≠ ic →
            axis3x3Det (π a) (π b) (π c) (h ia) (h ib) (h ic) ≠ 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun a => Fin.elim0 a,
        fun j => Fin.elim0 j, fun a => Fin.elim0 a⟩
    | succ m ih =>
      intro hmd
      obtain ⟨π, hπmem, hπinj, hπndvd, hπ3⟩ := ih (by omega)
      let Sused : Finset K[X] := univ.image π
      let Idx := Fin m × Fin m × Fin k × Fin k × Fin k
      let Sbad3 : Finset K[X] := (univ : Finset Idx).biUnion (fun t =>
        let (a, b, ia, ib, ic) := t
        if a ≠ b ∧ ia ≠ ib ∧ ia ≠ ic ∧ ib ≠ ic then
          Pset.filter (fun p => axis3x3Det (π a) (π b) p (h ia) (h ib) (h ic) = 0)
        else ∅)
      have hused_le : Sused.card ≤ m := (Finset.card_image_le).trans (by simp)
      have hbad3_le : Sbad3.card ≤ m ^ 2 * k ^ 3 := by
        refine Finset.card_biUnion_le.trans ?_
        have hterm : ∀ t : Idx, (let (a, b, ia, ib, ic) := t
            if a ≠ b ∧ ia ≠ ib ∧ ia ≠ ic ∧ ib ≠ ic then
              Pset.filter (fun p => axis3x3Det (π a) (π b) p (h ia) (h ib) (h ic) = 0)
            else ∅).card ≤ 1 := by
          rintro ⟨a, b, ia, ib, ic⟩; dsimp only
          split_ifs with hc
          · obtain ⟨hab, _, hiac, _⟩ := hc
            refine Finset.card_le_one.mpr (fun p hp q hq => ?_)
            have hpm := mem_monicIrredFinsetK.mp (Finset.mem_filter.mp hp).1
            have hqm := mem_monicIrredFinsetK.mp (Finset.mem_filter.mp hq).1
            have ha := mem_monicIrredFinsetK.mp (hπmem a)
            have hb := mem_monicIrredFinsetK.mp (hπmem b)
            exact axis3x3Det_unique_bad_irred_of_not_dvd ha.1 ha.2.2 hb.1 hb.2.2
              (fun heq => hab (hπinj heq)) (hπndvd a ic ia hiac.symm)
              hpm.1 hpm.2.2 hqm.1 hqm.2.2 (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
          · simp
        calc _ ≤ ∑ _t : Idx, 1 := Finset.sum_le_sum (fun t _ => hterm t)
          _ = Fintype.card Idx := by simp
          _ = m ^ 2 * k ^ 3 := by
              simp only [Idx, Fintype.card_prod, Fintype.card_fin]; ring
      have hforb_lt : (Sused ∪ Sshift ∪ Sbad3).card < Pset.card := by
        have h1 : (Sused ∪ Sshift ∪ Sbad3).card ≤ m + k ^ 2 * n + m ^ 2 * k ^ 3 :=
          (Finset.card_union_le _ _).trans
            (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hused_le hshift_le)) hbad3_le)
        have hm_le : m ≤ d := by omega
        have h2 : m ^ 2 * k ^ 3 ≤ d ^ 2 * k ^ 3 :=
          Nat.mul_le_mul_right (k ^ 3) (Nat.pow_le_pow_left hm_le 2)
        omega
      obtain ⟨p_new, hp_mem, hp_nforb⟩ := Finset.exists_mem_notMem_of_card_lt_card hforb_lt
      have hp_nused : p_new ∉ Sused := fun hm =>
        hp_nforb (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
      have hp_nshift : p_new ∉ Sshift := fun hm =>
        hp_nforb (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
      have hp_nbad3 : p_new ∉ Sbad3 := fun hm =>
        hp_nforb (Finset.mem_union_right _ hm)
      let π' : Fin (m + 1) → K[X] := Fin.snoc π p_new
      have hπ'_mem : ∀ j : Fin (m + 1), π' j ∈ Pset :=
        Fin.lastCases (by simpa [π'] using hp_mem) (fun j => by simpa [π'] using hπmem j)
      have hπ'_inj : Function.Injective π' := by
        intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun _ => rfl) (fun j' hij' => ?_) j
          exfalso; simp only [π', Fin.snoc_last, Fin.snoc_castSucc] at hij'
          exact hp_nused (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hij'.symm⟩)
        · refine Fin.lastCases (fun hij' => ?_) (fun j' hij' => ?_) j
          · exfalso; simp only [π', Fin.snoc_last, Fin.snoc_castSucc] at hij'
            exact hp_nused (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hij'⟩)
          · simp only [π', Fin.snoc_castSucc] at hij'
            exact congrArg Fin.castSucc (hπinj hij')
      have hp_ndvd : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → ¬ (p_new ∣ h i₁ + h i₂) := by
        intro i₁ i₂ hne hdvd
        apply hp_nshift
        refine Finset.mem_biUnion.mpr ⟨(i₁, i₂), Finset.mem_univ _, ?_⟩
        dsimp only; rw [ite_eq_left hne]
        exact Finset.mem_filter.mpr ⟨hp_mem, hdvd⟩
      have hπ'_ndvd : ∀ j : Fin (m + 1), ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → ¬ (π' j ∣ h i₁ + h i₂) :=
        Fin.lastCases (by simpa [π'] using hp_ndvd) (fun j => by simpa [π'] using hπndvd j)
      have hlast_ne : ∀ (a b : Fin m), a ≠ b →
          ∀ (ia ib ic : Fin k), ia ≠ ib → ia ≠ ic → ib ≠ ic →
            axis3x3Det (π a) (π b) p_new (h ia) (h ib) (h ic) ≠ 0 := by
        intro a b hab ia ib ic h12 h13 h23 h0
        apply hp_nbad3
        refine Finset.mem_biUnion.mpr ⟨(a, b, ia, ib, ic), Finset.mem_univ _, ?_⟩
        dsimp only; rw [ite_eq_left ⟨hab, h12, h13, h23⟩]
        exact Finset.mem_filter.mpr ⟨hp_mem, h0⟩
      refine ⟨π', hπ'_mem, hπ'_inj, hπ'_ndvd, fun a b c => ?_⟩
      refine Fin.lastCases ?_ (fun a' => ?_) a
      · refine Fin.lastCases (fun hab => absurd rfl hab) (fun b' => ?_) b
        refine Fin.lastCases (fun _ hac => absurd rfl hac) (fun c' _ _ hbc ia ib ic h12 h13 h23 => ?_) c
        have hbc' : b' ≠ c' := fun heq => hbc (congrArg Fin.castSucc heq)
        simp only [π', Fin.snoc_last, Fin.snoc_castSucc]
        rw [← axis3x3Det_swap13 p_new (π b') (π c') (h ia) (h ib) (h ic)]
        exact hlast_ne c' b' hbc'.symm ic ib ia h23.symm h13.symm h12.symm
      · refine Fin.lastCases ?_ (fun b' => ?_) b
        · refine Fin.lastCases (fun _ _ hbc => absurd rfl hbc) (fun c' _ hac _ ia ib ic h12 h13 h23 => ?_) c
          have hac' : a' ≠ c' := fun heq => hac (congrArg Fin.castSucc heq)
          simp only [π', Fin.snoc_last, Fin.snoc_castSucc]
          rw [← axis3x3Det_swap23 (π a') p_new (π c') (h ia) (h ib) (h ic)]
          exact hlast_ne a' c' hac' ia ic ib h13 h12 h23.symm
        · refine Fin.lastCases ?_ (fun c' hab hac hbc ia ib ic h12 h13 h23 => ?_) c
          · intro hab _ _ ia ib ic h12 h13 h23
            have hab' : a' ≠ b' := fun heq => hab (congrArg Fin.castSucc heq)
            simp only [π', Fin.snoc_last, Fin.snoc_castSucc]
            exact hlast_ne a' b' hab' ia ib ic h12 h13 h23
          · have hab' : a' ≠ b' := fun heq => hab (congrArg Fin.castSucc heq)
            have hac' : a' ≠ c' := fun heq => hac (congrArg Fin.castSucc heq)
            have hbc' : b' ≠ c' := fun heq => hbc (congrArg Fin.castSucc heq)
            simp only [π', Fin.snoc_castSucc]
            exact hπ3 a' b' c' hab' hac' hbc' ia ib ic h12 h13 h23
  obtain ⟨π, hπmem, hπinj, hπndvd, hπ3⟩ := hstep d le_rfl
  refine ⟨π, fun j => ?_, hπinj, hπndvd, fun a b hab => ?_, hπ3⟩
  · have hm := mem_monicIrredFinsetK.mp (hπmem j)
    exact ⟨hm.1, hm.2.2, hm.2.1⟩
  · have ha := mem_monicIrredFinsetK.mp (hπmem a)
    have hb := mem_monicIrredFinsetK.mp (hπmem b)
    exact axisDet_ne_zero_of_monic_irred_ne ha.1 ha.2.2 hb.1 hb.2.2 (fun heq => hab (hπinj heq))

/-! ## Section 2: Moving-Shift Cross-Collision Bound (`cross_collision_avg_le_unif`) -/

private theorem card_degreeLTK_congr_le_qpow_sub_35a {mW j₀ : ℕ} {P : K[X]}
    (hPm : P.Monic) (hPj0 : j₀ < P.natDegree) (hj0mW : j₀ ≤ mW) (r : K[X]) :
    ((univ : Finset (degreeLT K mW)).filter (fun w => P ∣ w.1 - r)).card ≤ qK K ^ (mW - j₀) := by
  have h1 := card_degreeLTK_congr_le (K := K) (N := mW) hPm r
  have hq2 : 2 ≤ qK K := two_le_qK (K := K)
  by_cases hle : P.natDegree ≤ mW
  · have hdiv : qK K ^ mW / qK K ^ P.natDegree = qK K ^ (mW - P.natDegree) := by
      have hmul : qK K ^ mW = qK K ^ P.natDegree * qK K ^ (mW - P.natDegree) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hmul, Nat.mul_div_right _ (Nat.pow_pos qK_pos)]
    have hpow_le : qK K ^ (mW - P.natDegree) ≤ qK K ^ (mW - j₀ - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h1le : 1 ≤ qK K ^ (mW - j₀ - 1) := Nat.one_le_pow _ _ qK_pos
    have hmul2 : 2 * qK K ^ (mW - j₀ - 1) ≤ qK K ^ (mW - j₀) := by
      have hsucc : mW - j₀ = (mW - j₀ - 1) + 1 := by omega
      calc 2 * qK K ^ (mW - j₀ - 1) ≤ qK K * qK K ^ (mW - j₀ - 1) := Nat.mul_le_mul_right _ hq2
        _ = qK K ^ ((mW - j₀ - 1) + 1) := by rw [pow_succ, mul_comm]
        _ = qK K ^ (mW - j₀) := by rw [← hsucc]
    omega
  · push Not at hle
    have hlt : qK K ^ mW < qK K ^ P.natDegree := Nat.pow_lt_pow_right (by omega) hle
    have hdiv0 : qK K ^ mW / qK K ^ P.natDegree = 0 := Nat.div_eq_of_lt hlt
    have h1le : 1 ≤ qK K ^ (mW - j₀) := Nat.one_le_pow _ _ qK_pos
    omega

private theorem sum_listProd_axisSubgroups_35a {n mW d : ℕ} (j : Fin d)
    (π : Fin d → K[X]) (hπ0 : ∀ l, π l ≠ 0)
    (hdeg : ∀ l, (π l).natDegree + 2 * mW ≤ n + 1)
    (f : List (degreeLT K n) → ℝ) :
    let Ys := (List.finRange j.1).map (fun l =>
      axisSubgroupK (π ⟨l.1, Nat.lt_trans l.2 j.2⟩) (hdeg ⟨l.1, Nat.lt_trans l.2 j.2⟩))
    (∑ us ∈ listProd Ys, f us) =
      ∑ Ws : Fin j.1 → degreeLT K mW,
        f ((List.finRange j.1).map (fun l =>
          axisShiftEl (π ⟨l.1, Nat.lt_trans l.2 j.2⟩) (hdeg ⟨l.1, Nat.lt_trans l.2 j.2⟩) (Ws l))) := by
  have hgen : ∀ (t : ℕ) (πs : Fin t → K[X]) (h0 : ∀ l, πs l ≠ 0)
      (hd : ∀ l, (πs l).natDegree + 2 * mW ≤ n + 1) (g : List (degreeLT K n) → ℝ),
      (∑ us ∈ listProd ((List.finRange t).map (fun l => axisSubgroupK (πs l) (hd l))), g us) =
        ∑ Ws : Fin t → degreeLT K mW,
          g ((List.finRange t).map (fun l => axisShiftEl (πs l) (hd l) (Ws l))) := by
    intro t
    induction t with
    | zero =>
      intro πs _ _ g
      simp only [List.finRange_zero, List.map_nil, listProd, Finset.sum_singleton]
      have huniq : (univ : Finset (Fin 0 → degreeLT K mW)) = {Fin.elim0} := by
        ext W; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact Fin.elim0 i
      rw [huniq, Finset.sum_singleton]
    | succ t ih =>
      intro πs h0 hd g
      rw [List.finRange_succ, List.map_cons, sum_listProd_cons]
      rw [sum_axisSubgroupK_eq (h0 0) (hd 0)]
      have hmap_tail : ((List.finRange t).map Fin.succ).map (fun l => axisSubgroupK (πs l) (hd l)) =
          (List.finRange t).map (fun l => axisSubgroupK (πs l.succ) (hd l.succ)) := by
        rw [List.map_map]; rfl
      simp_rw [hmap_tail]
      have hinner : ∀ W₀ : degreeLT K mW,
          (∑ us ∈ listProd ((List.finRange t).map (fun l => axisSubgroupK (πs l.succ) (hd l.succ))),
            g (axisShiftEl (πs 0) (hd 0) W₀ :: us)) =
          ∑ Wt : Fin t → degreeLT K mW,
            g (axisShiftEl (πs 0) (hd 0) W₀ ::
              (List.finRange t).map (fun l => axisShiftEl (πs l.succ) (hd l.succ) (Wt l))) :=
        fun W₀ => ih (fun l => πs l.succ) (fun l => h0 l.succ) (fun l => hd l.succ)
          (fun us => g (axisShiftEl (πs 0) (hd 0) W₀ :: us))
      simp_rw [hinner]
      let e : (degreeLT K mW × (Fin t → degreeLT K mW)) ≃ (Fin (t + 1) → degreeLT K mW) :=
        { toFun := fun p i => Fin.cases p.1 p.2 i
          invFun := fun W => (W 0, fun l => W l.succ)
          left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
          right_inv := fun _ => funext fun i => by refine Fin.cases rfl (fun _ => rfl) i }
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ (fun ⟨W₀, Wt⟩ => ?_)
      congr 1
      simp only [List.map_cons, List.map_map]
      exact congrArg₂ List.cons rfl (List.map_congr_left (fun _ _ => rfl))
  exact hgen j.1 (fun l => π ⟨l.1, Nat.lt_trans l.2 j.2⟩)
    (fun l => hπ0 ⟨l.1, Nat.lt_trans l.2 j.2⟩)
    (fun l => hdeg ⟨l.1, Nat.lt_trans l.2 j.2⟩) f

/-- Probability that a uniform `D ∈ MonicDegK K dD` is divisible by a monic polynomial `P`
is at most `q^{-deg P}` (and `0` if `dD < deg P`). -/
private theorem probMonicDegK_dvd_le {dD : ℕ} {P : K[X]} (hPm : P.Monic) :
    probMonicDegK K dD (fun D => P ∣ D) ≤ (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  rw [probMonicDegK_eq_div]
  by_cases hle : P.natDegree ≤ dD
  · have hcard : ((univ : Finset (MonicDegK K dD)).filter (fun D => P ∣ D.1)).card ≤
        qK K ^ (dD - P.natDegree) := by
      let f : MonicDegK K dD → MonicDegK K (dD - P.natDegree) := fun D =>
        if h : P ∣ D.1 then
          ⟨D.1 /ₘ P, by
            have hmul : P * (D.1 /ₘ P) = D.1 := by
              have h1 := Polynomial.modByMonic_add_div D.1 P
              rw [(Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr h, zero_add] at h1; exact h1
            have hqm : (D.1 /ₘ P).Monic := by
              rw [Polynomial.Monic]
              have hlc := congrArg Polynomial.leadingCoeff hmul
              rw [Polynomial.leadingCoeff_mul, hPm.leadingCoeff, one_mul, D.2.1.leadingCoeff] at hlc
              exact hlc
            have hqd : (D.1 /ₘ P).natDegree = dD - P.natDegree := by
              have hd := congrArg Polynomial.natDegree hmul
              rw [Polynomial.natDegree_mul hPm.ne_zero hqm.ne_zero, D.2.2] at hd; omega
            exact ⟨hqm, hqd⟩⟩
        else ⟨Polynomial.X ^ (dD - P.natDegree), Polynomial.monic_X_pow _, Polynomial.natDegree_X_pow _⟩
      refine (Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_).trans_eq
        (by rw [Finset.card_univ, card_monicDegK])
      intro D₁ h1 D₂ h2 heq
      have m1 := (Finset.mem_filter.mp h1).2
      have m2 := (Finset.mem_filter.mp h2).2
      have hv := congrArg Subtype.val heq
      dsimp only [f] at hv
      rw [dite_eq_left m1, dite_eq_left m2] at hv
      dsimp only at hv
      have hm1 : P * (D₁.1 /ₘ P) = D₁.1 := by
        have h := Polynomial.modByMonic_add_div D₁.1 P
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr m1, zero_add] at h; exact h
      have hm2 : P * (D₂.1 /ₘ P) = D₂.1 := by
        have h := Polynomial.modByMonic_add_div D₂.1 P
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr m2, zero_add] at h; exact h
      exact Subtype.ext (by rw [← hm1, ← hm2, hv])
    calc (((univ : Finset (MonicDegK K dD)).filter (fun D => P ∣ D.1)).card : ℝ) / (qK K : ℝ) ^ dD
        ≤ ((qK K ^ (dD - P.natDegree) : ℕ) : ℝ) / (qK K : ℝ) ^ dD :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
          rw [Nat.cast_pow, zpow_neg, zpow_natCast]
          have hpow : (qK K : ℝ) ^ dD = (qK K : ℝ) ^ P.natDegree * (qK K : ℝ) ^ (dD - P.natDegree) := by
            rw [← pow_add, Nat.add_sub_of_le hle]
          rw [hpow]; field_simp [hqpos.ne']
  · push Not at hle
    have hemp : (univ : Finset (MonicDegK K dD)).filter (fun D => P ∣ D.1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro D hD
      have hdvd := (Finset.mem_filter.mp hD).2
      have := Polynomial.natDegree_le_of_dvd hdvd D.2.1.ne_zero
      rw [D.2.2] at this; omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

private theorem axisD_natDegree_le_dD_of_lt {n r₀ dD : ℕ} {π G : K[X]}
    (hπd : π.natDegree = r₀) (hodd : n + r₀ = 2 * dD + 1) (hGlt : G.natDegree < n) :
    (axisD π G).natDegree ≤ dD := by
  by_cases h0 : axisD π G = 0
  · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · have hprod_deg : (π * G).natDegree ≤ 2 * dD := by
      have := Polynomial.natDegree_mul_le (p := π) (q := G)
      rw [hπd] at this; omega
    have hderiv : (π * G).derivative = (axisD π G) ^ 2 := derivative_eq_split1K_sq (π * G)
    have hsq_deg : ((axisD π G) ^ 2).natDegree = 2 * (axisD π G).natDegree := by
      rw [Polynomial.natDegree_pow]
    have hle : ((π * G).derivative).natDegree ≤ (π * G).natDegree - 1 :=
      Polynomial.natDegree_derivative_le (π * G)
    rw [hderiv, hsq_deg] at hle
    omega

/-- Helper: avg of an indicator on `degreeLT K n` equals `probMonicDegK K n`. -/
private theorem avg_degLT_ind_eq_probMonicDegK {n : ℕ} (P : K[X] → Prop) :
    (1 / (Fintype.card (degreeLT K n) : ℝ)) *
      (∑ y : degreeLT K n, if P (monicOfDegLT (K := K) n y).1 then (1 : ℝ) else 0) =
      probMonicDegK K n P := by
  rw [probMonicDegK_eq_div, card_degreeLTK, Nat.cast_pow, one_div, inv_mul_eq_div]
  congr 1
  have hcard : (((univ : Finset (MonicDegK K n)).filter (fun F => P F.1)).card : ℝ) =
      ∑ F : MonicDegK K n, if P F.1 then (1 : ℝ) else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard]
  exact Fintype.sum_equiv (monicOfDegLT (K := K) n) _ _ (fun _ => rfl)

/-- Case A moving-shift pair cross-collision bound for a fixed shift `sh : degreeLT K n`:
`𝔼_{x ∈ V_n} 1[∃ P > j₀, P ∣ axisD π (F_x + h₁) ∧ P ∣ axisD π (F_x + h₂)] ≤ dD * q^{-j₀}`. -/
private theorem cross_collision_caseA_per_shift_le {n r₀ dD mW j₀ : ℕ} {π h₁ h₂ : K[X]}
    (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree = r₀)
    (hodd : n + r₀ = 2 * dD + 1) (hmW : dD + mW = n)
    (hh1 : h₁.natDegree < n) (hh2 : h₂.natDegree < n) (hndvd : ¬ (π ∣ h₁ + h₂))
    (sh : degreeLT K n) :
    (1 / (Fintype.card (degreeLT K n) : ℝ)) *
      ∑ x : degreeLT K n,
        (if ∃ P : K[X], P.Monic ∧ Irreducible P ∧ j₀ < P.natDegree ∧
            P ∣ axisD π ((monicOfDegLT (K := K) n (x + sh)).1 + h₁) ∧
            P ∣ axisD π ((monicOfDegLT (K := K) n (x + sh)).1 + h₂)
          then (1 : ℝ) else 0) ≤
      (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K))
  set B : K[X] := axisD π (h₁ + h₂)
  have hB0 : B ≠ 0 := axisD_ne_zero_of_not_dvd hπi hndvd
  have hBdeg : B.natDegree ≤ dD :=
    axisD_natDegree_le_dD_of_lt hπd hodd ((Polynomial.natDegree_add_le _ _).trans_lt (max_lt hh1 hh2))
  have hBcard : (irredSuppK B).card ≤ dD := (card_irredSuppK_le_natDegree_35a hB0).trans hBdeg
  set S_B := (irredSuppK B).filter (fun P => j₀ < P.natDegree)
  have hptx : ∀ x : degreeLT K n,
      (if ∃ P : K[X], P.Monic ∧ Irreducible P ∧ j₀ < P.natDegree ∧
          P ∣ axisD π ((monicOfDegLT (K := K) n (x + sh)).1 + h₁) ∧
          P ∣ axisD π ((monicOfDegLT (K := K) n (x + sh)).1 + h₂)
        then (1 : ℝ) else 0) ≤
        ∑ P ∈ S_B, (if P ∣ axisD π ((monicOfDegLT (K := K) n (x + sh)).1 + h₁) then (1 : ℝ) else 0) := by
    intro x
    by_cases hc : ∃ P : K[X], P.Monic ∧ Irreducible P ∧ j₀ < P.natDegree ∧
        P ∣ axisD π ((monicOfDegLT (K := K) n (x + sh)).1 + h₁) ∧
        P ∣ axisD π ((monicOfDegLT (K := K) n (x + sh)).1 + h₂)
    · rw [ite_eq_left hc]
      obtain ⟨P, hPm, hPi, hPj0, hd1, hd2⟩ := hc
      have hPB : P ∣ B := by
        have heq : B =
            axisD π ((monicOfDegLT (K := K) n (x + sh)).1 + h₁) +
            axisD π ((monicOfDegLT (K := K) n (x + sh)).1 + h₂) := by
          dsimp only [B]; rw [← axisD_add]; congr 1
          set F := (monicOfDegLT (K := K) n (x + sh)).1
          calc h₁ + h₂ = (F + F) + h₁ + h₂ := by rw [add_self_polyK, zero_add]
            _ = (F + h₁) + (F + h₂) := by ring
        rw [heq]; exact dvd_add hd1 hd2
      have hPmem : P ∈ S_B := Finset.mem_filter.mpr
        ⟨(mem_irredSuppK_iff hB0).mpr ⟨hPm, hPi, hPB⟩, hPj0⟩
      have hsingle := Finset.single_le_sum
        (f := fun Q => if Q ∣ axisD π ((monicOfDegLT (K := K) n (x + sh)).1 + h₁) then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hPmem
      rwa [ite_eq_left hd1] at hsingle
    · rw [ite_eq_right hc]
      exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  have hsum_step : (1 / (Fintype.card (degreeLT K n) : ℝ)) *
      ∑ x : degreeLT K n,
        (if ∃ P : K[X], P.Monic ∧ Irreducible P ∧ j₀ < P.natDegree ∧
            P ∣ axisD π ((monicOfDegLT (K := K) n (x + sh)).1 + h₁) ∧
            P ∣ axisD π ((monicOfDegLT (K := K) n (x + sh)).1 + h₂)
          then (1 : ℝ) else 0) ≤
      ∑ P ∈ S_B, probMonicDegK K n (fun F => P ∣ axisD π (F + h₁)) := by
    calc (1 / (Fintype.card (degreeLT K n) : ℝ)) *
          ∑ x : degreeLT K n,
            (if ∃ P : K[X], P.Monic ∧ Irreducible P ∧ j₀ < P.natDegree ∧
                P ∣ axisD π ((monicOfDegLT (K := K) n (x + sh)).1 + h₁) ∧
                P ∣ axisD π ((monicOfDegLT (K := K) n (x + sh)).1 + h₂)
              then (1 : ℝ) else 0)
        ≤ (1 / (Fintype.card (degreeLT K n) : ℝ)) *
          ∑ x : degreeLT K n, ∑ P ∈ S_B,
            (if P ∣ axisD π ((monicOfDegLT (K := K) n (x + sh)).1 + h₁) then (1 : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hptx x)) (by positivity)
      _ = ∑ P ∈ S_B, (1 / (Fintype.card (degreeLT K n) : ℝ)) *
            ∑ x : degreeLT K n,
              (if P ∣ axisD π ((monicOfDegLT (K := K) n (x + sh)).1 + h₁) then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm, Finset.mul_sum]
      _ = ∑ P ∈ S_B, probMonicDegK K n (fun F => P ∣ axisD π (F + h₁)) := by
          refine Finset.sum_congr rfl (fun P _ => ?_)
          rw [← avg_degLT_ind_eq_probMonicDegK (n := n) (fun F => P ∣ axisD π (F + h₁))]
          refine congrArg ((1 / (Fintype.card (degreeLT K n) : ℝ)) * ·) ?_
          refine Finset.sum_bij (fun x _ => x + sh) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => add_right_cancel h)
            (fun y _ => ⟨y - sh, Finset.mem_univ _, sub_add_cancel y sh⟩)
            (fun _ _ => rfl)
  calc _ ≤ ∑ P ∈ S_B, probMonicDegK K n (fun F => P ∣ axisD π (F + h₁)) := hsum_step
    _ ≤ ∑ P ∈ S_B, (qK K : ℝ) ^ (-(j₀ : ℤ)) := Finset.sum_le_sum (fun P hP => by
        have hPm := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
        have hPj0 := (Finset.mem_filter.mp hP).2
        calc probMonicDegK K n (fun F => P ∣ axisD π (F + h₁))
            ≤ probMonicDegK K dD (fun D => P ∣ D) :=
              prob_axisD_le hπm hπi hπd hodd hmW hh1 (fun D => P ∣ D)
          _ ≤ (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := probMonicDegK_dvd_le hPm
          _ ≤ (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
              rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
              exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (le_of_lt hPj0)))
    _ = (S_B.card : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans hBcard)
          (by positivity)

set_option maxHeartbeats 600000 in
/-- **Lemma 2.3 (`cross_collision_avg_le_unif`)**:
Moving-shift cross-collision density average over `(us, x)` is at most `(k * 2^j)^2 * dD * q^{-j₀}`,
with ZERO `Hmax` constraint (requiring only `∀ i, (h i).natDegree < n` and
`∀ i₁ ≠ i₂, ¬ (π j ∣ h i₁ + h i₂)`). -/
theorem cross_collision_avg_le_unif {k d n r₀ dD mW j₀ : ℕ} (j : Fin d)
    (hodd : n + r₀ = 2 * dD + 1) (hmW : dD + mW = n)
    (hj0mW : j₀ ≤ mW) (h2r0 : 2 * r₀ ≤ j₀)
    (h : Fin k → K[X]) (hh_lt : ∀ i, (h i).natDegree < n)
    (π : Fin d → K[X])
    (hπm : ∀ l, (π l).Monic) (hπi : ∀ l, Irreducible (π l)) (hπd : ∀ l, (π l).natDegree = r₀)
    (hπ_ndvd : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → ¬ (π j ∣ h i₁ + h i₂))
    (hdet2_ne : ∀ a b : Fin d, a ≠ b → axisDet (π a) (π b) ≠ 0) :
    let hdeg : ∀ l : Fin d, (π l).natDegree + 2 * mW ≤ n + 1 := fun l => by rw [hπd l]; omega
    let Ys := (List.finRange j.1).map (fun l =>
      axisSubgroupK (π ⟨l.1, Nat.lt_trans l.2 j.2⟩) (hdeg ⟨l.1, Nat.lt_trans l.2 j.2⟩))
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ∑ us ∈ listProd Ys, (1 / (Fintype.card (degreeLT K n) : ℝ)) *
        ∑ x : degreeLT K n,
          (if hlen : us.length = j.1 then
            (if hasCrossCollK (π j) h j₀ us hlen x then (1 : ℝ) else 0)
          else 0) ≤
      (((k * 2 ^ j.1 : ℕ) : ℝ) ^ 2) * (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
  intro hdeg Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hGpos : (0 : ℝ) < (Fintype.card (degreeLT K n) : ℝ) := by
    rw [card_degreeLTK, Nat.cast_pow]; exact pow_pos hqpos n
  have hprod_eq : (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod =
      ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 := by
    have hmap : Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ)) =
        List.replicate j.1 ((1 : ℝ) / (qK K : ℝ) ^ mW) := by
      dsimp only [Ys]; rw [List.map_map]
      refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
      simp only [List.getElem_map, List.getElem_replicate, Function.comp_apply]
      rw [subgroupCard_axisSubgroupK (hπm _).ne_zero (hdeg _), Nat.cast_pow]
    rw [hmap, List.prod_replicate]
  rw [hprod_eq, sum_listProd_axisSubgroups_35a j π (fun l => (hπm l).ne_zero) hdeg]
  let usOf : (Fin j.1 → degreeLT K mW) → List (degreeLT K n) := fun Ws =>
    (List.finRange j.1).map (fun l =>
      axisShiftEl (π ⟨l.1, Nat.lt_trans l.2 j.2⟩) (hdeg ⟨l.1, Nat.lt_trans l.2 j.2⟩) (Ws l))
  have husLen : ∀ Ws, (usOf Ws).length = j.1 := fun Ws => by simp [usOf]
  have hbit_eq : ∀ (Ws : Fin j.1 → degreeLT K mW) (ε : Fin j.1 → Bool),
      (bitShiftSum (usOf Ws) (ε ∘ Fin.cast (husLen Ws))).1 =
        ∑ l : Fin j.1, if ε l then π ⟨l.1, Nat.lt_trans l.2 j.2⟩ * (Ws l).1 ^ 2 else 0 := by
    intro Ws ε
    unfold bitShiftSum
    have hval : ∀ (s : Finset (Fin (usOf Ws).length)) (g : Fin (usOf Ws).length → degreeLT K n),
        (∑ i ∈ s, g i).1 = ∑ i ∈ s, (g i).1 := fun s g => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih
    rw [hval]
    refine Fintype.sum_equiv (finCongr (husLen Ws)) _ _ (fun i => ?_)
    simp only [finCongr_apply, Function.comp_apply]
    have hilt : i.1 < j.1 := by have h1 := i.2; have h2 := husLen Ws; omega
    by_cases hε : ε (Fin.cast (husLen Ws) i) = true
    · simp only [hε, ↓reduceIte]
      have hget : ((usOf Ws)[i.1]'(i.2)).1 =
          π ⟨i.1, Nat.lt_trans hilt j.2⟩ * (Ws (Fin.cast (husLen Ws) i)).1 ^ 2 := by
        simp only [usOf, List.getElem_map, List.getElem_finRange, axisShiftEl]; rfl
      exact hget
    · simp [hε]
  let pairColl : ((Fin j.1 → Bool) × Fin k) → ((Fin j.1 → Bool) × Fin k) →
      (Fin j.1 → degreeLT K mW) → degreeLT K n → Prop := fun r₁ r₂ Ws x =>
    ∃ P : K[X], P.Monic ∧ Irreducible P ∧ j₀ < P.natDegree ∧
      P ∣ axisD (π j) ((monicOfDegLT (K := K) n (x + bitShiftSum (usOf Ws) (r₁.1 ∘ Fin.cast (husLen Ws)))).1 + h r₁.2) ∧
      P ∣ axisD (π j) ((monicOfDegLT (K := K) n (x + bitShiftSum (usOf Ws) (r₂.1 ∘ Fin.cast (husLen Ws)))).1 + h r₂.2)
  have hpair_bd : ∀ (r₁ r₂ : (Fin j.1 → Bool) × Fin k), r₁ ≠ r₂ →
      ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
        ∑ Ws : Fin j.1 → degreeLT K mW, (1 / (Fintype.card (degreeLT K n) : ℝ)) *
          ∑ x : degreeLT K n, (if pairColl r₁ r₂ Ws x then (1 : ℝ) else 0) ≤
        (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
    intro r₁ r₂ hne
    by_cases hεeq : r₁.1 = r₂.1
    · have hi_ne : r₁.2 ≠ r₂.2 := fun hi => hne (Prod.ext hεeq hi)
      have hperWs : ∀ Ws : Fin j.1 → degreeLT K mW,
          (1 / (Fintype.card (degreeLT K n) : ℝ)) *
            ∑ x : degreeLT K n, (if pairColl r₁ r₂ Ws x then (1 : ℝ) else 0) ≤
            (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := fun Ws => by
        have hrew : ∀ x : degreeLT K n,
            pairColl r₁ r₂ Ws x ↔
            (∃ P : K[X], P.Monic ∧ Irreducible P ∧ j₀ < P.natDegree ∧
              P ∣ axisD (π j) ((monicOfDegLT (K := K) n (x + bitShiftSum (usOf Ws) (r₁.1 ∘ Fin.cast (husLen Ws)))).1 + h r₁.2) ∧
              P ∣ axisD (π j) ((monicOfDegLT (K := K) n (x + bitShiftSum (usOf Ws) (r₁.1 ∘ Fin.cast (husLen Ws)))).1 + h r₂.2)) := by
          intro x; simp only [pairColl, hεeq]
        simp_rw [hrew]
        exact cross_collision_caseA_per_shift_le (hπm j) (hπi j) (hπd j) hodd hmW
          (hh_lt r₁.2) (hh_lt r₂.2) (hπ_ndvd r₁.2 r₂.2 hi_ne)
          (bitShiftSum (usOf Ws) (r₁.1 ∘ Fin.cast (husLen Ws)))
      have hcardW : (Fintype.card (Fin j.1 → degreeLT K mW) : ℝ) = ((qK K : ℝ) ^ mW) ^ j.1 := by
        rw [Fintype.card_fun, Fintype.card_fin, card_degreeLTK, Nat.cast_pow, Nat.cast_pow]
      calc ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
            ∑ Ws : Fin j.1 → degreeLT K mW, (1 / (Fintype.card (degreeLT K n) : ℝ)) *
              ∑ x : degreeLT K n, (if pairColl r₁ r₂ Ws x then (1 : ℝ) else 0)
          ≤ ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
            ∑ _Ws : Fin j.1 → degreeLT K mW, ((dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun Ws _ => hperWs Ws)) (by positivity)
        _ = (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardW, ← mul_assoc, ← mul_pow,
              one_div_mul_cancel (pow_ne_zero mW hqpos.ne'), one_pow, one_mul]
    · have hex_l0 : ∃ l₀ : Fin j.1, r₁.1 l₀ ≠ r₂.1 l₀ := by
        by_contra hall; push Not at hall; exact hεeq (funext hall)
      obtain ⟨l₀, hl0⟩ := hex_l0
      have hsymm : ∀ (a b : (Fin j.1 → Bool) × Fin k), a.1 l₀ = false → b.1 l₀ = true →
          ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
            ∑ Ws : Fin j.1 → degreeLT K mW, (1 / (Fintype.card (degreeLT K n) : ℝ)) *
              ∑ x : degreeLT K n, (if pairColl a b Ws x then (1 : ℝ) else 0) ≤
            (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
        intro a b ha0 hb0
        rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc,
          mul_comm (((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1), mul_assoc, Finset.mul_sum]
        suffices hfx : ∀ x : degreeLT K n,
            ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
              ∑ Ws : Fin j.1 → degreeLT K mW, (if pairColl a b Ws x then (1 : ℝ) else 0) ≤
              (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) by
          calc (1 / (Fintype.card (degreeLT K n) : ℝ)) *
                ∑ x : degreeLT K n, (((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
                  ∑ Ws : Fin j.1 → degreeLT K mW, (if pairColl a b Ws x then (1 : ℝ) else 0))
              ≤ (1 / (Fintype.card (degreeLT K n) : ℝ)) *
                ∑ _x : degreeLT K n, ((dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ))) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hfx x)) (by positivity)
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
                one_div_mul_cancel hGpos.ne', one_mul]
        intro x
        let eSplit := Equiv.piSplitAt l₀ (fun _ : Fin j.1 => degreeLT K mW)
        rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
        have hpow_split : ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 =
            ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ (j.1 - 1) * ((1 : ℝ) / (qK K : ℝ) ^ mW) := by
          have hjpos : 1 ≤ j.1 := Nat.pos_of_ne_zero (fun h0 => by have := l₀.2; omega)
          rw [← pow_succ, Nat.sub_add_cancel hjpos]
        rw [hpow_split, mul_assoc, Finset.mul_sum]
        have hcard_rest : (Fintype.card ({l : Fin j.1 // l ≠ l₀} → degreeLT K mW) : ℝ) =
            ((qK K : ℝ) ^ mW) ^ (j.1 - 1) := by
          rw [Fintype.card_fun, card_degreeLTK, Fintype.card_subtype_compl, Fintype.card_fin,
            Fintype.card_subtype_eq, Nat.cast_pow, Nat.cast_pow]
        suffices hinner : ∀ Wrest : {l : Fin j.1 // l ≠ l₀} → degreeLT K mW,
            ((1 : ℝ) / (qK K : ℝ) ^ mW) *
              ∑ W : degreeLT K mW, (if pairColl a b (eSplit.symm (W, Wrest)) x then (1 : ℝ) else 0) ≤
              (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) by
          calc ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ (j.1 - 1) *
                ∑ Wrest : {l : Fin j.1 // l ≠ l₀} → degreeLT K mW,
                  ((1 : ℝ) / (qK K : ℝ) ^ mW) *
                    ∑ W : degreeLT K mW, (if pairColl a b (eSplit.symm (W, Wrest)) x then (1 : ℝ) else 0)
              ≤ ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ (j.1 - 1) *
                ∑ _Wrest : {l : Fin j.1 // l ≠ l₀} → degreeLT K mW,
                  ((dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ))) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun Wrest _ => hinner Wrest)) (by positivity)
            _ = _ := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_rest, ← mul_assoc,
                  ← mul_pow, one_div_mul_cancel (pow_ne_zero mW hqpos.ne'), one_pow, one_mul]
        intro Wrest
        let Ws0 : Fin j.1 → degreeLT K mW := eSplit.symm (0, Wrest)
        let Da : K[X] := axisD (π j) ((monicOfDegLT (K := K) n (x + bitShiftSum (usOf Ws0) (a.1 ∘ Fin.cast (husLen Ws0)))).1 + h a.2)
        let Db0 : K[X] := axisD (π j) ((monicOfDegLT (K := K) n (x + bitShiftSum (usOf Ws0) (b.1 ∘ Fin.cast (husLen Ws0)))).1 + h b.2)
        let l0_d : Fin d := ⟨l₀.1, Nat.lt_trans l₀.2 j.2⟩
        have hl0_ne_j : j ≠ l0_d := fun h => by
          have hv := congrArg Fin.val h; dsimp only [l0_d] at hv; have := l₀.2; omega
        have hDa_indep : ∀ W : degreeLT K mW,
            axisD (π j) ((monicOfDegLT (K := K) n (x + bitShiftSum (usOf (eSplit.symm (W, Wrest))) (a.1 ∘ Fin.cast (husLen _)))).1 + h a.2) = Da := by
          intro W; dsimp only [Da]; congr 2; rw [monicOfDegLT_add, monicOfDegLT_add]; congr 1
          rw [hbit_eq, hbit_eq]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          by_cases hl : l = l₀
          · subst hl; simp [ha0]
          · simp [Ws0, eSplit, Equiv.piSplitAt_symm_apply, hl]
        have hDb_lin : ∀ W : degreeLT K mW,
            axisD (π j) ((monicOfDegLT (K := K) n (x + bitShiftSum (usOf (eSplit.symm (W, Wrest))) (b.1 ∘ Fin.cast (husLen _)))).1 + h b.2) =
              Db0 + axisDet (π j) (π l0_d) * W.1 := by
          intro W
          have hbit_diff : (bitShiftSum (usOf (eSplit.symm (W, Wrest))) (b.1 ∘ Fin.cast (husLen _))).1 =
              (bitShiftSum (usOf Ws0) (b.1 ∘ Fin.cast (husLen Ws0))).1 + π l0_d * W.1 ^ 2 := by
            rw [hbit_eq, hbit_eq]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)]
            have hrest_eq : (∑ l ∈ univ.erase l₀,
                if b.1 l then π ⟨l.1, Nat.lt_trans l.2 j.2⟩ * (eSplit.symm (W, Wrest) l).1 ^ 2 else 0) =
                ∑ l ∈ univ.erase l₀, if b.1 l then π ⟨l.1, Nat.lt_trans l.2 j.2⟩ * (Ws0 l).1 ^ 2 else 0 :=
              Finset.sum_congr rfl (fun l hl => by
                have hne' : l ≠ l₀ := Finset.ne_of_mem_erase hl
                simp [Ws0, eSplit, Equiv.piSplitAt_symm_apply, hne'])
            rw [hrest_eq]; simp only [hb0, ↓reduceIte, Ws0, eSplit, Equiv.piSplitAt_symm_apply,
              ↓reduceDIte, ZeroMemClass.coe_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
            change π l0_d * W.1 ^ 2 + _ = _ + π l0_d * W.1 ^ 2; ring
          have hF_eq : (monicOfDegLT (K := K) n (x + bitShiftSum (usOf (eSplit.symm (W, Wrest))) (b.1 ∘ Fin.cast (husLen _)))).1 + h b.2 =
              ((monicOfDegLT (K := K) n (x + bitShiftSum (usOf Ws0) (b.1 ∘ Fin.cast (husLen Ws0)))).1 + h b.2) +
                π l0_d * W.1 ^ 2 := by
            rw [monicOfDegLT_add, monicOfDegLT_add, hbit_diff]; ring
          rw [hF_eq, axisD_add_other_pi_mul_sq]
        have hDa_deg : Da.Monic ∧ Da.natDegree = dD := by
          let F_a := monicOfDegLT (K := K) n (x + bitShiftSum (usOf Ws0) (a.1 ∘ Fin.cast (husLen Ws0)))
          obtain ⟨hm, hd'⟩ := monic_add_shift_of_lt F_a.2.1 F_a.2.2 (hh_lt a.2)
          have hmul : (π j * (F_a.1 + h a.2)).natDegree = 2 * dD + 1 := by
            rw [Polynomial.natDegree_mul (hπm j).ne_zero hm.ne_zero, hπd j, hd']; omega
          have hax := axisD_monic_and_deg_of_odd_prod (hπm j) hm hmul
          exact ⟨hax.1, hax.2.1⟩
        have hcard_Da : (irredSuppK Da).card ≤ dD :=
          (card_irredSuppK_le_natDegree_35a hDa_deg.1.ne_zero).trans (le_of_eq hDa_deg.2)
        set S_P := (irredSuppK Da).filter (fun P => j₀ < P.natDegree)
        have hcovW : (univ : Finset (degreeLT K mW)).filter (fun W => pairColl a b (eSplit.symm (W, Wrest)) x) ⊆
            S_P.biUnion (fun P => (univ : Finset (degreeLT K mW)).filter (fun W => P ∣ Db0 + axisDet (π j) (π l0_d) * W.1)) := by
          intro W hW
          obtain ⟨P, hPm, hPi, hPj0, hd1, hd2⟩ := (Finset.mem_filter.mp hW).2
          rw [hDa_indep W] at hd1; rw [hDb_lin W] at hd2
          exact Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr
            ⟨(mem_irredSuppK_iff hDa_deg.1.ne_zero).mpr ⟨hPm, hPi, hd1⟩, hPj0⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ W, hd2⟩⟩
        have hPcnt : ∀ P ∈ S_P,
            ((univ : Finset (degreeLT K mW)).filter (fun W => P ∣ Db0 + axisDet (π j) (π l0_d) * W.1)).card ≤
              qK K ^ (mW - j₀) := by
          intro P hP
          have hPmem := (Finset.mem_filter.mp hP).1
          have hPj0 := (Finset.mem_filter.mp hP).2
          have hPm := monic_of_mem_irredSuppK hPmem
          have hPi := irreducible_of_mem_irredSuppK hPmem
          have hnd_det : ¬ (P ∣ axisDet (π j) (π l0_d)) := by
            intro hdvd
            have hle := Polynomial.natDegree_le_of_dvd hdvd (hdet2_ne j l0_d hl0_ne_j)
            have hdet_deg := axisDet_natDegree_le (le_of_eq (hπd j)) (le_of_eq (hπd l0_d))
            omega
          obtain ⟨u, v, huv⟩ := (hPi.coprime_iff_not_dvd.mpr hnd_det).symm
          have hinv : P ∣ axisDet (π j) (π l0_d) * u - 1 := ⟨-v, by linear_combination huv⟩
          have hsub_W : (univ : Finset (degreeLT K mW)).filter (fun W => P ∣ Db0 + axisDet (π j) (π l0_d) * W.1) ⊆
              (univ : Finset (degreeLT K mW)).filter (fun W => P ∣ W.1 - u * Db0) := by
            intro W hW
            have hd := (Finset.mem_filter.mp hW).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ W, ?_⟩
            have heq : W.1 - u * Db0 =
                u * (Db0 + axisDet (π j) (π l0_d) * W.1) - (axisDet (π j) (π l0_d) * u - 1) * W.1 -
                  (2 : K[X]) * (u * Db0) := by ring
            rw [heq, two_eq_zero_polyK, zero_mul, sub_zero]
            exact dvd_sub (dvd_mul_of_dvd_right hd u) (dvd_mul_of_dvd_left hinv W.1)
          exact (Finset.card_le_card hsub_W).trans (card_degreeLTK_congr_le_qpow_sub_35a hPm hPj0 hj0mW (u * Db0))
        have hsum_eq : (∑ W : degreeLT K mW, (if pairColl a b (eSplit.symm (W, Wrest)) x then (1 : ℝ) else 0)) =
            (((univ : Finset (degreeLT K mW)).filter (fun W => pairColl a b (eSplit.symm (W, Wrest)) x)).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum_eq]
        have hcardW : ((univ : Finset (degreeLT K mW)).filter (fun W => pairColl a b (eSplit.symm (W, Wrest)) x)).card ≤
            dD * qK K ^ (mW - j₀) := by
          calc _ ≤ ∑ P ∈ S_P, ((univ : Finset (degreeLT K mW)).filter (fun W => P ∣ Db0 + axisDet (π j) (π l0_d) * W.1)).card :=
                (Finset.card_le_card hcovW).trans Finset.card_biUnion_le
            _ ≤ ∑ _P ∈ S_P, qK K ^ (mW - j₀) := Finset.sum_le_sum hPcnt
            _ = S_P.card * qK K ^ (mW - j₀) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ dD * qK K ^ (mW - j₀) :=
                Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.filter_subset _ _)).trans hcard_Da)
        calc ((1 : ℝ) / (qK K : ℝ) ^ mW) *
              (((univ : Finset (degreeLT K mW)).filter (fun W => pairColl a b (eSplit.symm (W, Wrest)) x)).card : ℝ)
            ≤ ((1 : ℝ) / (qK K : ℝ) ^ mW) * ((dD * qK K ^ (mW - j₀) : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hcardW) (by positivity)
          _ = (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
              push_cast
              rw [zpow_neg, zpow_natCast]
              have hpm : (qK K : ℝ) ^ mW = (qK K : ℝ) ^ j₀ * (qK K : ℝ) ^ (mW - j₀) := by
                rw [← pow_add, Nat.add_sub_of_le hj0mW]
              rw [hpm]; field_simp [hqpos.ne']
      cases h1 : r₁.1 l₀ <;> cases h2 : r₂.1 l₀
      · exact absurd (h1.trans h2.symm) hl0
      · exact hsymm r₁ r₂ h1 h2
      · have heq_sym : ∀ Ws x, pairColl r₁ r₂ Ws x ↔ pairColl r₂ r₁ Ws x := fun Ws x => by
          unfold pairColl; exact ⟨fun ⟨P, a, b, c, d1, d2⟩ => ⟨P, a, b, c, d2, d1⟩,
            fun ⟨P, a, b, c, d1, d2⟩ => ⟨P, a, b, c, d2, d1⟩⟩
        simp_rw [heq_sym]
        exact hsymm r₂ r₁ h2 h1
      · exact absurd (h1.trans h2.symm) hl0
  let Pairs := (univ : Finset (((Fin j.1 → Bool) × Fin k) × ((Fin j.1 → Bool) × Fin k))).filter (fun p => p.1 ≠ p.2)
  have hpt : ∀ Ws x,
      (if hlen : (usOf Ws).length = j.1 then
        (if hasCrossCollK (π j) h j₀ (usOf Ws) hlen x then (1 : ℝ) else 0)
      else 0) ≤
      ∑ p ∈ Pairs, (if pairColl p.1 p.2 Ws x then (1 : ℝ) else 0) := by
    intro Ws x
    rw [dite_eq_left (husLen Ws)]
    by_cases hc : hasCrossCollK (π j) h j₀ (usOf Ws) (husLen Ws) x
    · rw [ite_eq_left hc]
      obtain ⟨r₁, r₂, hne, hP⟩ := hc
      have hmem : (r₁, r₂) ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      simpa [pairColl, hP] using Finset.single_le_sum
        (f := fun p : (((Fin j.1 → Bool) × Fin k) × ((Fin j.1 → Bool) × Fin k)) =>
          if pairColl p.1 p.2 Ws x then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hmem
    · rw [ite_eq_right hc]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  calc ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
        ∑ Ws : Fin j.1 → degreeLT K mW, (1 / (Fintype.card (degreeLT K n) : ℝ)) *
          ∑ x : degreeLT K n,
            (if hlen : (usOf Ws).length = j.1 then
              (if hasCrossCollK (π j) h j₀ (usOf Ws) hlen x then (1 : ℝ) else 0)
            else 0)
      ≤ ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
        ∑ Ws : Fin j.1 → degreeLT K mW, (1 / (Fintype.card (degreeLT K n) : ℝ)) *
          ∑ x : degreeLT K n, ∑ p ∈ Pairs, (if pairColl p.1 p.2 Ws x then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun Ws _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hpt Ws x)) (by positivity))) (by positivity)
    _ = ∑ p ∈ Pairs, ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
          ∑ Ws : Fin j.1 → degreeLT K mW, (1 / (Fintype.card (degreeLT K n) : ℝ)) *
            ∑ x : degreeLT K n, (if pairColl p.1 p.2 Ws x then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        have h1 : ∀ Ws : Fin j.1 → degreeLT K mW,
            (∑ x : degreeLT K n, ∑ p ∈ Pairs,
              ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
                ((1 / (Fintype.card (degreeLT K n) : ℝ)) * (if pairColl p.1 p.2 Ws x then (1 : ℝ) else 0))) =
            ∑ p ∈ Pairs, ∑ x : degreeLT K n,
              ((1 : ℝ) / (qK K : ℝ) ^ mW) ^ j.1 *
                ((1 / (Fintype.card (degreeLT K n) : ℝ)) * (if pairColl p.1 p.2 Ws x then (1 : ℝ) else 0)) :=
          fun _ => Finset.sum_comm
        simp_rw [h1]
        exact Finset.sum_comm
    _ ≤ ∑ _p ∈ Pairs, ((dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ))) :=
        Finset.sum_le_sum (fun p hp => hpair_bd p.1 p.2 (Finset.mem_filter.mp hp).2)
    _ = (Pairs.card : ℝ) * ((dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((k * 2 ^ j.1 : ℕ) : ℝ) ^ 2) * (dD : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hc : Pairs.card ≤ (k * 2 ^ j.1) ^ 2 := by
          calc Pairs.card ≤ (univ : Finset (((Fin j.1 → Bool) × Fin k) × ((Fin j.1 → Bool) × Fin k))).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
            _ = (k * 2 ^ j.1) ^ 2 := by
                rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
                  Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]; ring
        exact_mod_cast hc

end SuperPolyChar2.Part35
