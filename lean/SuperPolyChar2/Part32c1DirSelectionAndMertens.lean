import SuperPolyChar2.Part32aAxisFrobeniusAndXC
import Mathlib.Data.Nat.Log

/-!
# Frontier 4A — Part 32c1: Generic Direction Selection (Patch B5) & Sharp Mertens Estimates

This module proves:
1. **Patch B5 (Generic Monic Irreducible Directions)**: `r0Target`, `card_monicIrred_r0Target_gt`,
   and `exists_generic_directions` yielding `d` monic irreducibles `π : Fin d → K[X]` of degree
   `r0Target` with all pairwise `2×2` determinants `axisDet` and all `3×3` determinants
   `axis3x3Det` nonzero.
2. **Sharp Mertens Estimates for `Iq K j`**: `Iq_exact_lower_bound`, `sum_inv_Icc_ge_log`,
   `sum_inv_Icc_le_log`, `sum_Iq_div_qpow_ge`, and `sum_Iq_div_qpow_sq_le`.
-/

namespace SuperPolyChar2.Part32c

open Polynomial Finset
open Char2Chowla.Part27a1
open SuperPolyChar2.Part32a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## Section 1: Patch B5 — Generic Monic Irreducible Direction Selection -/

/-- Target irreducible degree `r₀` for `d` directions and `k` shifts of degree `≤ Hmax`,
with parity matching `isEvenN` (`odd r₀` when `n` is even, `even r₀` when `n` is odd). -/
def r0Target (d k Hmax : ℕ) (isEvenN : Bool) : ℕ :=
  let base := 4 * (Nat.log 2 (d * k + 1) + 1) + Hmax + 10
  if base % 2 == (if isEvenN then 1 else 0) then base else base + 1

theorem r0Target_parity (d k Hmax : ℕ) (isEvenN : Bool) :
    r0Target d k Hmax isEvenN % 2 = if isEvenN then 1 else 0 := by
  unfold r0Target
  set base := 4 * (Nat.log 2 (d * k + 1) + 1) + Hmax + 10
  cases isEvenN
  · dsimp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h : base % 2 = 0
    · simp [h]
    · simp [beq_iff_eq, h]; omega
  · dsimp only [↓reduceIte]
    by_cases h : base % 2 = 1
    · simp [h]
    · simp [beq_iff_eq, h]; omega

theorem r0Target_ge_base (d k Hmax : ℕ) (isEvenN : Bool) :
    4 * (Nat.log 2 (d * k + 1) + 1) + Hmax + 10 ≤ r0Target d k Hmax isEvenN := by
  unfold r0Target; dsimp only; split_ifs <;> omega

theorem r0Target_le_base_add_one (d k Hmax : ℕ) (isEvenN : Bool) :
    r0Target d k Hmax isEvenN ≤ 4 * (Nat.log 2 (d * k + 1) + 1) + Hmax + 11 := by
  unfold r0Target; dsimp only; split_ifs <;> omega

theorem Hmax_lt_r0Target (d k Hmax : ℕ) (isEvenN : Bool) :
    Hmax < r0Target d k Hmax isEvenN := by
  have := r0Target_ge_base d k Hmax isEvenN; omega

theorem card_monicIrred_r0Target_gt {d k Hmax : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (isEvenN : Bool) :
    d ^ 2 * k ^ 3 + d < Iq K (r0Target d k Hmax isEvenN) := by
  set r0 := r0Target d k Hmax isEvenN
  set x := d * k + 1
  set c := Nat.log 2 x + 1
  have hr0_ge : 4 * c + Hmax + 10 ≤ r0 := r0Target_ge_base d k Hmax isEvenN
  have hr0_le : r0 ≤ 4 * c + Hmax + 11 := r0Target_le_base_add_one d k Hmax isEvenN
  have hr0_pos : 1 ≤ r0 := by omega
  have hx_lt : x < 2 ^ c := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  have hc_le_pow : c ≤ 2 ^ c := le_of_lt Nat.lt_two_pow_self
  have hH_le_pow : Hmax ≤ 2 ^ Hmax := le_of_lt Nat.lt_two_pow_self
  have h1_powH : 1 ≤ 2 ^ Hmax := Nat.one_le_two_pow
  have h1_powc : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  have hr0_small : 2 * r0 < 1024 * 2 ^ Hmax * 2 ^ c := by
    set P := 2 ^ Hmax * 2 ^ c
    have hP1 : 1 ≤ P := Nat.mul_pos h1_powH h1_powc
    have h1 : 2 * r0 ≤ 8 * c + 2 * Hmax + 22 := by omega
    have h2 : 8 * c ≤ 8 * P := by
      calc 8 * c ≤ 8 * 2 ^ c := Nat.mul_le_mul_left 8 hc_le_pow
        _ ≤ 8 * P := Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left _ h1_powH)
    have h3 : 2 * Hmax ≤ 2 * P := by
      calc 2 * Hmax ≤ 2 * 2 ^ Hmax := Nat.mul_le_mul_left 2 hH_le_pow
        _ ≤ 2 * P := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ h1_powc)
    have h4 : 22 ≤ 22 * P := Nat.le_mul_of_pos_right 22 hP1
    have hmul : 1024 * 2 ^ Hmax * 2 ^ c = 1024 * P := by dsimp only [P]; ring
    rw [hmul]; omega
  have hdk_le : d ^ 2 * k ^ 3 + d ≤ x ^ 3 := by
    have hdk1 : d ^ 2 * k ^ 3 ≤ (d * k) ^ 3 := by
      rw [mul_pow]; exact Nat.mul_le_mul_right (k ^ 3) (Nat.pow_le_pow_right hd (by decide : 2 ≤ 3))
    have hd_le : d ≤ d * k := Nat.le_mul_of_pos_right d hk
    have hx3 : x ^ 3 = (d * k) ^ 3 + 3 * (d * k) ^ 2 + 3 * (d * k) + 1 := by dsimp only [x]; ring
    omega
  have hx3_le : x ^ 3 ≤ (2 ^ c) ^ 3 := Nat.pow_le_pow_left (le_of_lt hx_lt) 3
  have hpow_ge : 1024 * 2 ^ Hmax * 2 ^ c * (2 ^ c) ^ 3 ≤ qK K ^ r0 := by
    have h1 : 1024 * 2 ^ Hmax * 2 ^ c * (2 ^ c) ^ 3 = 2 ^ (4 * c + Hmax + 10) := by
      have : (2 ^ c) ^ 3 = 2 ^ (3 * c) := by rw [← pow_mul, mul_comm]
      rw [this, show (1024 : ℕ) = 2 ^ 10 by decide]
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    rw [h1]
    calc 2 ^ (4 * c + Hmax + 10) ≤ 2 ^ r0 := Nat.pow_le_pow_right (by decide) hr0_ge
      _ ≤ qK K ^ r0 := Nat.pow_le_pow_left (two_le_qK (K := K)) r0
  have hstrict : 2 * r0 * (d ^ 2 * k ^ 3 + d) < qK K ^ r0 := by
    calc 2 * r0 * (d ^ 2 * k ^ 3 + d)
        ≤ 2 * r0 * (2 ^ c) ^ 3 := Nat.mul_le_mul_left _ (hdk_le.trans hx3_le)
      _ < (1024 * 2 ^ Hmax * 2 ^ c) * (2 ^ c) ^ 3 :=
          Nat.mul_lt_mul_of_pos_right hr0_small (by positivity)
      _ ≤ qK K ^ r0 := hpow_ge
  have hlow := Iq_lower_bound (K := K) hr0_pos
  have hmul_lt : 2 * r0 * (d ^ 2 * k ^ 3 + d) < 2 * r0 * Iq K r0 := by
    calc 2 * r0 * (d ^ 2 * k ^ 3 + d) < qK K ^ r0 := hstrict
      _ ≤ 2 * (r0 * Iq K r0) := hlow
      _ = 2 * r0 * Iq K r0 := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

private theorem axisD_ne_zero_of_deg_lt {π G : K[X]} (hπi : Irreducible π)
    (hG0 : G ≠ 0) (hGdeg : G.natDegree < π.natDegree) : axisD π G ≠ 0 := by
  intro h0
  have hid := axis_frob_identity π G
  rw [h0, zero_pow (by decide), mul_zero, add_zero] at hid
  have hPr : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπi
  have hπE : π ∣ axisE π G := hPr.dvd_of_dvd_pow ⟨G, hid.symm⟩
  obtain ⟨Q, hQ⟩ := hπE
  have hπG : π ∣ G := by
    refine ⟨Q ^ 2, ?_⟩
    apply mul_left_cancel₀ hπi.ne_zero
    rw [hid, hQ]; ring
  have hle := Polynomial.natDegree_le_of_dvd hπG hG0
  omega

theorem axis3x3Det_swap12 (π₁ π₂ π₃ h₁ h₂ h₃ : K[X]) :
    axis3x3Det π₂ π₁ π₃ h₂ h₁ h₃ = axis3x3Det π₁ π₂ π₃ h₁ h₂ h₃ := by
  rw [axis3x3Det_eq_linear_comb π₂ π₁ π₃ 0 h₂ h₁ h₃,
    axis3x3Det_eq_linear_comb π₁ π₂ π₃ 0 h₁ h₂ h₃]
  simp only [zero_add, axisDet_symm π₂ π₁, axisDet_symm π₁ π₃, axisDet_symm π₂ π₃]
  ring

theorem axis3x3Det_swap13 (π₁ π₂ π₃ h₁ h₂ h₃ : K[X]) :
    axis3x3Det π₃ π₂ π₁ h₃ h₂ h₁ = axis3x3Det π₁ π₂ π₃ h₁ h₂ h₃ := by
  rw [axis3x3Det_eq_linear_comb π₃ π₂ π₁ 0 h₃ h₂ h₁,
    axis3x3Det_eq_linear_comb π₁ π₂ π₃ 0 h₁ h₂ h₃]
  simp only [zero_add, axisDet_symm π₃ π₁, axisDet_symm π₂ π₁, axisDet_symm π₃ π₂]
  ring

theorem axis3x3Det_swap23 (π₁ π₂ π₃ h₁ h₂ h₃ : K[X]) :
    axis3x3Det π₁ π₃ π₂ h₁ h₃ h₂ = axis3x3Det π₁ π₂ π₃ h₁ h₂ h₃ := by
  rw [axis3x3Det_eq_linear_comb π₁ π₃ π₂ 0 h₁ h₃ h₂,
    axis3x3Det_eq_linear_comb π₁ π₂ π₃ 0 h₁ h₂ h₃]
  simp only [zero_add, axisDet_symm π₃ π₂]
  ring

private theorem axis3x3Det_unique_bad_irred {π₁ π₂ h₁ h₂ h₃ : K[X]}
    (h1m : π₁.Monic) (h1i : Irreducible π₁) (h2m : π₂.Monic) (h2i : Irreducible π₂)
    (h12 : π₁ ≠ π₂) (h13_ne : h₃ ≠ h₁)
    (h13_deg : (h₃ + h₁).natDegree < π₁.natDegree)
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
    have hG0 : h₃ + h₁ ≠ 0 := fun h0 => h13_ne (add_eq_zero_iff_eq_polyK.mp h0)
    have hD_ne : axisD π₁ (h₃ + h₁) ≠ 0 := axisD_ne_zero_of_deg_lt h1i hG0 h13_deg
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

/-- **Patch B5 (Existence of Generic Monic Irreducible Directions)**:
For all `d ≥ 1`, `k ≥ 1`, injective `h : Fin k → K[X]` with `(h i).natDegree ≤ Hmax`,
there exist `d` pairwise distinct monic irreducibles `π : Fin d → K[X]` of degree
`r0Target d k Hmax isEvenN` such that every pairwise `2×2` determinant `axisDet`
and every `3×3` determinant `axis3x3Det` (for distinct indices and distinct shifts) is nonzero. -/
theorem exists_generic_directions {d k Hmax : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (h : Fin k → K[X]) (hinj : Function.Injective h)
    (hdeg : ∀ i, (h i).natDegree ≤ Hmax) (isEvenN : Bool) :
    ∃ π : Fin d → K[X],
      (∀ j, (π j).Monic ∧ Irreducible (π j) ∧ (π j).natDegree = r0Target d k Hmax isEvenN) ∧
      Function.Injective π ∧
      (∀ a b : Fin d, a ≠ b → axisDet (π a) (π b) ≠ 0) ∧
      (∀ a b c : Fin d, a ≠ b → a ≠ c → b ≠ c →
        ∀ ia ib ic : Fin k, ia ≠ ib → ia ≠ ic → ib ≠ ic →
          axis3x3Det (π a) (π b) (π c) (h ia) (h ib) (h ic) ≠ 0) := by
  set r0 := r0Target d k Hmax isEvenN
  set Pset := monicIrredFinsetK K r0
  have hcard : d ^ 2 * k ^ 3 + d < Pset.card := card_monicIrred_r0Target_gt (K := K) hd hk isEvenN
  have hHr0 : Hmax < r0 := Hmax_lt_r0Target d k Hmax isEvenN
  have hstep : ∀ m : ℕ, m ≤ d →
      ∃ π : Fin m → K[X],
        (∀ j, π j ∈ Pset) ∧
        Function.Injective π ∧
        (∀ a b c : Fin m, a ≠ b → a ≠ c → b ≠ c →
          ∀ ia ib ic : Fin k, ia ≠ ib → ia ≠ ic → ib ≠ ic →
            axis3x3Det (π a) (π b) (π c) (h ia) (h ib) (h ic) ≠ 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
    | succ m ih =>
      intro hmd
      obtain ⟨π, hπmem, hπinj, hπ3⟩ := ih (by omega)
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
            have hdeg13 : (h ic + h ia).natDegree < (π a).natDegree := by
              calc (h ic + h ia).natDegree
                  ≤ max (h ic).natDegree (h ia).natDegree := Polynomial.natDegree_add_le _ _
                _ ≤ Hmax := max_le (hdeg ic) (hdeg ia)
                _ < r0 := hHr0
                _ = (π a).natDegree := ha.2.1.symm
            exact axis3x3Det_unique_bad_irred ha.1 ha.2.2 hb.1 hb.2.2
              (fun heq => hab (hπinj heq)) (fun heq => hiac (hinj heq).symm) hdeg13
              hpm.1 hpm.2.2 hqm.1 hqm.2.2 (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
          · simp
        calc _ ≤ ∑ _t : Idx, 1 := Finset.sum_le_sum (fun t _ => hterm t)
          _ = Fintype.card Idx := by simp
          _ = m ^ 2 * k ^ 3 := by
              simp only [Idx, Fintype.card_prod, Fintype.card_fin]; ring
      have hforb_lt : (Sused ∪ Sbad3).card < Pset.card := by
        have h1 : (Sused ∪ Sbad3).card ≤ m + m ^ 2 * k ^ 3 :=
          (Finset.card_union_le Sused Sbad3).trans (Nat.add_le_add hused_le hbad3_le)
        have hm_le : m ≤ d := by omega
        have h2 : m ^ 2 * k ^ 3 ≤ d ^ 2 * k ^ 3 :=
          Nat.mul_le_mul_right (k ^ 3) (Nat.pow_le_pow_left hm_le 2)
        omega
      obtain ⟨p_new, hp_mem, hp_nforb⟩ := Finset.exists_mem_notMem_of_card_lt_card hforb_lt
      have hp_nused : p_new ∉ Sused := fun hm => hp_nforb (Finset.mem_union_left _ hm)
      have hp_nbad3 : p_new ∉ Sbad3 := fun hm => hp_nforb (Finset.mem_union_right _ hm)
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
      have hlast_ne : ∀ (a b : Fin m), a ≠ b →
          ∀ (ia ib ic : Fin k), ia ≠ ib → ia ≠ ic → ib ≠ ic →
            axis3x3Det (π a) (π b) p_new (h ia) (h ib) (h ic) ≠ 0 := by
        intro a b hab ia ib ic h12 h13 h23 h0
        apply hp_nbad3
        refine Finset.mem_biUnion.mpr ⟨(a, b, ia, ib, ic), Finset.mem_univ _, ?_⟩
        dsimp only; rw [ite_eq_left ⟨hab, h12, h13, h23⟩]
        exact Finset.mem_filter.mpr ⟨hp_mem, h0⟩
      refine ⟨π', hπ'_mem, hπ'_inj, fun a b c => ?_⟩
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
  obtain ⟨π, hπmem, hπinj, hπ3⟩ := hstep d le_rfl
  refine ⟨π, fun j => ?_, hπinj, fun a b hab => ?_, hπ3⟩
  · have hm := mem_monicIrredFinsetK.mp (hπmem j)
    exact ⟨hm.1, hm.2.2, hm.2.1⟩
  · have ha := mem_monicIrredFinsetK.mp (hπmem a)
    have hb := mem_monicIrredFinsetK.mp (hπmem b)
    exact axisDet_ne_zero_of_monic_irred_ne ha.1 ha.2.2 hb.1 hb.2.2 (fun heq => hab (hπinj heq))

/-! ## Section 2: Sharp Mertens Lower & Quadratic-Tail Bounds for `Iq K j` -/

theorem sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s₁ ∩ s₂, 0 ≤ f x) :
    (∑ x ∈ s₁ ∪ s₂, f x) ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have hu := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg hf
  linarith

theorem Iq_exact_lower_bound {j : ℕ} (hj : 1 ≤ j) :
    qK K ^ j ≤ j * Iq K j + qK K ^ (j / 2 + 1) := by
  have hq : 2 ≤ qK K := two_le_qK (K := K)
  have hsum := sum_divisors_mul_Iq_eq_pow (K := K) j hj
  have hself : j ∈ Nat.divisors j := Nat.mem_divisors_self j (by omega)
  have hsplit : qK K ^ j = j * Iq K j + ∑ k ∈ (Nat.divisors j).erase j, k * Iq K k := by
    rw [← hsum, ← Finset.add_sum_erase (Nat.divisors j) (fun k => k * Iq K k) hself]
  have hrest_le : (∑ k ∈ (Nat.divisors j).erase j, k * Iq K k) ≤ ∑ k ∈ Finset.Icc 1 (j / 2), qK K ^ k := by
    have hsub : (Nat.divisors j).erase j ⊆ Finset.Icc 1 (j / 2) := by
      intro k hk
      obtain ⟨hne, hkj⟩ := Finset.mem_erase.mp hk
      obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hkj
      have hkpos : 1 ≤ k := Nat.pos_of_dvd_of_pos hdvd (by omega)
      obtain ⟨t, ht⟩ := hdvd
      have ht2 : 2 ≤ t := by
        by_contra hlt; interval_cases t
        · omega
        · simp at ht; exact hne ht.symm
      exact Finset.mem_Icc.mpr ⟨hkpos, by rw [ht]; exact (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith)⟩
    calc ∑ k ∈ (Nat.divisors j).erase j, k * Iq K k
        ≤ ∑ k ∈ (Nat.divisors j).erase j, qK K ^ k := Finset.sum_le_sum (fun k hk =>
          Iq_upper_bound (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_erase.mp hk).2).1 (by omega)))
      _ ≤ ∑ k ∈ Finset.Icc 1 (j / 2), qK K ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hgeom : ∀ N : ℕ, (qK K - 1) * ∑ k ∈ Finset.Icc 1 N, qK K ^ k ≤ qK K ^ (N + 1) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add]
      have hstep : (qK K - 1) * qK K ^ (N + 1) + qK K ^ (N + 1) = qK K ^ (N + 2) := by
        zify [show 1 ≤ qK K by omega]; rw [pow_succ]; ring
      have hadd := Nat.add_le_add_left ih ((qK K - 1) * qK K ^ (N + 1))
      rw [hstep] at hadd; exact hadd
  have hq1 : 1 ≤ qK K - 1 := by omega
  have hbound : ∑ k ∈ Finset.Icc 1 (j / 2), qK K ^ k ≤ qK K ^ (j / 2 + 1) :=
    le_trans (Nat.le_mul_of_pos_left _ hq1) (hgeom (j / 2))
  omega

theorem sum_inv_Icc_ge_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) ≤ ∑ j ∈ Finset.Icc a b, (1 : ℝ) / (j : ℝ) := by
  have hstep : ∀ j : ℕ, 1 ≤ j → Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) ≤ (1 : ℝ) / (j : ℝ) := by
    intro j hj
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hdiv : ((j + 1 : ℕ) : ℝ) / (j : ℝ) = 1 + 1 / (j : ℝ) := by push_cast; field_simp
    rw [← Real.log_div (by positivity) hjpos.ne', hdiv]
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (j : ℝ))]
  have htele : ∀ n : ℕ, a ≤ n →
      Real.log ((n + 1 : ℕ) : ℝ) - Real.log (a : ℝ) ≤ ∑ j ∈ Finset.Icc a n, (1 : ℝ) / (j : ℝ) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro han
      by_cases heq : a = n + 1
      · rw [heq, Finset.Icc_self, Finset.sum_singleton]
        exact hstep (n + 1) (by omega)
      · have han' : a ≤ n := by omega
        have hIcc : Finset.Icc a (n + 1) = insert (n + 1) (Finset.Icc a n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        linarith [ih han', hstep (n + 1) (by omega)]
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  rw [Real.log_div (by positivity) hapos.ne']
  exact htele b hab

theorem sum_inv_Icc_le_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc a b, (1 : ℝ) / (j : ℝ) ≤ Real.log ((b : ℝ) / (a : ℝ)) + 1 / (a : ℝ) := by
  have hstep : ∀ j : ℕ, 2 ≤ j → (1 : ℝ) / (j : ℝ) ≤ Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ) := by
    intro j hj
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hj1pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - 1)
    have hdiv : ((j - 1 : ℕ) : ℝ) / (j : ℝ) = 1 - 1 / (j : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ j)]; push_cast; field_simp
    have hlog := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) / (j : ℝ))
    rw [Real.log_div hj1pos.ne' hjpos.ne', hdiv] at hlog
    linarith
  have htele : ∀ n : ℕ, a ≤ n →
      ∑ j ∈ Finset.Icc a n, (1 : ℝ) / (j : ℝ) ≤ Real.log (n : ℝ) - Real.log (a : ℝ) + 1 / (a : ℝ) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro han
      by_cases heq : a = n + 1
      · rw [heq, Finset.Icc_self, Finset.sum_singleton]; linarith
      · have han' : a ≤ n := by omega
        have hIcc : Finset.Icc a (n + 1) = insert (n + 1) (Finset.Icc a n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hst := hstep (n + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hst
        linarith [ih han']
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  rw [Real.log_div hbpos.ne' hapos.ne']
  exact htele b hab

/-- Sharp Mertens lower bound for polynomial primes over `K`:
`log((z + 1) / jMin) - 4 ≤ ∑_{j = jMin}^z I_q(j) / q^j`. -/
theorem sum_Iq_div_qpow_ge {jMin z : ℕ} (hj : 1 ≤ jMin) (hz : jMin ≤ z) :
    Real.log (((z + 1 : ℕ) : ℝ) / (jMin : ℝ)) - 4 ≤
      ∑ j ∈ Finset.Icc jMin z, (Iq K j : ℝ) / (qK K : ℝ) ^ j := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hq2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  let err : ℕ → ℝ := fun j => if j ≤ 2 then 1 / (j : ℝ) else (1 / 2 : ℝ) ^ ((j - 1) / 2)
  have hpt : ∀ j ∈ Finset.Icc jMin z,
      (1 : ℝ) / (j : ℝ) - err j ≤ (Iq K j : ℝ) / (qK K : ℝ) ^ j := by
    intro j hjmem
    have hj1 : 1 ≤ j := le_trans hj (Finset.mem_Icc.mp hjmem).1
    dsimp only [err]
    split_ifs with hj2
    · rw [sub_self]; positivity
    · have hj3 : 3 ≤ j := by omega
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hlow : (qK K : ℝ) ^ j ≤ (j : ℝ) * (Iq K j : ℝ) + (qK K : ℝ) ^ (j / 2 + 1) := by
        exact_mod_cast Iq_exact_lower_bound (K := K) hj1
      have hdiv_ge : (1 : ℝ) / (j : ℝ) - (qK K : ℝ) ^ (j / 2 + 1) / ((j : ℝ) * (qK K : ℝ) ^ j) ≤
          (Iq K j : ℝ) / (qK K : ℝ) ^ j := by
        have hden : (0 : ℝ) < (j : ℝ) * (qK K : ℝ) ^ j := by positivity
        have hlhs : ((1 : ℝ) / (j : ℝ) - (qK K : ℝ) ^ (j / 2 + 1) / ((j : ℝ) * (qK K : ℝ) ^ j)) *
            ((j : ℝ) * (qK K : ℝ) ^ j) = (qK K : ℝ) ^ j - (qK K : ℝ) ^ (j / 2 + 1) := by
          field_simp [hjpos.ne', (pow_ne_zero j hqpos.ne')]
        have hrhs : ((Iq K j : ℝ) / (qK K : ℝ) ^ j) * ((j : ℝ) * (qK K : ℝ) ^ j) =
            (j : ℝ) * (Iq K j : ℝ) := by
          field_simp [pow_ne_zero j hqpos.ne']
        nlinarith
      refine le_trans ?_ hdiv_ge
      refine sub_le_sub_left ?_ _
      have hexp : j / 2 + 1 + (j - 1) / 2 = j := by omega
      have hpow : (qK K : ℝ) ^ j = (qK K : ℝ) ^ (j / 2 + 1) * (qK K : ℝ) ^ ((j - 1) / 2) := by
        rw [← pow_add, hexp]
      have h1 : (qK K : ℝ) ^ (j / 2 + 1) / ((j : ℝ) * (qK K : ℝ) ^ j) =
          1 / ((j : ℝ) * (qK K : ℝ) ^ ((j - 1) / 2)) := by
        rw [hpow]; field_simp [pow_ne_zero _ hqpos.ne']
      rw [h1, one_div_pow]
      have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have h2pow : (2 : ℝ) ^ ((j - 1) / 2) ≤ (qK K : ℝ) ^ ((j - 1) / 2) :=
        pow_le_pow_left₀ (by norm_num) hq2 _
      exact one_div_le_one_div_of_le (by positivity)
        (by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ ((j - 1) / 2) by positivity])
  have herr_sum : ∑ j ∈ Finset.Icc 1 z, err j ≤ 4 := by
    have hsplit : ∑ j ∈ Finset.Icc 1 z, err j ≤ (1 + 1 / 2 : ℝ) + ∑ j ∈ Finset.Icc 3 z, (1 / 2 : ℝ) ^ ((j - 1) / 2) := by
      have hsub : Finset.Icc 1 z ⊆ ({1, 2} : Finset ℕ) ∪ Finset.Icc 3 z := by
        intro j hj; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
        omega
      calc ∑ j ∈ Finset.Icc 1 z, err j
          ≤ ∑ j ∈ ({1, 2} : Finset ℕ) ∪ Finset.Icc 3 z, err j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by dsimp only [err]; split_ifs <;> positivity)
        _ ≤ (∑ j ∈ ({1, 2} : Finset ℕ), err j) + ∑ j ∈ Finset.Icc 3 z, err j :=
            sum_union_le_of_nonneg (fun j _ => by dsimp only [err]; split_ifs <;> positivity)
        _ = (1 + 1 / 2 : ℝ) + ∑ j ∈ Finset.Icc 3 z, (1 / 2 : ℝ) ^ ((j - 1) / 2) := by
            rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
            have h12 : err 1 + err 2 = 1 + 1 / 2 := by dsimp only [err]; norm_num
            rw [h12]; congr 1
            refine Finset.sum_congr rfl (fun j hj => ?_)
            have hj3 := (Finset.mem_Icc.mp hj).1
            dsimp only [err]; rw [ite_eq_right (by omega)]
    have htail : ∑ j ∈ Finset.Icc 3 z, (1 / 2 : ℝ) ^ ((j - 1) / 2) ≤ 2 := by
      have hcov : ∑ j ∈ Finset.Icc 3 z, (1 / 2 : ℝ) ^ ((j - 1) / 2) ≤
          ∑ k ∈ Finset.Icc 1 z, (2 : ℝ) * (1 / 2 : ℝ) ^ k := by
        have hmaps : ∀ j ∈ Finset.Icc 3 z, (j - 1) / 2 ∈ Finset.Icc 1 z := fun j hj => by
          have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_le_sum (fun k _ => ?_)
        have hfib_sub : (Finset.Icc 3 z).filter (fun j => (j - 1) / 2 = k) ⊆ {2 * k + 1, 2 * k + 2} := by
          intro j hj
          have h0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
          have h1 := (Finset.mem_filter.mp hj).2
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        calc ∑ j ∈ (Finset.Icc 3 z).filter (fun j => (j - 1) / 2 = k), (1 / 2 : ℝ) ^ ((j - 1) / 2)
            = (((Finset.Icc 3 z).filter (fun j => (j - 1) / 2 = k)).card : ℝ) * (1 / 2 : ℝ) ^ k := by
              rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
                Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * (1 / 2 : ℝ) ^ k := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hc : ((Finset.Icc 3 z).filter (fun j => (j - 1) / 2 = k)).card ≤ 2 :=
                (Finset.card_le_card hfib_sub).trans Finset.card_le_two
              exact_mod_cast hc
      have hgeom : ∑ k ∈ Finset.Icc 1 z, (2 : ℝ) * (1 / 2 : ℝ) ^ k ≤ 2 := by
        rw [← Finset.mul_sum]
        have h1 : ∑ k ∈ Finset.Icc 1 z, (1 / 2 : ℝ) ^ k ≤ 1 := by
          by_cases hz1 : 1 ≤ z
          · have hsh : ∑ k ∈ Finset.Icc 1 z, (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) * ∑ i ∈ Finset.range z, (1 / 2 : ℝ) ^ i := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun k _ => k - 1)
                (fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega))
                (fun k₁ h1 k₂ h2 heq => by have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega)
                (fun i hi => ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
                (fun k hk => by rw [← pow_succ', Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1])
            rw [hsh, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ z := by positivity
            rw [show (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ z - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ z by ring]
            linarith
          · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
        linarith
      exact hcov.trans hgeom
    linarith
  have herr_sub : ∑ j ∈ Finset.Icc jMin z, err j ≤ 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_left hj) (fun j _ _ => by dsimp only [err]; split_ifs <;> positivity)).trans herr_sum
  have hsum_le := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib] at hsum_le
  linarith [sum_inv_Icc_ge_log hj hz]

/-- Quadratic-tail prime sum bound: `∑_{j = jMin}^z I_q(j) / q^{2j} ≤ 2 / (jMin * q^{jMin})`. -/
theorem sum_Iq_div_qpow_sq_le {jMin z : ℕ} (hj : 1 ≤ jMin) :
    ∑ j ∈ Finset.Icc jMin z, (Iq K j : ℝ) / ((qK K : ℝ) ^ j) ^ 2 ≤
      2 / ((jMin : ℝ) * (qK K : ℝ) ^ jMin) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hq2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hjpos : (0 : ℝ) < (jMin : ℝ) := by exact_mod_cast (by omega : 0 < jMin)
  have hpt : ∀ j ∈ Finset.Icc jMin z,
      (Iq K j : ℝ) / ((qK K : ℝ) ^ j) ^ 2 ≤ (1 / (jMin : ℝ)) * ((qK K : ℝ)⁻¹) ^ j := by
    intro j hjmem
    have hj_ge : jMin ≤ j := (Finset.mem_Icc.mp hjmem).1
    have hj1 : 1 ≤ j := le_trans hj hj_ge
    have hup : (j : ℝ) * (Iq K j : ℝ) ≤ (qK K : ℝ) ^ j := by exact_mod_cast Iq_upper_bound (K := K) hj1
    have hjR : (jMin : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge
    have hup' : (jMin : ℝ) * (Iq K j : ℝ) ≤ (qK K : ℝ) ^ j :=
      (mul_le_mul_of_nonneg_right hjR (Nat.cast_nonneg _)).trans hup
    rw [show (1 / (jMin : ℝ)) * ((qK K : ℝ)⁻¹) ^ j = 1 / ((jMin : ℝ) * (qK K : ℝ) ^ j) by rw [inv_pow]; field_simp,
      sq, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (Iq K j : ℝ) * ((jMin : ℝ) * (qK K : ℝ) ^ j) = ((jMin : ℝ) * (Iq K j : ℝ)) * (qK K : ℝ) ^ j := by ring
    rw [h1, one_mul]
    exact mul_le_mul_of_nonneg_right hup' (by positivity)
  calc ∑ j ∈ Finset.Icc jMin z, (Iq K j : ℝ) / ((qK K : ℝ) ^ j) ^ 2
      ≤ ∑ j ∈ Finset.Icc jMin z, (1 / (jMin : ℝ)) * ((qK K : ℝ)⁻¹) ^ j := Finset.sum_le_sum hpt
    _ = (1 / (jMin : ℝ)) * ∑ j ∈ Finset.Icc jMin z, ((qK K : ℝ)⁻¹) ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / (jMin : ℝ)) * (2 * ((qK K : ℝ)⁻¹) ^ jMin) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases hle : jMin ≤ z
        · have hsh : ∑ j ∈ Finset.Icc jMin z, ((qK K : ℝ)⁻¹) ^ j =
              ((qK K : ℝ)⁻¹) ^ jMin * ∑ i ∈ Finset.range (z - jMin + 1), ((qK K : ℝ)⁻¹) ^ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun j _ => j - jMin)
              (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).1; have := (Finset.mem_Icc.mp hj).2; omega))
              (fun j₁ h1 j₂ h2 heq => by have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega)
              (fun i hi => ⟨i + jMin, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
              (fun j hj => by rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hj).1])
          rw [hsh]
          have hinv_le : (qK K : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hqpos (by norm_num)]; linarith
          have hgeom : ∑ i ∈ Finset.range (z - jMin + 1), ((qK K : ℝ)⁻¹) ^ i ≤ 2 := by
            calc _ ≤ ∑ i ∈ Finset.range (z - jMin + 1), (1 / 2 : ℝ) ^ i :=
                  Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (by positivity) hinv_le i)
              _ = ((1 / 2 : ℝ) ^ (z - jMin + 1) - 1) / (1 / 2 - 1) :=
                  geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (z - jMin + 1)
              _ ≤ 2 := by
                  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (z - jMin + 1) := by positivity
                  rw [show ((1 / 2 : ℝ) ^ (z - jMin + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (z - jMin + 1) by ring]
                  linarith
          nlinarith [pow_nonneg (inv_nonneg.mpr hqpos.le) jMin]
        · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]; positivity
    _ = 2 / ((jMin : ℝ) * (qK K : ℝ) ^ jMin) := by rw [inv_pow]; field_simp

end SuperPolyChar2.Part32c
