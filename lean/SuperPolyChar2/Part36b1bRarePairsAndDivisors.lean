import SuperPolyChar2.Part36b1aCompositeApDensities

/-!
# Frontier 5B v2 — Part 36b1b: Polynomial Divisor Bound & Patched Rare-Pair Degeneracy Counting

Implements Referee Patch 1 for Theorem 5B-1 over any char-2 finite field `K`:
1. `monicDegLeFinsetK`, `monicDivisorsK`, `card_monicDivisorsK_eq_prod`, and the explicit
   polynomial divisor bound `tauK_le_const_mul_rpow`:
   `∀ ε > 0, ∃ C > 0, ∀ f monic, ((monicDivisorsK f).card : ℝ) ≤ C * q^(ε * deg f)`.
2. `card_rare_sq_pairs_le`: uniformly for ALL `B ≥ 1` and ALL nonzero `H ∈ K[X]` (covering both
   `H = h` for `G_D = 0` and `H = X * h` for `G_E = 0`, including arbitrary moving `N ∈ M_n`!):
   `#{(b₁, b₂) ∈ M_B^2 : b₁ ≠ b₂ ∧ ∃ U, b₁ b₂ (b₁ + b₂) H = U^2} / q^(2B) ≤ C * q^(-(1 - ε) B)`.
   Includes the `deg S₀ < 2B` restriction, the `S₀ = 1` pair bound `O(q^{-(1-ε)B})`, and the
   exact `2 × 2` Cramer-rule uniqueness over `K[X]` with determinant `split1K S₀ ≠ 0`.
-/

namespace SuperPolyChar2.Part36b1b

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C
open Char2Chowla.Part29b
open Char2Chowla.Part29c1
open SuperPolyChar2.FrobObstruction
open SuperPolyChar2.Part36b1a
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## Section 1: Monic Divisors & Explicit Polynomial Divisor Bound -/

/-- Finset of all monic polynomials of degree `≤ N` over `K`. -/
noncomputable def monicDegLeFinsetK (K : Type*) [Field K] [Fintype K] (N : ℕ) : Finset K[X] :=
  (Finset.range (N + 1)).biUnion (fun j =>
    letI : Fintype (MonicDegK K j) := fintypeMonicDegK K j
    (Finset.univ : Finset (MonicDegK K j)).image Subtype.val)

omit [CharP K 2] in
theorem mem_monicDegLeFinsetK {N : ℕ} {d : K[X]} :
    d ∈ monicDegLeFinsetK K N ↔ d.Monic ∧ d.natDegree ≤ N := by
  unfold monicDegLeFinsetK
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, ⟨p, hpm, hpd⟩, hp⟩
    change p = d at hp; subst hp
    exact ⟨hpm, by omega⟩
  · rintro ⟨hdm, hdd⟩
    exact ⟨d.natDegree, by omega, ⟨d, hdm, rfl⟩, rfl⟩

/-- Finset of all monic divisors of a polynomial `f ∈ K[X]`. -/
noncomputable def monicDivisorsK (f : K[X]) : Finset K[X] :=
  (monicDegLeFinsetK K f.natDegree).filter (fun d => d ∣ f)

omit [CharP K 2] in
theorem mem_monicDivisorsK {f d : K[X]} (hf : f ≠ 0) :
    d ∈ monicDivisorsK (K := K) f ↔ d.Monic ∧ d ∣ f := by
  unfold monicDivisorsK
  rw [Finset.mem_filter, mem_monicDegLeFinsetK]
  exact ⟨fun ⟨⟨hm, _⟩, hd⟩ => ⟨hm, hd⟩, fun ⟨hm, hd⟩ => ⟨⟨hm, Polynomial.natDegree_le_of_dvd hd hf⟩, hd⟩⟩

omit [CharP K 2] in
/-- Exact cardinality of `monicDivisorsK f` for monic `f`: `∏_{P ∈ irredSuppK f} (multK f P + 1)`. -/
theorem card_monicDivisorsK_eq_prod {f : K[X]} (hf : f.Monic) :
    (monicDivisorsK (K := K) f).card = ∏ P ∈ irredSuppK f, (multK f P + 1) := by
  let expType := ∀ P : irredSuppK f, Fin (multK f P.1 + 1)
  let mkDiv : expType → K[X] := fun e => ∏ P : irredSuppK f, P.1 ^ (e P).1
  have hcard_e : Fintype.card expType = ∏ P ∈ irredSuppK f, (multK f P + 1) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact Finset.prod_coe_sort (irredSuppK f) (fun P => multK f P + 1)
  rw [← hcard_e]
  symm
  refine Finset.card_nbij (s := Finset.univ) (t := monicDivisorsK (K := K) f) mkDiv ?_ ?_ ?_
  · intro e _
    exact Finset.mem_coe.mpr ((mem_monicDivisorsK hf.ne_zero).mpr
      ⟨Polynomial.monic_prod_of_monic _ _ (fun P _ => (monic_of_mem_irredSuppK P.2).pow _), by
        conv_rhs => rw [monic_eq_prod_irredSuppK hf]
        rw [← Finset.prod_coe_sort (irredSuppK f) (fun P => P ^ multK f P)]
        exact Finset.prod_dvd_prod_of_dvd _ _ (fun P _ => pow_dvd_pow P.1 (Nat.lt_succ_iff.mp (e P).2))⟩)
  · intro e₁ _ e₂ _ heq
    funext P
    apply Fin.ext
    have hPm := monic_of_mem_irredSuppK P.2
    have hPpr := prime_of_mem_irredSuppK P.2
    have hmult_mk : ∀ e : expType, multK (mkDiv e) P.1 = (e P).1 := fun e => by
      dsimp only [mkDiv]
      have hne : ∀ Q : irredSuppK f, Q.1 ^ (e Q).1 ≠ 0 := fun Q => ((monic_of_mem_irredSuppK Q.2).pow _).ne_zero
      have hprod_mult : ∀ (s : Finset (irredSuppK f)),
          multK (∏ Q ∈ s, Q.1 ^ (e Q).1) P.1 = ∑ Q ∈ s, multK (Q.1 ^ (e Q).1) P.1 := fun s => by
        induction s using Finset.induction_on with
        | empty => simp [multK]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          have hs0 : (∏ Q ∈ s, Q.1 ^ (e Q).1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun Q _ => hne Q)
          unfold multK at ih ⊢
          rw [UniqueFactorizationMonoid.normalizedFactors_mul (hne a) hs0, Multiset.count_add, ih]
      rw [hprod_mult Finset.univ, Finset.sum_eq_single P]
      · have hge : (e P).1 ≤ multK (P.1 ^ (e P).1) P.1 :=
          (pow_dvd_iff_multK_le hPm hPpr (hne P) (e P).1).mp dvd_rfl
        have hle : multK (P.1 ^ (e P).1) P.1 ≤ (e P).1 := by
          by_contra hgt; push Not at hgt
          have hdvd : P.1 ^ ((e P).1 + 1) ∣ P.1 ^ (e P).1 :=
            (pow_dvd_iff_multK_le hPm hPpr (hne P) _).mpr hgt
          have hdeg := Polynomial.natDegree_le_of_dvd hdvd (hne P)
          rw [hPm.natDegree_pow, hPm.natDegree_pow] at hdeg
          have hPpos : 0 < P.1.natDegree := Irreducible.natDegree_pos hPpr.irreducible
          nlinarith
        omega
      · intro Q _ hQP
        have hQne : Q.1 ≠ P.1 := fun h => hQP (Subtype.ext h)
        have hQm := monic_of_mem_irredSuppK Q.2
        have hQpr := prime_of_mem_irredSuppK Q.2
        by_contra hne0
        have hd : P.1 ∣ Q.1 ^ (e Q).1 := (dvd_iff_multK_pos hPm hPpr (hne Q)).mpr (Nat.pos_of_ne_zero hne0)
        exact hQne (monic_prime_dvd_prime_eq hPm hQm hPpr hQpr (hPpr.dvd_of_dvd_pow hd)).symm
      · intro hnot; exact absurd (Finset.mem_univ P) hnot
    rw [← hmult_mk e₁, ← hmult_mk e₂, heq]
  · intro d hd
    obtain ⟨hdm, hdf⟩ := (mem_monicDivisorsK hf.ne_zero).mp (Finset.mem_coe.mp hd)
    have hle : ∀ P : irredSuppK f, multK d P.1 ≤ multK f P.1 := fun P =>
      (pow_dvd_iff_multK_le (monic_of_mem_irredSuppK P.2) (prime_of_mem_irredSuppK P.2) hf.ne_zero _).mp
        (dvd_trans ((pow_dvd_iff_multK_le (monic_of_mem_irredSuppK P.2) (prime_of_mem_irredSuppK P.2) hdm.ne_zero _).mpr le_rfl) hdf)
    refine ⟨fun P => ⟨multK d P.1, Nat.lt_succ_of_le (hle P)⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    dsimp only [mkDiv]
    have hsub : irredSuppK d ⊆ irredSuppK f := fun P hP => by
      obtain ⟨hPm, hPirr, hPd⟩ := (mem_irredSuppK_iff hdm.ne_zero).mp hP
      exact (mem_irredSuppK_iff hf.ne_zero).mpr ⟨hPm, hPirr, dvd_trans hPd hdf⟩
    rw [Finset.prod_coe_sort (irredSuppK f) (fun P => P ^ multK d P),
      ← Finset.prod_subset hsub (fun P hPf hPnot => by
        have h0 : multK d P = 0 := by
          by_contra hpos
          exact hPnot ((mem_irredSuppK_iff hdm.ne_zero).mpr ⟨monic_of_mem_irredSuppK hPf,
            irreducible_of_mem_irredSuppK hPf,
            (dvd_iff_multK_pos (monic_of_mem_irredSuppK hPf) (prime_of_mem_irredSuppK hPf) hdm.ne_zero).mpr (Nat.pos_of_ne_zero hpos)⟩)
        rw [h0, pow_zero])]
    exact (monic_eq_prod_irredSuppK hdm).symm

/-- **Explicit Polynomial Divisor Bound** over any finite field `K`:
`∀ ε > 0, ∃ C > 0, ∀ f : K[X], f.Monic → ((monicDivisorsK f).card : ℝ) ≤ C * q^(ε * deg f)`. -/
theorem tauK_le_const_mul_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : K[X], f.Monic →
      ((monicDivisorsK (K := K) f).card : ℝ) ≤ C * (qK K : ℝ) ^ (ε * (f.natDegree : ℝ)) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by linarith
  have hlogq : 0 < Real.log (qK K : ℝ) := Real.log_pos (by linarith)
  set L : ℕ := Nat.ceil (1 / ε)
  set c : ℝ := min 1 (ε * Real.log (qK K : ℝ))
  have hc_pos : 0 < c := lt_min zero_lt_one (mul_pos hε hlogq)
  have hc_le1 : c ≤ 1 := min_le_left _ _
  have hcinv_ge1 : 1 ≤ c⁻¹ := (one_le_inv₀ hc_pos).mpr hc_le1
  set C : ℝ := (c⁻¹) ^ (smoothPrimesK K L).card
  refine ⟨C, by positivity, fun f hf => ?_⟩
  rw [card_monicDivisorsK_eq_prod hf, Nat.cast_prod]
  have hdeg_f : (f.natDegree : ℝ) = ∑ P ∈ irredSuppK f, ((multK f P : ℝ) * (P.natDegree : ℝ)) := by
    have hnat : f.natDegree = ∑ P ∈ irredSuppK f, multK f P * P.natDegree := by
      conv_lhs => rw [monic_eq_prod_irredSuppK hf]
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => (monic_of_mem_irredSuppK hP).pow _)]
      exact Finset.sum_congr rfl (fun P hP => (monic_of_mem_irredSuppK hP).natDegree_pow _)
    rw [hnat, Nat.cast_sum]; exact Finset.sum_congr rfl (fun _ _ => by push_cast; rfl)
  have hqpow_prod : (qK K : ℝ) ^ (ε * (f.natDegree : ℝ)) =
      ∏ P ∈ irredSuppK f, (qK K : ℝ) ^ (ε * (multK f P : ℝ) * (P.natDegree : ℝ)) := by
    rw [hdeg_f, Finset.mul_sum]
    simp_rw [Real.rpow_def_of_pos hqpos]
    rw [← Real.exp_sum]
    congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hqpow_prod, ← div_le_iff₀ (Finset.prod_pos (fun _ _ => Real.rpow_pos_of_pos hqpos _)),
    ← Finset.prod_div_distrib]
  have hfac : ∀ P ∈ irredSuppK f,
      ((multK f P + 1 : ℕ) : ℝ) / (qK K : ℝ) ^ (ε * (multK f P : ℝ) * (P.natDegree : ℝ)) ≤
      if P.natDegree ≤ L then c⁻¹ else 1 := fun P hP => by
    have he1 : 1 ≤ multK f P := multK_pos_of_mem_irredSuppK hP
    have hP1 : 1 ≤ P.natDegree := Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP)
    split_ifs with hPL
    · rw [div_le_iff₀ (Real.rpow_pos_of_pos hqpos _)]
      have h1 : 1 + (multK f P : ℝ) * (ε * Real.log (qK K : ℝ)) ≤
          (qK K : ℝ) ^ (ε * (multK f P : ℝ) * (P.natDegree : ℝ)) := by
        rw [Real.rpow_def_of_pos hqpos]
        have hexp_ge : (multK f P : ℝ) * (ε * Real.log (qK K : ℝ)) ≤
            Real.log (qK K : ℝ) * (ε * (multK f P : ℝ) * (P.natDegree : ℝ)) := by
          have hP1R : (1 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hP1
          have hnn : 0 ≤ Real.log (qK K : ℝ) * (ε * (multK f P : ℝ)) := by positivity
          nlinarith
        linarith [Real.add_one_le_exp (Real.log (qK K : ℝ) * (ε * (multK f P : ℝ) * (P.natDegree : ℝ)))]
      have h2 : c * ((multK f P + 1 : ℕ) : ℝ) ≤ 1 + (multK f P : ℝ) * (ε * Real.log (qK K : ℝ)) := by
        push_cast; have hc2 : c ≤ ε * Real.log (qK K : ℝ) := min_le_right _ _
        nlinarith [show (0 : ℝ) ≤ (multK f P : ℝ) by positivity]
      have h3 : ((multK f P + 1 : ℕ) : ℝ) ≤ c⁻¹ * (1 + (multK f P : ℝ) * (ε * Real.log (qK K : ℝ))) := by
        rw [← le_div_iff₀' hc_pos, div_eq_inv_mul] at h2; exact h2
      exact h3.trans (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_pos.le))
    · push Not at hPL
      rw [div_le_one (Real.rpow_pos_of_pos hqpos _)]
      have hεP : 1 ≤ ε * (P.natDegree : ℝ) := by
        have hL : 1 / ε ≤ (L : ℝ) := Nat.le_ceil (1 / ε)
        have hPLR : (L : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast le_of_lt hPL
        have := (div_le_iff₀ hε).mp (hL.trans hPLR); linarith
      have hpow_ge : (2 : ℝ) ^ (multK f P) ≤ (qK K : ℝ) ^ (ε * (multK f P : ℝ) * (P.natDegree : ℝ)) := by
        calc (2 : ℝ) ^ (multK f P) ≤ (qK K : ℝ) ^ (multK f P) := pow_le_pow_left₀ (by norm_num) hqge2 _
          _ = (qK K : ℝ) ^ ((multK f P : ℝ)) := (Real.rpow_natCast _ _).symm
          _ ≤ (qK K : ℝ) ^ (ε * (multK f P : ℝ) * (P.natDegree : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hqge1 (by nlinarith [show (0 : ℝ) ≤ (multK f P : ℝ) by positivity])
      have h2e : ((multK f P + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (multK f P) := by
        have hnat : ∀ n : ℕ, n + 1 ≤ 2 ^ n := fun n => by
          induction n with
          | zero => norm_num
          | succ k ihk => rw [pow_succ]; omega
        exact_mod_cast hnat (multK f P)
      exact h2e.trans hpow_ge
  calc _ ≤ ∏ P ∈ irredSuppK f, (if P.natDegree ≤ L then c⁻¹ else 1) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) hfac
    _ = ∏ P ∈ (irredSuppK f).filter (fun P => P.natDegree ≤ L), c⁻¹ := by
        rw [← Finset.prod_filter_mul_prod_filter_not (irredSuppK f) (fun P => P.natDegree ≤ L)]
        have h1 : (∏ P ∈ (irredSuppK f).filter (fun P => P.natDegree ≤ L), (if P.natDegree ≤ L then c⁻¹ else 1)) =
            ∏ _P ∈ (irredSuppK f).filter (fun P => P.natDegree ≤ L), c⁻¹ :=
          Finset.prod_congr rfl (fun P hP => ite_eq_left (Finset.mem_filter.mp hP).2)
        have h2 : (∏ P ∈ (irredSuppK f).filter (fun P => ¬ (P.natDegree ≤ L)), (if P.natDegree ≤ L then c⁻¹ else 1)) = 1 :=
          Finset.prod_eq_one (fun P hP => ite_eq_right (Finset.mem_filter.mp hP).2)
        rw [h1, h2, mul_one]
    _ = (c⁻¹) ^ ((irredSuppK f).filter (fun P => P.natDegree ≤ L)).card := by rw [Finset.prod_const]
    _ ≤ C := pow_le_pow_right₀ hcinv_ge1 (Finset.card_le_card (fun P hP => by
        have h1 := Finset.mem_filter.mp hP
        exact mem_smoothPrimesK_iff.mpr ⟨monic_of_mem_irredSuppK h1.1, irreducible_of_mem_irredSuppK h1.1, h1.2⟩))

/-! ## Section 2: Algebraic Square-Decomposition Helpers & Rare-Pair Counting (Patch 1) -/

omit [Fintype K] [CharP K 2] in
private theorem multK_C_mul_36b {c : K} (hc : c ≠ 0) (f P : K[X]) :
    multK (Polynomial.C c * f) P = multK f P := by
  by_cases hf0 : f = 0
  · simp [hf0, multK]
  unfold multK
  have hu : IsUnit (Polynomial.C c) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hu.ne_zero hf0,
    UniqueFactorizationMonoid.normalizedFactors_of_isUnit hu, zero_add]

omit [Fintype K] [CharP K 2] in
private theorem dvd_of_sq_dvd_sq_36b {A B : K[X]} (h : A ^ 2 ∣ B ^ 2) : A ∣ B := by
  by_cases hB0 : B = 0
  · rw [hB0]; exact dvd_zero A
  by_cases hA0 : A = 0
  · rw [hA0, zero_pow (by decide)] at h
    exact absurd (zero_dvd_iff.mp h) (pow_ne_zero 2 hB0)
  set cA := A.leadingCoeff; have hcA : cA ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA0
  set cB := B.leadingCoeff; have hcB : cB ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB0
  set Am := Polynomial.C cA⁻¹ * A; set Bm := Polynomial.C cB⁻¹ * B
  have hAm : Am.Monic := by rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hcA]
  have hBm : Bm.Monic := by rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hcB]
  have hA2B2 : Am ^ 2 ∣ Bm ^ 2 := by
    obtain ⟨q, hq⟩ := h
    refine ⟨Polynomial.C (cB⁻¹ ^ 2 * cA ^ 2) * q, ?_⟩
    dsimp only [Am, Bm]; rw [mul_pow, mul_pow, hq, map_mul, map_pow, map_pow]
    have hc1 : Polynomial.C cA⁻¹ ^ 2 * Polynomial.C cA ^ 2 = 1 := by
      rw [← mul_pow, ← map_mul, inv_mul_cancel₀ hcA, map_one, one_pow]
    calc Polynomial.C cB⁻¹ ^ 2 * (A ^ 2 * q)
        = Polynomial.C cB⁻¹ ^ 2 * ((Polynomial.C cA⁻¹ ^ 2 * Polynomial.C cA ^ 2) * (A ^ 2 * q)) := by rw [hc1, one_mul]
      _ = _ := by ring
  have hle_m : ∀ P ∈ irredSuppK Am, multK Am P ≤ multK Bm P := fun P hP => by
    have hPm := monic_of_mem_irredSuppK hP; have hPpr := prime_of_mem_irredSuppK hP
    have hP2A : P ^ (2 * multK Am P) ∣ Am ^ 2 := by
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd ((pow_dvd_iff_multK_le hPm hPpr hAm.ne_zero _).mpr le_rfl) 2
    have h3 := (pow_dvd_iff_multK_le hPm hPpr (hBm.pow 2).ne_zero _).mp (dvd_trans hP2A hA2B2)
    have h4 : multK (Bm ^ 2) P = 2 * multK Bm P := by
      unfold multK; rw [sq, UniqueFactorizationMonoid.normalizedFactors_mul hBm.ne_zero hBm.ne_zero, Multiset.count_add]; ring
    omega
  have hsub : irredSuppK Am ⊆ irredSuppK Bm := fun P hP => by
    have hpos := multK_pos_of_mem_irredSuppK hP; have hle := hle_m P hP
    exact (mem_irredSuppK_iff hBm.ne_zero).mpr ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP,
      (dvd_iff_multK_pos (monic_of_mem_irredSuppK hP) (prime_of_mem_irredSuppK hP) hBm.ne_zero).mpr (by omega)⟩
  have hAmBm : Am ∣ Bm := by
    rw [monic_eq_prod_irredSuppK hAm, monic_eq_prod_irredSuppK hBm]
    exact dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ (fun P hP => pow_dvd_pow P (hle_m P hP)))
      (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  obtain ⟨t, ht⟩ := hAmBm
  exact ⟨Polynomial.C (cB * cA⁻¹) * t, by
    have hBeq : B = Polynomial.C cB * Bm := by dsimp only [Bm]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hcB, map_one, one_mul]
    rw [hBeq, ht]; dsimp only [Am]; rw [map_mul]; ring⟩

omit [Fintype K] in
private theorem isCoprime_div_gcd_add_36b {b₁ b₂ : K[X]} (hb1 : b₁ ≠ 0) (hb2 : b₂ ≠ 0) :
    let d := monicGcdK b₁ b₂
    IsCoprime (b₂ /ₘ d) ((b₁ + b₂) /ₘ d) := by
  intro d
  have hdm : d.Monic := monicGcdK_monic _ _
  have hdb1 : d ∣ b₁ := monicGcdK_dvd_left (Or.inl hb1)
  have hdb2 : d ∣ b₂ := monicGcdK_dvd_right (Or.inl hb1)
  set u := b₂ /ₘ d; set v := (b₁ + b₂) /ₘ d
  have hdu : d * u = b₂ := by have h := Polynomial.modByMonic_add_div b₂ d; rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr hdb2, zero_add] at h
  have hdv : d * v = b₁ + b₂ := by have h := Polynomial.modByMonic_add_div (b₁ + b₂) d; rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr (dvd_add hdb1 hdb2), zero_add] at h
  have hu0 : u ≠ 0 := fun h0 => hb2 (by rw [← hdu, h0, mul_zero])
  by_contra hncop
  have hgab := EuclideanDomain.gcd_eq_gcd_ab u v
  have hgnu : ¬ IsUnit (EuclideanDomain.gcd u v) := fun hu => by
    obtain ⟨uu, huu⟩ := hu; rw [← huu] at hgab
    exact hncop ⟨↑uu⁻¹ * EuclideanDomain.gcdA u v, ↑uu⁻¹ * EuclideanDomain.gcdB u v, by
      calc _ = ↑uu⁻¹ * (u * EuclideanDomain.gcdA u v + v * EuclideanDomain.gcdB u v) := by ring
        _ = ↑uu⁻¹ * ↑uu := by rw [← hgab]
        _ = 1 := Units.inv_mul uu⟩
  have hg0 : EuclideanDomain.gcd u v ≠ 0 := fun h0 => hu0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  obtain ⟨P, hPirr, hPg⟩ := WfDvdMonoid.exists_irreducible_factor hgnu hg0
  have hPu : P ∣ u := dvd_trans hPg (EuclideanDomain.gcd_dvd_left u v)
  have hPv : P ∣ v := dvd_trans hPg (EuclideanDomain.gcd_dvd_right u v)
  have hdPb2 : d * P ∣ b₂ := hdu ▸ mul_dvd_mul_left d hPu
  have hdPb1 : d * P ∣ b₁ := by
    have := dvd_add (hdv ▸ mul_dvd_mul_left d hPv) hdPb2
    rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero] at this
  obtain ⟨t, ht⟩ := dvd_monicGcdK (Or.inl hb1) hdPb1 hdPb2
  exact hPirr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨t, mul_left_cancel₀ hdm.ne_zero (by rw [mul_one, ← mul_assoc]; exact ht.symm)⟩)

private theorem isSquare_of_monic_even_mult {f : K[X]} (hf0 : f ≠ 0)
    (heven : ∀ P ∈ irredSuppK f, Even (multK f P)) : ∃ u : K[X], f = u ^ 2 := by
  set c := f.leadingCoeff; have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  set fm := Polynomial.C c⁻¹ * f
  have hfm : fm.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hc]
  set r := ∏ P ∈ irredSuppK fm, P ^ (multK fm P / 2)
  have hfm_sq : fm = r ^ 2 := by
    conv_lhs => rw [monic_eq_prod_irredSuppK hfm]
    dsimp only [r]; rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun P hP => ?_)
    rw [← pow_mul]
    have hP' : P ∈ irredSuppK f := by rwa [irredSuppK_C_mul (inv_ne_zero hc)] at hP
    have hmeq : multK fm P = multK f P := multK_C_mul_36b (inv_ne_zero hc) f P
    rcases heven P hP' with ⟨k, hk⟩
    congr 1; omega
  refine ⟨Polynomial.C (sqrtK c) * r, ?_⟩
  rw [mul_pow, ← map_pow, sq_sqrtK, ← hfm_sq]
  dsimp only [fm]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]

private theorem sqfree_coprime_sq_decomp {S u v U : K[X]}
    (hSm : S.Monic) (hSsf : Squarefree S) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hcop : IsCoprime u v) (hsq : S * u * v = U ^ 2) :
    let s₁ := monicGcdK S u
    let s₂ := monicGcdK S v
    s₁ * s₂ = S ∧ (∃ x : K[X], u = s₁ * x ^ 2) ∧ (∃ y : K[X], v = s₂ * y ^ 2) := by
  intro s₁ s₂
  have hs1m : s₁.Monic := monicGcdK_monic _ _
  have hs2m : s₂.Monic := monicGcdK_monic _ _
  have hs1S : s₁ ∣ S := monicGcdK_dvd_left (Or.inl hSm.ne_zero)
  have hs1u : s₁ ∣ u := monicGcdK_dvd_right (Or.inl hSm.ne_zero)
  have hs2S : s₂ ∣ S := monicGcdK_dvd_left (Or.inl hSm.ne_zero)
  have hs2v : s₂ ∣ v := monicGcdK_dvd_right (Or.inl hSm.ne_zero)
  have hmult_S : ∀ P : K[X], P.Monic → Prime P → multK S P ≤ 1 := fun P hPm hPpr => by
    by_contra hgt; push Not at hgt
    have hP2 : P ^ 2 ∣ S := (pow_dvd_iff_multK_le hPm hPpr hSm.ne_zero 2).mpr (by omega)
    rw [sq] at hP2; exact hPpr.not_isUnit (hSsf P hP2)
  have hmult_even : ∀ P : K[X], P.Monic → Prime P → Even (multK S P + multK u P + multK v P) := fun P hPm hPpr => by
    have hU0 : U ≠ 0 := fun h0 => mul_ne_zero (mul_ne_zero hSm.ne_zero hu0) hv0 (by rw [hsq, h0, zero_pow (by decide)])
    have h1 : multK (S * u * v) P = multK S P + multK u P + multK v P := by
      unfold multK
      rw [UniqueFactorizationMonoid.normalizedFactors_mul (mul_ne_zero hSm.ne_zero hu0) hv0,
        UniqueFactorizationMonoid.normalizedFactors_mul hSm.ne_zero hu0, Multiset.count_add, Multiset.count_add]
    have h2 : multK (U ^ 2) P = 2 * multK U P := by
      unfold multK; rw [sq, UniqueFactorizationMonoid.normalizedFactors_mul hU0 hU0, Multiset.count_add]; ring
    exact ⟨multK U P, by linarith [h1 ▸ hsq ▸ h2]⟩
  have hcop_mult : ∀ P : K[X], P.Monic → Prime P → multK u P = 0 ∨ multK v P = 0 := fun P hPm hPpr => by
    by_contra h; push Not at h
    exact hPpr.not_isUnit (hcop.isUnit_of_dvd' ((dvd_iff_multK_pos hPm hPpr hu0).mpr (Nat.pos_of_ne_zero h.1))
      ((dvd_iff_multK_pos hPm hPpr hv0).mpr (Nat.pos_of_ne_zero h.2)))
  have hs12_eq : s₁ * s₂ = S := by
    have hcop12 : IsCoprime s₁ s₂ := by
      obtain ⟨a, b, hab⟩ := hcop
      obtain ⟨q₁, hq₁⟩ := hs1u; obtain ⟨q₂, hq₂⟩ := hs2v
      exact ⟨a * q₁, b * q₂, by linear_combination hab - a * hq₁ - b * hq₂⟩
    have h12S : s₁ * s₂ ∣ S := hcop12.mul_dvd hs1S hs2S
    have hS12 : S ∣ s₁ * s₂ := by
      conv_lhs => rw [monic_eq_prod_irredSuppK hSm]
      have hprod : ∀ T : Finset K[X], (∀ P ∈ T, P.Monic ∧ Prime P ∧ P ∣ s₁ * s₂) → (∏ P ∈ T, P) ∣ s₁ * s₂ := fun T => by
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | insert a t hat ih =>
          intro hT; rw [Finset.prod_insert hat]
          have ha := hT a (Finset.mem_insert_self a t)
          have ht : ∀ P ∈ t, P.Monic ∧ Prime P ∧ P ∣ s₁ * s₂ := fun P hP => hT P (Finset.mem_insert_of_mem hP)
          have hca : IsCoprime a (∏ P ∈ t, P) := IsCoprime.prod_right (fun P hP =>
            ha.2.1.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
              hat (monic_prime_dvd_prime_eq ha.1 (ht P hP).1 ha.2.1 (ht P hP).2.1 hd ▸ hP)))
          exact hca.mul_dvd ha.2.2 (ih ht)
      have hS_prod : (∏ P ∈ irredSuppK S, P ^ multK S P) = ∏ P ∈ irredSuppK S, P :=
        Finset.prod_congr rfl (fun P hP => by
          have h1 := multK_pos_of_mem_irredSuppK hP
          have h2 := hmult_S P (monic_of_mem_irredSuppK hP) (prime_of_mem_irredSuppK hP)
          rw [show multK S P = 1 by omega, pow_one])
      rw [hS_prod]
      refine hprod (irredSuppK S) (fun P hP => ?_)
      have hPm := monic_of_mem_irredSuppK hP; have hPpr := prime_of_mem_irredSuppK hP
      have hPS : P ∣ S := ((mem_irredSuppK_iff hSm.ne_zero).mp hP).2.2
      have hmS1 : multK S P = 1 := by have := multK_pos_of_mem_irredSuppK hP; have := hmult_S P hPm hPpr; omega
      rcases hmult_even P hPm hPpr with ⟨k, hk⟩
      refine ⟨hPm, hPpr, ?_⟩
      by_cases hPu : P ∣ u
      · exact dvd_mul_of_dvd_left (dvd_monicGcdK (Or.inl hSm.ne_zero) hPS hPu) s₂
      · have hmu0 : multK u P = 0 := by
          by_contra hne; exact hPu ((dvd_iff_multK_pos hPm hPpr hu0).mpr (Nat.pos_of_ne_zero hne))
        have hmvpos : 0 < multK v P := by omega
        have hPv : P ∣ v := (dvd_iff_multK_pos hPm hPpr hv0).mpr hmvpos
        exact dvd_mul_of_dvd_right (dvd_monicGcdK (Or.inl hSm.ne_zero) hPS hPv) s₁
    exact Polynomial.eq_of_monic_of_associated (hs1m.mul hs2m) hSm (associated_of_dvd_dvd h12S hS12)
  have hu_fac : ∃ x : K[X], u = s₁ * x ^ 2 := by
    obtain ⟨q, hq⟩ := hs1u
    have hq0 : q ≠ 0 := fun h0 => hu0 (by rw [hq, h0, mul_zero])
    obtain ⟨x, hx⟩ := isSquare_of_monic_even_mult hq0 (fun P hP => by
      have hPm := monic_of_mem_irredSuppK hP; have hPpr := prime_of_mem_irredSuppK hP
      have hm_eq : multK u P = multK s₁ P + multK q P := by
        unfold multK; rw [hq, UniqueFactorizationMonoid.normalizedFactors_mul hs1m.ne_zero hq0, Multiset.count_add]
      have hm_u_pos : 0 < multK u P := by have := multK_pos_of_mem_irredSuppK hP; omega
      have hmv0 : multK v P = 0 := (hcop_mult P hPm hPpr).resolve_left (by omega)
      have hmS_eq_s1 : multK S P = multK s₁ P := by
        have hle : multK s₁ P ≤ multK S P :=
          (pow_dvd_iff_multK_le hPm hPpr hSm.ne_zero _).mp (dvd_trans ((pow_dvd_iff_multK_le hPm hPpr hs1m.ne_zero _).mpr le_rfl) hs1S)
        have hge : multK S P ≤ multK s₁ P := by
          by_cases hPS : P ∣ S
          · have hPs1 : P ∣ s₁ := dvd_monicGcdK (Or.inl hSm.ne_zero) hPS ((dvd_iff_multK_pos hPm hPpr hu0).mpr hm_u_pos)
            have h1 : 1 ≤ multK s₁ P := (dvd_iff_multK_pos hPm hPpr hs1m.ne_zero).mp hPs1
            have := hmult_S P hPm hPpr; omega
          · have h0 : multK S P = 0 := by by_contra hne; exact hPS ((dvd_iff_multK_pos hPm hPpr hSm.ne_zero).mpr (Nat.pos_of_ne_zero hne))
            omega
        omega
      rcases hmult_even P hPm hPpr with ⟨k, hk⟩
      exact ⟨k - multK s₁ P, by omega⟩)
    exact ⟨x, by rw [hq, hx]⟩
  have hv_fac : ∃ y : K[X], v = s₂ * y ^ 2 := by
    obtain ⟨q, hq⟩ := hs2v
    have hq0 : q ≠ 0 := fun h0 => hv0 (by rw [hq, h0, mul_zero])
    obtain ⟨y, hy⟩ := isSquare_of_monic_even_mult hq0 (fun P hP => by
      have hPm := monic_of_mem_irredSuppK hP; have hPpr := prime_of_mem_irredSuppK hP
      have hm_eq : multK v P = multK s₂ P + multK q P := by
        unfold multK; rw [hq, UniqueFactorizationMonoid.normalizedFactors_mul hs2m.ne_zero hq0, Multiset.count_add]
      have hm_v_pos : 0 < multK v P := by have := multK_pos_of_mem_irredSuppK hP; omega
      have hmu0 : multK u P = 0 := (hcop_mult P hPm hPpr).resolve_right (by omega)
      have hmS_eq_s2 : multK S P = multK s₂ P := by
        have hle : multK s₂ P ≤ multK S P :=
          (pow_dvd_iff_multK_le hPm hPpr hSm.ne_zero _).mp (dvd_trans ((pow_dvd_iff_multK_le hPm hPpr hs2m.ne_zero _).mpr le_rfl) hs2S)
        have hge : multK S P ≤ multK s₂ P := by
          by_cases hPS : P ∣ S
          · have hPs2 : P ∣ s₂ := dvd_monicGcdK (Or.inl hSm.ne_zero) hPS ((dvd_iff_multK_pos hPm hPpr hv0).mpr hm_v_pos)
            have h1 : 1 ≤ multK s₂ P := (dvd_iff_multK_pos hPm hPpr hs2m.ne_zero).mp hPs2
            have := hmult_S P hPm hPpr; omega
          · have h0 : multK S P = 0 := by by_contra hne; exact hPS ((dvd_iff_multK_pos hPm hPpr hSm.ne_zero).mpr (Nat.pos_of_ne_zero hne))
            omega
        omega
      rcases hmult_even P hPm hPpr with ⟨k, hk⟩
      exact ⟨k - multK s₂ P, by omega⟩)
    exact ⟨y, by rw [hq, hy]⟩
  exact ⟨hs12_eq, hu_fac, hv_fac⟩

set_option maxHeartbeats 1600000 in
/-- **Patched Rare-Pair Degeneracy Counting Bound (Referee Patch 1)**:
for EVERY `ε > 0`, there exists `C > 0` (depending ONLY on `K` and `ε`) such that uniformly for ALL
`B ≥ 1` and ALL nonzero `H ∈ K[X]` (including arbitrary moving `N ∈ M_n` and `X * N`!), the fraction
of off-diagonal pairs `(b₁, b₂) ∈ M_B × M_B` (`b₁ ≠ b₂`) for which `b₁ * b₂ * (b₁ + b₂) * H` is a
perfect square is at most `C * q^(-(1 - ε) * B)`. -/
theorem card_rare_sq_pairs_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℕ), 1 ≤ B → ∀ (H : K[X]), H ≠ 0 →
      letI : Fintype (MonicDegK K B) := fintypeMonicDegK K B
      (((Finset.univ : Finset (MonicDegK K B × MonicDegK K B)).filter
        (fun p => p.1 ≠ p.2 ∧ ∃ U : K[X], p.1.1 * p.2.1 * (p.1.1 + p.2.1) * H = U ^ 2)).card : ℝ) /
        (qK K : ℝ) ^ (2 * B) ≤
        C * (qK K : ℝ) ^ (-(1 - ε) * (B : ℝ)) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by linarith [qK_cast_ge_two (K := K)]
  obtain ⟨Cdiv, hCdiv_pos, htau⟩ := tauK_le_const_mul_rpow (K := K) (ε := ε / 3) (by positivity)
  set C : ℝ := Cdiv ^ 2 + Cdiv
  refine ⟨C, by positivity, fun B hB1 H hH0 => ?_⟩
  let _ : Fintype (MonicDegK K B) := fintypeMonicDegK K B
  obtain ⟨SH, CH, hSHm, hSHsf, hCH0, hHfac⟩ := exists_sqfree_core_mul_sq hH0
  set BadPairs := (Finset.univ : Finset (MonicDegK K B × MonicDegK K B)).filter
    (fun p => p.1 ≠ p.2 ∧ ∃ U : K[X], p.1.1 * p.2.1 * (p.1.1 + p.2.1) * H = U ^ 2)
  set B1_sq := (Finset.univ : Finset (MonicDegK K B)).filter (fun b₁ => ∃ w : K[X], b₁.1 * SH = w ^ 2)
  set B1_nsq := (Finset.univ : Finset (MonicDegK K B)).filter (fun b₁ => ¬ ∃ w : K[X], b₁.1 * SH = w ^ 2)
  let fiber : MonicDegK K B → Finset (MonicDegK K B) := fun b₁ =>
    (Finset.univ : Finset (MonicDegK K B)).filter
      (fun b₂ => b₁ ≠ b₂ ∧ ∃ U : K[X], b₁.1 * b₂.1 * (b₁.1 + b₂.1) * H = U ^ 2)
  have hcard_split : BadPairs.card = (∑ b₁ ∈ B1_sq, (fiber b₁).card) + (∑ b₁ ∈ B1_nsq, (fiber b₁).card) := by
    have hsum_all : BadPairs.card = ∑ b₁ : MonicDegK K B, (fiber b₁).card := by
      have h1 : BadPairs = (Finset.univ : Finset (MonicDegK K B)).biUnion (fun b₁ => (fiber b₁).image (fun b₂ => (b₁, b₂))) := by
        ext ⟨b₁, b₂⟩; simp [BadPairs, fiber]
      rw [h1, Finset.card_biUnion (fun a _ b _ hab => by
        rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
        exact hab (congrArg Prod.fst h2').symm)]
      exact Finset.sum_congr rfl (fun b₁ _ => Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h))
    rw [hsum_all, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b₁ : MonicDegK K B => ∃ w : K[X], b₁.1 * SH = w ^ 2)]
  -- Helper: `SH ∣ w` whenever `b₁ * SH = w^2`
  have hSH_dvd_w : ∀ (b₁ : MonicDegK K B) (w : K[X]), b₁.1 * SH = w ^ 2 → SH ∣ w := fun b₁ w hw => by
    have hdiv : SH ∣ w ^ 2 := ⟨b₁.1, by rw [← hw, mul_comm]⟩
    have hS_prod : SH = ∏ P ∈ irredSuppK SH, P := by
      conv_lhs => rw [monic_eq_prod_irredSuppK hSHm]
      exact Finset.prod_congr rfl (fun P hP => by
        have h1 := multK_pos_of_mem_irredSuppK hP
        have hle1 : multK SH P = 1 := by
          by_contra hne
          have hP2 : P ^ 2 ∣ SH := (pow_dvd_iff_multK_le (monic_of_mem_irredSuppK hP) (prime_of_mem_irredSuppK hP) hSHm.ne_zero 2).mpr (by omega)
          rw [sq] at hP2; exact (irreducible_of_mem_irredSuppK hP).not_isUnit (hSHsf P hP2)
        rw [hle1, pow_one])
    rw [hS_prod, prod_monic_primes_dvd_iff_K (fun _ hP => monic_of_mem_irredSuppK hP)
      (fun _ hP => prime_of_mem_irredSuppK hP)]
    intro P hP
    exact (prime_of_mem_irredSuppK hP).dvd_of_dvd_pow (dvd_trans ((mem_irredSuppK_iff hSHm.ne_zero).mp hP).2.2 hdiv)
  -- Case 1: `b₁ ∈ B1_sq`
  have hB1_sq_card : (B1_sq.card : ℝ) ≤ (qK K : ℝ) ^ ((B : ℝ) / 2) := by
    let _ : Fintype (MonicDegK K ((B - SH.natDegree) / 2)) := fintypeMonicDegK K ((B - SH.natDegree) / 2)
    by_cases hdeg_ok : SH.natDegree ≤ B ∧ Even (B - SH.natDegree)
    · have hex : ∀ b₁ ∈ B1_sq, ∃ v : MonicDegK K ((B - SH.natDegree) / 2), b₁.1 = SH * v.1 ^ 2 := fun b₁ hb₁ => by
        obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hb₁).2
        obtain ⟨v0, hv0⟩ := hSH_dvd_w b₁ w hw
        have hb_eq : b₁.1 = SH * v0 ^ 2 := mul_right_cancel₀ hSHm.ne_zero (by rw [hw, hv0]; ring)
        have hv0ne : v0 ≠ 0 := fun h0 => b₁.2.1.ne_zero (by rw [hb_eq, h0, zero_pow (by decide), mul_zero])
        have hlc : v0.leadingCoeff ^ 2 = 1 := by
          have h1 := congrArg Polynomial.leadingCoeff hb_eq
          rw [b₁.2.1.leadingCoeff, Polynomial.leadingCoeff_mul, hSHm.leadingCoeff, one_mul, Polynomial.leadingCoeff_pow] at h1
          exact h1.symm
        have hv0m : v0.Monic := by
          have hsq0 : (v0.leadingCoeff + 1) ^ 2 = 0 := by rw [CharTwo.add_sq, one_pow, hlc, CharTwo.add_self_eq_zero]
          exact add_eq_zero_iff_eq_K.mp (sq_eq_zero_iff.mp hsq0)
        have hv0d : v0.natDegree = (B - SH.natDegree) / 2 := by
          have h1 := congrArg Polynomial.natDegree hb_eq
          rw [b₁.2.2, Polynomial.natDegree_mul hSHm.ne_zero (hv0m.pow 2).ne_zero, hv0m.natDegree_pow 2] at h1; omega
        exact ⟨⟨v0, hv0m, hv0d⟩, hb_eq⟩
      choose vof hvof using hex
      have hinj : B1_sq.card ≤ Fintype.card (MonicDegK K ((B - SH.natDegree) / 2)) :=
        Finset.card_le_card_of_injOn
          (fun b₁ => if hb : b₁ ∈ B1_sq then vof b₁ hb else ⟨Polynomial.X ^ ((B - SH.natDegree) / 2), Polynomial.monic_X_pow _, Polynomial.natDegree_X_pow _⟩)
          (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (fun a ha b hb heq => by
            have ha' : a ∈ B1_sq := Finset.mem_coe.mp ha; have hb' : b ∈ B1_sq := Finset.mem_coe.mp hb
            dsimp only at heq; rw [dite_eq_left ha', dite_eq_left hb'] at heq
            exact Subtype.ext (by rw [hvof a ha', hvof b hb', heq]))
      rw [card_monicDegK] at hinj
      have hleR : (B1_sq.card : ℝ) ≤ (qK K : ℝ) ^ ((B - SH.natDegree) / 2) := by exact_mod_cast hinj
      refine hleR.trans ?_; rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hqge1 ?_
      have hnat : 2 * ((B - SH.natDegree) / 2) ≤ B := by omega
      have hR : (2 : ℝ) * (((B - SH.natDegree) / 2 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnat
      linarith
    · have hemp : B1_sq = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro b₁ hb₁
        obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hb₁).2
        obtain ⟨v0, hv0⟩ := hSH_dvd_w b₁ w hw
        have hb_eq : b₁.1 = SH * v0 ^ 2 := mul_right_cancel₀ hSHm.ne_zero (by rw [hw, hv0]; ring)
        have hv0ne : v0 ≠ 0 := fun h0 => b₁.2.1.ne_zero (by rw [hb_eq, h0, zero_pow (by decide), mul_zero])
        have h1 := congrArg Polynomial.natDegree hb_eq
        rw [b₁.2.2, Polynomial.natDegree_mul hSHm.ne_zero (pow_ne_zero 2 hv0ne), Polynomial.natDegree_pow] at h1
        exact hdeg_ok ⟨by omega, ⟨v0.natDegree, by omega⟩⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  have hfiber_sq : ∀ b₁ ∈ B1_sq, ((fiber b₁).card : ℝ) ≤
      (monicDivisorsK (K := K) b₁.1).card * (qK K : ℝ) ^ ((B : ℝ) / 2) := fun b₁ hb₁ => by
    obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hb₁).2
    have hw0 : w ≠ 0 := fun h0 => mul_ne_zero b₁.2.1.ne_zero hSHm.ne_zero (by rw [hw, h0, zero_pow (by decide)])
    have hcov : fiber b₁ ⊆ (monicDivisorsK (K := K) b₁.1).biUnion (fun d =>
        (fiber b₁).filter (fun b₂ => monicGcdK b₁.1 b₂.1 = d)) := fun b₂ hb₂ => by
      have hdmem : monicGcdK b₁.1 b₂.1 ∈ monicDivisorsK (K := K) b₁.1 :=
        (mem_monicDivisorsK b₁.2.1.ne_zero).mpr ⟨monicGcdK_monic _ _, monicGcdK_dvd_left (Or.inl b₁.2.1.ne_zero)⟩
      exact Finset.mem_biUnion.mpr ⟨monicGcdK b₁.1 b₂.1, hdmem, Finset.mem_filter.mpr ⟨hb₂, rfl⟩⟩
    have hper_d : ∀ d ∈ monicDivisorsK (K := K) b₁.1,
        (((fiber b₁).filter (fun b₂ => monicGcdK b₁.1 b₂.1 = d)).card : ℝ) ≤ (qK K : ℝ) ^ ((B : ℝ) / 2) := fun d hd => by
      obtain ⟨hdm, hdb1⟩ := (mem_monicDivisorsK b₁.2.1.ne_zero).mp hd
      set Fd := (fiber b₁).filter (fun b₂ => monicGcdK b₁.1 b₂.1 = d)
      let _ : Fintype (MonicDegK K ((B - d.natDegree) / 2)) := fintypeMonicDegK K ((B - d.natDegree) / 2)
      have hex : ∀ b₂ ∈ Fd, ∃ x : MonicDegK K ((B - d.natDegree) / 2), b₂.1 = d * x.1 ^ 2 := fun b₂ hb₂ => by
        have hfb := (Finset.mem_filter.mp hb₂).1
        have hgd : monicGcdK b₁.1 b₂.1 = d := (Finset.mem_filter.mp hb₂).2
        obtain ⟨hne, U, hU⟩ := (Finset.mem_filter.mp hfb).2
        have hdb2 : d ∣ b₂.1 := hgd ▸ monicGcdK_dvd_right (Or.inl b₁.2.1.ne_zero)
        set u := b₂.1 /ₘ d; set v := (b₁.1 + b₂.1) /ₘ d
        have hdu : d * u = b₂.1 := by have h := Polynomial.modByMonic_add_div b₂.1 d; rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr hdb2, zero_add] at h
        have hdv : d * v = b₁.1 + b₂.1 := by have h := Polynomial.modByMonic_add_div (b₁.1 + b₂.1) d; rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr (dvd_add hdb1 hdb2), zero_add] at h
        have hu0 : u ≠ 0 := fun h0 => b₂.2.1.ne_zero (by rw [← hdu, h0, mul_zero])
        have hv0 : v ≠ 0 := fun h0 => hne (Subtype.ext (CharTwo.add_eq_zero.mp (by rw [← hdv, h0, mul_zero])))
        have hcop_uv : IsCoprime u v := by simpa [u, v, hgd] using isCoprime_div_gcd_add_36b b₁.2.1.ne_zero b₂.2.1.ne_zero
        have huv_sq : ∃ U' : K[X], 1 * u * v = U' ^ 2 := by
          have hmul : (w * CH * d) ^ 2 * (u * v) = U ^ 2 := by
            calc (w * CH * d) ^ 2 * (u * v) = (w ^ 2) * (CH ^ 2) * (d * u) * (d * v) := by ring
              _ = (b₁.1 * SH) * CH ^ 2 * b₂.1 * (b₁.1 + b₂.1) := by rw [← hw, hdu, hdv]
              _ = b₁.1 * b₂.1 * (b₁.1 + b₂.1) * (SH * CH ^ 2) := by ring
              _ = U ^ 2 := by rw [← hHfac, hU]
          have hwd0 : w * CH * d ≠ 0 := mul_ne_zero (mul_ne_zero hw0 hCH0) hdm.ne_zero
          obtain ⟨U', hU'⟩ := dvd_of_sq_dvd_sq_36b ⟨u * v, hmul.symm⟩
          exact ⟨U', mul_left_cancel₀ (pow_ne_zero 2 hwd0) (by rw [one_mul, hmul, hU', mul_pow])⟩
        obtain ⟨U', hU'⟩ := huv_sq
        obtain ⟨_, ⟨x0, hx0⟩, _⟩ := sqfree_coprime_sq_decomp Polynomial.monic_one squarefree_one hu0 hv0 hcop_uv hU'
        have hs1 : monicGcdK (1 : K[X]) u = 1 :=
          Polynomial.eq_of_monic_of_associated (monicGcdK_monic _ _) Polynomial.monic_one
            (associated_of_dvd_dvd (monicGcdK_dvd_left (Or.inl one_ne_zero)) (one_dvd _))
        rw [hs1, one_mul] at hx0
        have hb2_eq : b₂.1 = d * x0 ^ 2 := by rw [← hdu, hx0]
        have hx0m : x0.Monic := by
          have h1 := congrArg Polynomial.leadingCoeff hb2_eq
          rw [b₂.2.1.leadingCoeff, Polynomial.leadingCoeff_mul, hdm.leadingCoeff, one_mul, Polynomial.leadingCoeff_pow] at h1
          have hsq0 : (x0.leadingCoeff + 1) ^ 2 = 0 := by rw [CharTwo.add_sq, one_pow, ← h1, CharTwo.add_self_eq_zero]
          exact add_eq_zero_iff_eq_K.mp (sq_eq_zero_iff.mp hsq0)
        have hx0d : x0.natDegree = (B - d.natDegree) / 2 := by
          have h1 := congrArg Polynomial.natDegree hb2_eq
          rw [b₂.2.2, Polynomial.natDegree_mul hdm.ne_zero (hx0m.pow 2).ne_zero, hx0m.natDegree_pow 2] at h1; omega
        exact ⟨⟨x0, hx0m, hx0d⟩, hb2_eq⟩
      choose xof hxof using hex
      have hinj : Fd.card ≤ Fintype.card (MonicDegK K ((B - d.natDegree) / 2)) :=
        Finset.card_le_card_of_injOn
          (fun b₂ => if hb : b₂ ∈ Fd then xof b₂ hb else ⟨Polynomial.X ^ ((B - d.natDegree) / 2), Polynomial.monic_X_pow _, Polynomial.natDegree_X_pow _⟩)
          (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (fun a ha b hb heq => by
            have ha' : a ∈ Fd := Finset.mem_coe.mp ha; have hb' : b ∈ Fd := Finset.mem_coe.mp hb
            dsimp only at heq; rw [dite_eq_left ha', dite_eq_left hb'] at heq
            exact Subtype.ext (by rw [hxof a ha', hxof b hb', heq]))
      rw [card_monicDegK] at hinj
      have hleR : (Fd.card : ℝ) ≤ (qK K : ℝ) ^ ((B - d.natDegree) / 2) := by exact_mod_cast hinj
      refine hleR.trans ?_; rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hqge1 ?_
      have hnat : 2 * ((B - d.natDegree) / 2) ≤ B := by omega
      have hR : (2 : ℝ) * (((B - d.natDegree) / 2 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnat
      linarith
    calc ((fiber b₁).card : ℝ)
        ≤ ∑ d ∈ monicDivisorsK (K := K) b₁.1, (((fiber b₁).filter (fun b₂ => monicGcdK b₁.1 b₂.1 = d)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ monicDivisorsK (K := K) b₁.1, (qK K : ℝ) ^ ((B : ℝ) / 2) := Finset.sum_le_sum hper_d
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Case 2: `b₁ ∈ B1_nsq` (`S₀ ≠ 1`)
  have hfiber_nsq : ∀ b₁ ∈ B1_nsq, ((fiber b₁).card : ℝ) ≤ Cdiv ^ 2 * (qK K : ℝ) ^ (ε * (B : ℝ)) := fun b₁ hb₁ => by
    have hnsq : ¬ ∃ w : K[X], b₁.1 * SH = w ^ 2 := (Finset.mem_filter.mp hb₁).2
    obtain ⟨S₀, C₀, hS0m, hS0sf, hC0ne, hS0fac⟩ := exists_sqfree_core_mul_sq (mul_ne_zero b₁.2.1.ne_zero hSHm.ne_zero)
    have hS0ne1 : S₀ ≠ 1 := fun h1 => hnsq ⟨C₀, by rw [hS0fac, h1, one_mul]⟩
    have hS0_sp1 : split1K S₀ ≠ 0 := fun h0 => by
      have hsp := frobenius_split_exists_K S₀
      rw [h0, zero_pow (by decide), mul_zero, add_zero] at hsp
      have hdeg_pos : 0 < S₀.natDegree := by
        by_contra hd0; have hd := Nat.eq_zero_of_le_zero (not_lt.mp hd0)
        exact hS0ne1 (Polynomial.eq_one_of_monic_natDegree_zero hS0m hd)
      have hnu : ¬ IsUnit (split0K S₀) := fun hu => by
        have hd0 : (split0K S₀).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have h1 := congrArg Polynomial.natDegree hsp
        rw [Polynomial.natDegree_pow, hd0, mul_zero] at h1; omega
      exact hnu (hS0sf (split0K S₀) (by rw [← sq, ← hsp]))
    -- Shared helper for any `b₂ ∈ fiber b₁`: yields `s₁ * s₂ = S₀`, `u = s₁ * x^2`, `v = s₂ * y^2`
    have hdecomp_b2 : ∀ b₂ ∈ fiber b₁,
        let d := monicGcdK b₁.1 b₂.1
        let u := b₂.1 /ₘ d
        let v := (b₁.1 + b₂.1) /ₘ d
        monicGcdK S₀ u * monicGcdK S₀ v = S₀ ∧
        (∃ x : K[X], u = monicGcdK S₀ u * x ^ 2) ∧ (∃ y : K[X], v = monicGcdK S₀ v * y ^ 2) := fun b₂ hb₂ => by
      obtain ⟨hne, U, hU⟩ := (Finset.mem_filter.mp hb₂).2
      set d := monicGcdK b₁.1 b₂.1; have hdm : d.Monic := monicGcdK_monic _ _
      have hdb1 : d ∣ b₁.1 := monicGcdK_dvd_left (Or.inl b₁.2.1.ne_zero)
      have hdb2 : d ∣ b₂.1 := monicGcdK_dvd_right (Or.inl b₁.2.1.ne_zero)
      set u := b₂.1 /ₘ d; set v := (b₁.1 + b₂.1) /ₘ d
      have hdu : d * u = b₂.1 := by have h := Polynomial.modByMonic_add_div b₂.1 d; rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr hdb2, zero_add] at h
      have hdv : d * v = b₁.1 + b₂.1 := by have h := Polynomial.modByMonic_add_div (b₁.1 + b₂.1) d; rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr (dvd_add hdb1 hdb2), zero_add] at h
      have hu0 : u ≠ 0 := fun h0 => b₂.2.1.ne_zero (by rw [← hdu, h0, mul_zero])
      have hv0 : v ≠ 0 := fun h0 => hne (Subtype.ext (CharTwo.add_eq_zero.mp (by rw [← hdv, h0, mul_zero])))
      have hcop_uv : IsCoprime u v := isCoprime_div_gcd_add_36b b₁.2.1.ne_zero b₂.2.1.ne_zero
      have hmul : (C₀ * CH * d) ^ 2 * (S₀ * u * v) = U ^ 2 := by
        calc (C₀ * CH * d) ^ 2 * (S₀ * u * v) = (S₀ * C₀ ^ 2) * CH ^ 2 * (d * u) * (d * v) := by ring
          _ = (b₁.1 * SH) * CH ^ 2 * b₂.1 * (b₁.1 + b₂.1) := by rw [← hS0fac, hdu, hdv]
          _ = b₁.1 * b₂.1 * (b₁.1 + b₂.1) * (SH * CH ^ 2) := by ring
          _ = U ^ 2 := by rw [← hHfac, hU]
      have hcd0 : C₀ * CH * d ≠ 0 := mul_ne_zero (mul_ne_zero hC0ne hCH0) hdm.ne_zero
      obtain ⟨U', hU'⟩ := dvd_of_sq_dvd_sq_36b ⟨S₀ * u * v, hmul.symm⟩
      have hsq' : S₀ * u * v = U' ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hcd0) (by rw [hmul, hU', mul_pow])
      exact sqfree_coprime_sq_decomp hS0m hS0sf hu0 hv0 hcop_uv hsq'
    by_cases hS0_deg : S₀.natDegree < 2 * B
    · have hmaps : ∀ b₂ ∈ fiber b₁,
          (monicGcdK b₁.1 b₂.1, monicGcdK S₀ (b₂.1 /ₘ monicGcdK b₁.1 b₂.1)) ∈
            monicDivisorsK (K := K) b₁.1 ×ˢ monicDivisorsK (K := K) S₀ := fun b₂ _ =>
        Finset.mem_product.mpr
          ⟨(mem_monicDivisorsK b₁.2.1.ne_zero).mpr ⟨monicGcdK_monic _ _, monicGcdK_dvd_left (Or.inl b₁.2.1.ne_zero)⟩,
           (mem_monicDivisorsK hS0m.ne_zero).mpr ⟨monicGcdK_monic _ _, monicGcdK_dvd_left (Or.inl hS0m.ne_zero)⟩⟩
      have hcramer : ∀ b₂ ∈ fiber b₁,
          let d := monicGcdK b₁.1 b₂.1
          let s₁ := monicGcdK S₀ (b₂.1 /ₘ d)
          let s₂ := S₀ /ₘ s₁
          ∃ x : K[X], b₂.1 = d * s₁ * x ^ 2 ∧
            split1K S₀ * x = split1K s₂ * split0K (b₁.1 /ₘ d) + split0K s₂ * split1K (b₁.1 /ₘ d) := fun b₂ hb₂ => by
        obtain ⟨hs12, ⟨x, hx⟩, ⟨y, hy⟩⟩ := hdecomp_b2 b₂ hb₂
        set d := monicGcdK b₁.1 b₂.1; have hdm : d.Monic := monicGcdK_monic _ _
        have hdb1 : d ∣ b₁.1 := monicGcdK_dvd_left (Or.inl b₁.2.1.ne_zero)
        have hdb2 : d ∣ b₂.1 := monicGcdK_dvd_right (Or.inl b₁.2.1.ne_zero)
        set u := b₂.1 /ₘ d; set v := (b₁.1 + b₂.1) /ₘ d; set w1 := b₁.1 /ₘ d
        have hdu : d * u = b₂.1 := by have h := Polynomial.modByMonic_add_div b₂.1 d; rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr hdb2, zero_add] at h
        have hdv : d * v = b₁.1 + b₂.1 := by have h := Polynomial.modByMonic_add_div (b₁.1 + b₂.1) d; rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr (dvd_add hdb1 hdb2), zero_add] at h
        have hdw1 : d * w1 = b₁.1 := by have h := Polynomial.modByMonic_add_div b₁.1 d; rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr hdb1, zero_add] at h
        have huv_w1 : u + v = w1 := mul_left_cancel₀ hdm.ne_zero (by
          rw [mul_add, hdu, hdv, hdw1]
          calc b₂.1 + (b₁.1 + b₂.1) = b₁.1 + (b₂.1 + b₂.1) := by ring
            _ = b₁.1 := by rw [CharTwo.add_self_eq_zero, add_zero])
        set s₁ := monicGcdK S₀ u; set s₂ := monicGcdK S₀ v
        have hs2_eq : S₀ /ₘ s₁ = s₂ := by rw [← hs12, Polynomial.mul_divByMonic_cancel_left s₂ (monicGcdK_monic _ _)]
        dsimp only; rw [hs2_eq]
        refine ⟨x, by calc b₂.1 = d * u := hdu.symm
              _ = d * (s₁ * x ^ 2) := by rw [hx]
              _ = d * s₁ * x ^ 2 := by ring, ?_⟩
        have hlin : s₁ * x ^ 2 + s₂ * y ^ 2 = w1 := by rw [← hx, ← hy, huv_w1]
        have hsp_w1 : (split0K s₁ * x + split0K s₂ * y, split1K s₁ * x + split1K s₂ * y) = (split0K w1, split1K w1) := by
          apply frobNormMapK_injective; unfold frobNormMapK; dsimp only
          rw [← frobenius_split_exists_K w1, ← hlin, CharTwo.add_sq, CharTwo.add_sq]
          conv_rhs => rw [frobenius_split_exists_K s₁, frobenius_split_exists_K s₂]
          ring
        have h0_eq : split0K s₁ * x + split0K s₂ * y = split0K w1 := congrArg Prod.fst hsp_w1
        have h1_eq : split1K s₁ * x + split1K s₂ * y = split1K w1 := congrArg Prod.snd hsp_w1
        have hsp_S0 : split1K S₀ = split0K s₁ * split1K s₂ + split1K s₁ * split0K s₂ := by
          have hpair : (split0K s₁ * split0K s₂ + Polynomial.X * split1K s₁ * split1K s₂,
              split0K s₁ * split1K s₂ + split1K s₁ * split0K s₂) = (split0K S₀, split1K S₀) := by
            apply frobNormMapK_injective; unfold frobNormMapK; dsimp only
            rw [← frobenius_split_exists_K S₀, ← hs12, CharTwo.add_sq, CharTwo.add_sq]
            conv_rhs => rw [frobenius_split_exists_K s₁, frobenius_split_exists_K s₂]
            ring
          exact (congrArg Prod.snd hpair).symm
        rw [hsp_S0, ← h0_eq, ← h1_eq]
        have h2 : ∀ z : K[X], z + z = 0 := CharTwo.add_self_eq_zero
        calc (split0K s₁ * split1K s₂ + split1K s₁ * split0K s₂) * x
            = (split0K s₁ * split1K s₂ + split1K s₁ * split0K s₂) * x + (split1K s₂ * split0K s₂ * y + split1K s₂ * split0K s₂ * y) := by
              rw [h2, add_zero]
          _ = split1K s₂ * (split0K s₁ * x + split0K s₂ * y) + split0K s₂ * (split1K s₁ * x + split1K s₂ * y) := by ring
      have hinj : (fiber b₁).card ≤ (monicDivisorsK (K := K) b₁.1 ×ˢ monicDivisorsK (K := K) S₀).card := by
        refine Finset.card_le_card_of_injOn (fun b₂ => (monicGcdK b₁.1 b₂.1, monicGcdK S₀ (b₂.1 /ₘ monicGcdK b₁.1 b₂.1)))
          (fun b₂ hb₂ => Finset.mem_coe.mpr (hmaps b₂ (Finset.mem_coe.mp hb₂))) (fun a ha b hb heq => ?_)
        have ha' : a ∈ fiber b₁ := Finset.mem_coe.mp ha; have hb' : b ∈ fiber b₁ := Finset.mem_coe.mp hb
        have hd_eq : monicGcdK b₁.1 a.1 = monicGcdK b₁.1 b.1 := congrArg Prod.fst heq
        have hs1_eq : monicGcdK S₀ (a.1 /ₘ monicGcdK b₁.1 a.1) = monicGcdK S₀ (b.1 /ₘ monicGcdK b₁.1 b.1) := congrArg Prod.snd heq
        obtain ⟨xa, hxa_eq, hxa_cr⟩ := hcramer a ha'
        obtain ⟨xb, hxb_eq, hxb_cr⟩ := hcramer b hb'
        have hx_eq : xa = xb := mul_left_cancel₀ hS0_sp1 (by rw [hxa_cr, hxb_cr, hs1_eq, hd_eq])
        exact Subtype.ext (by rw [hxa_eq, hxb_eq, hs1_eq, hd_eq, hx_eq])
      rw [Finset.card_product] at hinj
      have hR : ((fiber b₁).card : ℝ) ≤ (monicDivisorsK (K := K) b₁.1).card * (monicDivisorsK (K := K) S₀).card := by exact_mod_cast hinj
      refine hR.trans ?_
      have ht1 := htau b₁.1 b₁.2.1; rw [b₁.2.2] at ht1
      have ht2 := htau S₀ hS0m
      have hS0_rpow : (qK K : ℝ) ^ ((ε / 3) * (S₀.natDegree : ℝ)) ≤ (qK K : ℝ) ^ ((ε / 3) * (2 * (B : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le hqge1 (by
          have hS0R : (S₀.natDegree : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast le_of_lt hS0_deg
          nlinarith)
      calc _ ≤ (Cdiv * (qK K : ℝ) ^ ((ε / 3) * (B : ℝ))) * (Cdiv * (qK K : ℝ) ^ ((ε / 3) * (2 * (B : ℝ)))) :=
            mul_le_mul ht1 (ht2.trans (mul_le_mul_of_nonneg_left hS0_rpow hCdiv_pos.le)) (by positivity) (by positivity)
        _ = Cdiv ^ 2 * ((qK K : ℝ) ^ ((ε / 3) * (B : ℝ)) * (qK K : ℝ) ^ ((ε / 3) * (2 * (B : ℝ)))) := by ring
        _ = Cdiv ^ 2 * (qK K : ℝ) ^ (ε * (B : ℝ)) := by rw [← Real.rpow_add hqpos]; congr 2; ring
    · have hemp : fiber b₁ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro b₂ hb₂
        obtain ⟨hne, _, _⟩ := (Finset.mem_filter.mp hb₂).2
        obtain ⟨hs12, _, _⟩ := hdecomp_b2 b₂ hb₂
        set d := monicGcdK b₁.1 b₂.1; have hdm : d.Monic := monicGcdK_monic _ _
        have hdb1 : d ∣ b₁.1 := monicGcdK_dvd_left (Or.inl b₁.2.1.ne_zero)
        have hdb2 : d ∣ b₂.1 := monicGcdK_dvd_right (Or.inl b₁.2.1.ne_zero)
        set u := b₂.1 /ₘ d; set v := (b₁.1 + b₂.1) /ₘ d
        have hdu : d * u = b₂.1 := by have h := Polynomial.modByMonic_add_div b₂.1 d; rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr hdb2, zero_add] at h
        have hdv : d * v = b₁.1 + b₂.1 := by have h := Polynomial.modByMonic_add_div (b₁.1 + b₂.1) d; rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr (dvd_add hdb1 hdb2), zero_add] at h
        have hu0 : u ≠ 0 := fun h0 => b₂.2.1.ne_zero (by rw [← hdu, h0, mul_zero])
        have hv0 : v ≠ 0 := fun h0 => hne (Subtype.ext (CharTwo.add_eq_zero.mp (by rw [← hdv, h0, mul_zero])))
        have hdu_deg : u.natDegree ≤ B := by
          have := congrArg Polynomial.natDegree hdu
          rw [b₂.2.2, Polynomial.natDegree_mul hdm.ne_zero hu0] at this; omega
        have hdv_deg : v.natDegree < B := by
          have hsum_lt : (b₁.1 + b₂.1).natDegree < B := by
            have h1c : b₁.1.coeff B = 1 := by have h := b₁.2.1.coeff_natDegree; rwa [b₁.2.2] at h
            have h2c : b₂.1.coeff B = 1 := by have h := b₂.2.1.coeff_natDegree; rwa [b₂.2.2] at h
            have hlt : (b₁.1 + b₂.1).coeff B = 0 := by rw [Polynomial.coeff_add, h1c, h2c, CharTwo.add_self_eq_zero]
            have hle : (b₁.1 + b₂.1).natDegree ≤ B :=
              (Polynomial.natDegree_add_le _ _).trans (max_le b₁.2.2.le b₂.2.2.le)
            have hne_deg : (b₁.1 + b₂.1).natDegree ≠ B := fun heq => by
              have hne0 : b₁.1 + b₂.1 ≠ 0 := fun h0 => hne (Subtype.ext (CharTwo.add_eq_zero.mp h0))
              exact Polynomial.leadingCoeff_ne_zero.mpr hne0 (by rw [Polynomial.leadingCoeff, heq, hlt])
            omega
          have := congrArg Polynomial.natDegree hdv
          rw [Polynomial.natDegree_mul hdm.ne_zero hv0] at this; omega
        have hS0_le : S₀.natDegree ≤ u.natDegree + v.natDegree := by
          have hd1 := Polynomial.natDegree_le_of_dvd (monicGcdK_dvd_right (Or.inl hS0m.ne_zero)) hu0
          have hd2 := Polynomial.natDegree_le_of_dvd (monicGcdK_dvd_right (Or.inl hS0m.ne_zero)) hv0
          have hsum := congrArg Polynomial.natDegree hs12
          rw [Polynomial.natDegree_mul (monicGcdK_monic _ _).ne_zero (monicGcdK_monic _ _).ne_zero] at hsum
          omega
        exact hS0_deg (by omega)
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  -- Assemble Case 1 + Case 2!
  have hsum_sq : (∑ b₁ ∈ B1_sq, ((fiber b₁).card : ℝ)) ≤ Cdiv * (qK K : ℝ) ^ ((1 + ε) * (B : ℝ)) := by
    have hpt : ∀ b₁ ∈ B1_sq, ((fiber b₁).card : ℝ) ≤ Cdiv * (qK K : ℝ) ^ ((ε / 3) * (B : ℝ)) * (qK K : ℝ) ^ ((B : ℝ) / 2) := fun b₁ hb₁ => by
      have h1 := hfiber_sq b₁ hb₁
      have h2 := htau b₁.1 b₁.2.1; rw [b₁.2.2] at h2
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    calc _ ≤ ∑ _b₁ ∈ B1_sq, (Cdiv * (qK K : ℝ) ^ ((ε / 3) * (B : ℝ)) * (qK K : ℝ) ^ ((B : ℝ) / 2)) := Finset.sum_le_sum hpt
      _ = (B1_sq.card : ℝ) * (Cdiv * (qK K : ℝ) ^ ((ε / 3) * (B : ℝ)) * (qK K : ℝ) ^ ((B : ℝ) / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (qK K : ℝ) ^ ((B : ℝ) / 2) * (Cdiv * (qK K : ℝ) ^ ((ε / 3) * (B : ℝ)) * (qK K : ℝ) ^ ((B : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hB1_sq_card (by positivity)
      _ = Cdiv * ((qK K : ℝ) ^ ((B : ℝ) / 2) * (qK K : ℝ) ^ ((B : ℝ) / 2) * (qK K : ℝ) ^ ((ε / 3) * (B : ℝ))) := by ring
      _ = Cdiv * (qK K : ℝ) ^ ((1 + ε / 3) * (B : ℝ)) := by
          rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos]; congr 2; ring
      _ ≤ Cdiv * (qK K : ℝ) ^ ((1 + ε) * (B : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hqge1 (by nlinarith [show (0 : ℝ) ≤ (B : ℝ) by positivity])) hCdiv_pos.le
  have hsum_nsq : (∑ b₁ ∈ B1_nsq, ((fiber b₁).card : ℝ)) ≤ Cdiv ^ 2 * (qK K : ℝ) ^ ((1 + ε) * (B : ℝ)) := by
    have hcard_le : (B1_nsq.card : ℝ) ≤ (qK K : ℝ) ^ B := by
      have h1 : B1_nsq.card ≤ Fintype.card (MonicDegK K B) := Finset.card_le_card (Finset.filter_subset _ _)
      rw [card_monicDegK] at h1; exact_mod_cast h1
    calc _ ≤ ∑ _b₁ ∈ B1_nsq, (Cdiv ^ 2 * (qK K : ℝ) ^ (ε * (B : ℝ))) := Finset.sum_le_sum hfiber_nsq
      _ = (B1_nsq.card : ℝ) * (Cdiv ^ 2 * (qK K : ℝ) ^ (ε * (B : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (qK K : ℝ) ^ B * (Cdiv ^ 2 * (qK K : ℝ) ^ (ε * (B : ℝ))) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = Cdiv ^ 2 * ((qK K : ℝ) ^ (B : ℝ) * (qK K : ℝ) ^ (ε * (B : ℝ))) := by rw [Real.rpow_natCast]; ring
      _ = Cdiv ^ 2 * (qK K : ℝ) ^ ((1 + ε) * (B : ℝ)) := by rw [← Real.rpow_add hqpos]; congr 2; ring
  have htot : (BadPairs.card : ℝ) ≤ C * (qK K : ℝ) ^ ((1 + ε) * (B : ℝ)) := by
    have hcast : (BadPairs.card : ℝ) = (∑ b₁ ∈ B1_sq, ((fiber b₁).card : ℝ)) + (∑ b₁ ∈ B1_nsq, ((fiber b₁).card : ℝ)) := by
      exact_mod_cast hcard_split
    rw [hcast]; dsimp only [C]; linarith
  calc (BadPairs.card : ℝ) / (qK K : ℝ) ^ (2 * B)
      ≤ C * (qK K : ℝ) ^ ((1 + ε) * (B : ℝ)) / (qK K : ℝ) ^ (2 * B) := div_le_div_of_nonneg_right htot (by positivity)
    _ = C * ((qK K : ℝ) ^ ((1 + ε) * (B : ℝ)) / (qK K : ℝ) ^ ((2 * B : ℕ) : ℝ)) := by rw [Real.rpow_natCast]; ring
    _ = C * (qK K : ℝ) ^ (-(1 - ε) * (B : ℝ)) := by
        rw [← Real.rpow_sub hqpos]; congr 2; push_cast; ring

end GeneralChar2Field

end SuperPolyChar2.Part36b1b
