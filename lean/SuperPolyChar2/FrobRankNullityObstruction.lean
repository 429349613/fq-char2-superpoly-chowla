import Char2Chowla.Part27a1FrobSplitAndMobiusFq
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Frontier 4B — Patched Theorem 1: Frobenius Rank–Nullity Degree-Gap Obstruction & Chen–Möbius Identity

Standalone characteristic-2 polynomial algebra establishing:
1. **Squarefree-Core Factorization** (`exists_sqfree_core_mul_sq`): every nonzero `f : K[X]` over a
   characteristic-2 finite field `K` factors as `f = S * C ^ 2` with `S` monic squarefree and `C ≠ 0`.
2. **Exact Kernel Dimension** (`finrank_ker_frobDerivLinearMap`): for `W := ker (u ↦ (Λ * b * u)')`
   inside `Polynomial.degreeLT K A`, `Module.finrank K W = if A ≤ S.natDegree then 0 else (A - S.natDegree + 1) / 2`.
3. **Maximal Conductor Degree** (`exists_monicDeg_split1_natDegree_eq`): for `A ≥ 1`, `Λ * b ≠ 0`,
   and `h = 0 ∨ h.natDegree < A + b.natDegree`, there exists `a : MonicDegK K A` realizing
   `(split1K (Λ * (a.1 * b + h))).natDegree + 1 = (A + S.natDegree + 1) / 2 + C.natDegree`.
4. **Patched Theorem 1** (`thm_frob_rank_nullity_obstruction_Fq` & `thm_frob_rank_nullity_obstruction_F2`):
   either `Module.finrank K W = 0`, or there exists `a : MonicDegK K A` with
   `(split1K (Λ * (a.1 * b + h))).natDegree + 1 ≥ Module.finrank K W + (b.natDegree - R_b.natDegree)`,
   with exact equality attained at `Λ = S_b` (`thm_frob_rank_nullity_eq_at_core`) and identical
   even-part freezing symmetry via `split0K F = split1K (X * F)` (`thm_frob_rank_nullity_even_freeze`).
5. **Exact Pointwise Chen + Möbius Identity** (`chen_mobius_identity_Fq` & `chen_mobius_identity_F2`):
   for `n ≥ 1`, `z = n / 3`, and `h` of degree `< n`,
   `2 * Twin(n, h) = Chen_P2(n, h, z) - Sq(n, h, z) - S_μ(n, h, z)`.
-/

namespace SuperPolyChar2.FrobObstruction

open Polynomial Finset
open Char2Chowla.Part27a1
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## Section 1: Squarefree-Core Factorization & Divisibility Helpers -/

omit [Fintype K] [CharP K 2] in
private theorem monic_dvd_of_multK_le {A B : K[X]} (hAm : A.Monic) (hBm : B.Monic)
    (hle : ∀ P ∈ irredSuppK A, multK A P ≤ multK B P) : A ∣ B := by
  rw [monic_eq_prod_irredSuppK hAm, monic_eq_prod_irredSuppK hBm]
  have hsub : irredSuppK A ⊆ irredSuppK B := by
    intro P hP
    have hpos := multK_pos_of_mem_irredSuppK hP
    have hleP := hle P hP
    have hPm := monic_of_mem_irredSuppK hP
    have hPpr := prime_of_mem_irredSuppK hP
    exact (mem_irredSuppK_iff hBm.ne_zero).mpr
      ⟨hPm, hPpr.irreducible, (dvd_iff_multK_pos hPm hPpr hBm.ne_zero).mpr (by omega)⟩
  calc ∏ P ∈ irredSuppK A, P ^ multK A P
      ∣ ∏ P ∈ irredSuppK A, P ^ multK B P :=
        Finset.prod_dvd_prod_of_dvd _ _ (fun P hP => pow_dvd_pow P (hle P hP))
    _ ∣ ∏ P ∈ irredSuppK B, P ^ multK B P :=
        Finset.prod_dvd_prod_of_subset _ _ _ hsub

omit [Fintype K] [CharP K 2] in
private theorem dvd_of_sq_dvd_sq {A B : K[X]} (h : A ^ 2 ∣ B ^ 2) : A ∣ B := by
  by_cases hB0 : B = 0
  · rw [hB0]; exact dvd_zero A
  by_cases hA0 : A = 0
  · rw [hA0, zero_pow (by decide)] at h
    exact absurd (zero_dvd_iff.mp h) (pow_ne_zero 2 hB0)
  set cA := A.leadingCoeff
  set cB := B.leadingCoeff
  have hcA : cA ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA0
  have hcB : cB ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB0
  set Am := Polynomial.C cA⁻¹ * A
  set Bm := Polynomial.C cB⁻¹ * B
  have hAm : Am.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hcA]
  have hBm : Bm.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hcB]
  have hsq_m : Am ^ 2 ∣ Bm ^ 2 := by
    obtain ⟨q, hq⟩ := h
    refine ⟨Polynomial.C (cB⁻¹ ^ 2 * cA ^ 2) * q, ?_⟩
    dsimp only [Am, Bm]
    rw [mul_pow, mul_pow, hq]
    have hmul : Polynomial.C (cA⁻¹) ^ 2 * Polynomial.C (cB⁻¹ ^ 2 * cA ^ 2) = Polynomial.C cB⁻¹ ^ 2 := by
      rw [← map_pow, ← map_pow, ← map_mul]
      congr 1; field_simp [hcA, hcB]
    calc Polynomial.C cB⁻¹ ^ 2 * (A ^ 2 * q)
        = (Polynomial.C cA⁻¹ ^ 2 * Polynomial.C (cB⁻¹ ^ 2 * cA ^ 2)) * (A ^ 2 * q) := by rw [hmul]
      _ = Polynomial.C cA⁻¹ ^ 2 * A ^ 2 * (Polynomial.C (cB⁻¹ ^ 2 * cA ^ 2) * q) := by ring
  have hdiv_m : Am ∣ Bm := by
    refine monic_dvd_of_multK_le hAm hBm (fun P hP => ?_)
    have hPm := monic_of_mem_irredSuppK hP
    have hPpr := prime_of_mem_irredSuppK hP
    have h1 : P ^ (2 * multK Am P) ∣ Am ^ 2 := by
      rw [mul_comm, pow_mul]
      exact pow_dvd_pow_of_dvd ((pow_dvd_iff_multK_le hPm hPpr hAm.ne_zero _).mpr le_rfl) 2
    have h2 : P ^ (2 * multK Am P) ∣ Bm ^ 2 := dvd_trans h1 hsq_m
    have h3 : 2 * multK Am P ≤ multK (Bm ^ 2) P :=
      (pow_dvd_iff_multK_le hPm hPpr (hBm.pow 2).ne_zero _).mp h2
    have hmult_sq : multK (Bm ^ 2) P = 2 * multK Bm P := by
      unfold multK
      rw [sq, UniqueFactorizationMonoid.normalizedFactors_mul hBm.ne_zero hBm.ne_zero,
        Multiset.count_add]; ring
    omega
  obtain ⟨t, ht⟩ := hdiv_m
  refine ⟨Polynomial.C (cB * cA⁻¹) * t, ?_⟩
  have hB_eq : B = Polynomial.C cB * Bm := by
    dsimp only [Bm]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hcB, map_one, one_mul]
  rw [hB_eq, ht]
  dsimp only [Am]
  rw [map_mul]
  ring

omit [Fintype K] [CharP K 2] in
private theorem sqfree_dvd_of_dvd_sq {S V : K[X]} (hS : Squarefree S) (h : S ∣ V ^ 2) : S ∣ V := by
  by_cases hV0 : V = 0
  · rw [hV0]; exact dvd_zero S
  have hS0 : S ≠ 0 := hS.ne_zero
  set cS := S.leadingCoeff
  have hcS : cS ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hS0
  set Sm := Polynomial.C cS⁻¹ * S
  have hSm : Sm.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hcS]
  have hSsf : Squarefree Sm := by
    have hu : IsUnit (Polynomial.C cS⁻¹) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hcS))
    exact (Associated.squarefree_iff (⟨hu.unit, by dsimp only [Sm]; rw [IsUnit.unit_spec, mul_comm]⟩ : Associated S Sm)).mp hS
  have hSm_eq : Sm = ∏ P ∈ irredSuppK Sm, P := by
    conv_lhs => rw [monic_eq_prod_irredSuppK hSm]
    refine Finset.prod_congr rfl (fun P hP => ?_)
    have hpos := multK_pos_of_mem_irredSuppK hP
    have hle1 : multK Sm P = 1 := by
      by_contra hne
      have hP2 : P ^ 2 ∣ Sm :=
        (pow_dvd_iff_multK_le (monic_of_mem_irredSuppK hP) (prime_of_mem_irredSuppK hP) hSm.ne_zero 2).mpr
          (by omega)
      rw [sq] at hP2
      exact (irreducible_of_mem_irredSuppK hP).not_isUnit (hSsf P hP2)
    rw [hle1, pow_one]
  have hSm_dvd_V : Sm ∣ V := by
    rw [hSm_eq]
    have hprod_dvd : ∀ T : Finset K[X], (∀ P ∈ T, P.Monic ∧ Prime P) →
        (∀ P ∈ T, P ∣ V) → (∏ P ∈ T, P) ∣ V := by
      intro T; induction T using Finset.induction_on with
      | empty => intro _ _; simp
      | insert a s ha ih =>
        intro hT hV
        rw [Finset.prod_insert ha]
        have haP := hT a (Finset.mem_insert_self a s)
        have hsP : ∀ P ∈ s, P.Monic ∧ Prime P := fun P hP => hT P (Finset.mem_insert_of_mem hP)
        have hcop : IsCoprime a (∏ P ∈ s, P) := IsCoprime.prod_right (fun P hP =>
          haP.2.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
            ha ((monic_prime_dvd_prime_eq haP.1 (hsP P hP).1 haP.2 (hsP P hP).2 hd) ▸ hP)))
        exact hcop.mul_dvd (hV a (Finset.mem_insert_self a s))
          (ih hsP (fun P hP => hV P (Finset.mem_insert_of_mem hP)))
    refine hprod_dvd (irredSuppK Sm) (fun P hP => ⟨monic_of_mem_irredSuppK hP, prime_of_mem_irredSuppK hP⟩)
      (fun P hP => ?_)
    have hPpr := prime_of_mem_irredSuppK hP
    have hPSm : P ∣ Sm := by rw [hSm_eq]; exact Finset.dvd_prod_of_mem id hP
    have hPS : P ∣ S := by
      have h1 : S = Polynomial.C cS * Sm := by
        dsimp only [Sm]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hcS, map_one, one_mul]
      rw [h1]; exact dvd_mul_of_dvd_right hPSm _
    exact hPpr.dvd_of_dvd_pow (dvd_trans hPS h)
  obtain ⟨t, ht⟩ := hSm_dvd_V
  refine ⟨Polynomial.C cS⁻¹ * t, ?_⟩
  rw [ht]; dsimp only [Sm]; ring

/-- Every nonzero polynomial `f : K[X]` over a characteristic-2 finite field `K` admits a
squarefree-core factorization `f = S * C ^ 2` with `S` monic squarefree and `C ≠ 0`. -/
theorem exists_sqfree_core_mul_sq {f : K[X]} (hf : f ≠ 0) :
    ∃ S C : K[X], S.Monic ∧ Squarefree S ∧ C ≠ 0 ∧ f = S * C ^ 2 := by
  set c := f.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  set fm := Polynomial.C c⁻¹ * f
  have hfm : fm.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hc]
  set S := ∏ P ∈ (irredSuppK fm).filter (fun P => Odd (multK fm P)), P
  set C₀ := ∏ P ∈ irredSuppK fm, P ^ (multK fm P / 2)
  have hSm : S.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
  have hC0m : C₀.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun _ hP => (monic_of_mem_irredSuppK hP).pow _)
  have hSsf : Squarefree S := by
    have hgen : ∀ T : Finset K[X], (∀ P ∈ T, P.Monic ∧ Prime P) → Squarefree (∏ P ∈ T, P) := by
      intro T; induction T using Finset.induction_on with
      | empty => intro _; rw [Finset.prod_empty]; exact squarefree_one
      | insert a s ha ih =>
        intro hT; rw [Finset.prod_insert ha]
        have haP := hT a (Finset.mem_insert_self a s)
        have hsP : ∀ P ∈ s, P.Monic ∧ Prime P := fun P hP => hT P (Finset.mem_insert_of_mem hP)
        have hcop : IsCoprime a (∏ P ∈ s, P) := IsCoprime.prod_right (fun P hP =>
          haP.2.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
            ha ((monic_prime_dvd_prime_eq haP.1 (hsP P hP).1 haP.2 (hsP P hP).2 hd) ▸ hP)))
        exact squarefree_mul_of_isCoprime hcop haP.2.irreducible.squarefree (ih hsP)
    exact hgen _ (fun P hP =>
      ⟨monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1,
       prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1⟩)
  have hfm_fac : fm = S * C₀ ^ 2 := by
    conv_lhs => rw [monic_eq_prod_irredSuppK hfm]
    rw [← Finset.prod_filter_mul_prod_filter_not (irredSuppK fm) (fun P => Odd (multK fm P))]
    have hC2 : C₀ ^ 2 =
        (∏ P ∈ (irredSuppK fm).filter (fun P => Odd (multK fm P)), P ^ (2 * (multK fm P / 2))) *
        (∏ P ∈ (irredSuppK fm).filter (fun P => ¬ Odd (multK fm P)), P ^ (2 * (multK fm P / 2))) := by
      dsimp only [C₀]
      rw [← Finset.prod_pow, ← Finset.prod_filter_mul_prod_filter_not (irredSuppK fm) (fun P => Odd (multK fm P))]
      congr 1 <;> exact Finset.prod_congr rfl (fun _ _ => by rw [← pow_mul, mul_comm])
    rw [hC2, ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    · exact Finset.prod_congr rfl (fun P hP => by
        rw [← pow_succ']; congr 1; rcases (Finset.mem_filter.mp hP).2 with ⟨k, hk⟩; omega)
    · exact Finset.prod_congr rfl (fun P hP => by
        congr 1; rcases Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hP).2 with ⟨k, hk⟩; omega)
  set C := Polynomial.C (sqrtK c) * C₀
  have hC0 : C ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr (fun h0 => hc ((sqrtK_eq_zero_iff c).mp h0))) hC0m.ne_zero
  refine ⟨S, C, hSm, hSsf, hC0, ?_⟩
  have hf_eq : f = Polynomial.C c * fm := by
    dsimp only [fm]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  rw [hf_eq, hfm_fac]
  dsimp only [C]
  rw [mul_pow, ← Polynomial.C_pow, sq_sqrtK]
  ring

omit [Fintype K] [CharP K 2] in
private theorem natDegree_sqfree_core_unique {S₁ C₁ S₂ C₂ : K[X]}
    (hS1 : Squarefree S₁) (hC1 : C₁ ≠ 0) (hS2 : Squarefree S₂) (hC2 : C₂ ≠ 0)
    (heq : S₁ * C₁ ^ 2 = S₂ * C₂ ^ 2) :
    S₁.natDegree = S₂.natDegree ∧ C₁.natDegree = C₂.natDegree := by
  have h12 : S₁ ∣ S₂ := by
    have hS10 : S₁ ≠ 0 := hS1.ne_zero
    have hS20 : S₂ ≠ 0 := hS2.ne_zero
    set c1 := S₁.leadingCoeff; set c2 := S₂.leadingCoeff
    have hc1 : c1 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hS10
    have hc2 : c2 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hS20
    set Sm1 := Polynomial.C c1⁻¹ * S₁; set Sm2 := Polynomial.C c2⁻¹ * S₂
    have hSm1 : Sm1.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hc1]
    have hSm2 : Sm2.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hc2]
    have hdiv : Sm1 ∣ Sm2 := by
      refine monic_dvd_of_multK_le hSm1 hSm2 (fun P hP => ?_)
      have hPm := monic_of_mem_irredSuppK hP
      have hPpr := prime_of_mem_irredSuppK hP
      have hSm1_sf : Squarefree Sm1 := by
        have hu1 : IsUnit (Polynomial.C c1⁻¹) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hc1))
        exact (Associated.squarefree_iff (⟨hu1.unit, by dsimp only [Sm1]; rw [IsUnit.unit_spec, mul_comm]⟩ : Associated S₁ Sm1)).mp hS1
      have hm1 : multK Sm1 P = 1 := by
        have hpos := multK_pos_of_mem_irredSuppK hP
        by_contra hne
        have hP2 := (pow_dvd_iff_multK_le hPm hPpr hSm1.ne_zero 2).mpr (by omega)
        rw [sq] at hP2; exact hPpr.irreducible.not_isUnit (hSm1_sf P hP2)
      have hm_eq : multK (S₁ * C₁ ^ 2) P = multK (S₂ * C₂ ^ 2) P := by rw [heq]
      have hnf_C : ∀ (c : K), c ≠ 0 → ∀ F : K[X], multK (Polynomial.C c * F) P = multK F P := fun c hc F => by
        by_cases hF0 : F = 0
        · simp [hF0, multK]
        · unfold multK
          rw [UniqueFactorizationMonoid.normalizedFactors_mul (Polynomial.C_ne_zero.mpr hc) hF0,
            UniqueFactorizationMonoid.normalizedFactors_of_isUnit (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)),
            zero_add]
      have hmS1 : multK S₁ P = 1 := by rw [← hnf_C c1⁻¹ (inv_ne_zero hc1) S₁]; exact hm1
      have hL : multK (S₁ * C₁ ^ 2) P = multK S₁ P + 2 * multK C₁ P := by
        unfold multK
        rw [UniqueFactorizationMonoid.normalizedFactors_mul hS10 (pow_ne_zero 2 hC1),
          sq, UniqueFactorizationMonoid.normalizedFactors_mul hC1 hC1, Multiset.count_add, Multiset.count_add]; ring
      have hR : multK (S₂ * C₂ ^ 2) P = multK S₂ P + 2 * multK C₂ P := by
        unfold multK
        rw [UniqueFactorizationMonoid.normalizedFactors_mul hS20 (pow_ne_zero 2 hC2),
          sq, UniqueFactorizationMonoid.normalizedFactors_mul hC2 hC2, Multiset.count_add, Multiset.count_add]; ring
      have hmS2_pos : 0 < multK S₂ P := by omega
      rw [hnf_C c2⁻¹ (inv_ne_zero hc2) S₂]; omega
    obtain ⟨t, ht⟩ := hdiv
    refine ⟨Polynomial.C (c2 * c1⁻¹) * t, ?_⟩
    have h2 : S₂ = Polynomial.C c2 * Sm2 := by
      dsimp only [Sm2]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc2, map_one, one_mul]
    rw [h2, ht]; dsimp only [Sm1]
    rw [map_mul]; ring
  have h21 : S₂ ∣ S₁ := by
    have hS10 : S₁ ≠ 0 := hS1.ne_zero
    have hS20 : S₂ ≠ 0 := hS2.ne_zero
    set c1 := S₁.leadingCoeff; set c2 := S₂.leadingCoeff
    have hc1 : c1 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hS10
    have hc2 : c2 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hS20
    set Sm1 := Polynomial.C c1⁻¹ * S₁; set Sm2 := Polynomial.C c2⁻¹ * S₂
    have hSm1 : Sm1.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hc1]
    have hSm2 : Sm2.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hc2]
    have hdiv : Sm2 ∣ Sm1 := by
      refine monic_dvd_of_multK_le hSm2 hSm1 (fun P hP => ?_)
      have hPm := monic_of_mem_irredSuppK hP
      have hPpr := prime_of_mem_irredSuppK hP
      have hSm2_sf : Squarefree Sm2 := by
        have hu2 : IsUnit (Polynomial.C c2⁻¹) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hc2))
        exact (Associated.squarefree_iff (⟨hu2.unit, by dsimp only [Sm2]; rw [IsUnit.unit_spec, mul_comm]⟩ : Associated S₂ Sm2)).mp hS2
      have hm2 : multK Sm2 P = 1 := by
        have hpos := multK_pos_of_mem_irredSuppK hP
        by_contra hne
        have hP2 := (pow_dvd_iff_multK_le hPm hPpr hSm2.ne_zero 2).mpr (by omega)
        rw [sq] at hP2; exact hPpr.irreducible.not_isUnit (hSm2_sf P hP2)
      have hm_eq : multK (S₁ * C₁ ^ 2) P = multK (S₂ * C₂ ^ 2) P := by rw [heq]
      have hnf_C : ∀ (c : K), c ≠ 0 → ∀ F : K[X], multK (Polynomial.C c * F) P = multK F P := fun c hc F => by
        by_cases hF0 : F = 0
        · simp [hF0, multK]
        · unfold multK
          rw [UniqueFactorizationMonoid.normalizedFactors_mul (Polynomial.C_ne_zero.mpr hc) hF0,
            UniqueFactorizationMonoid.normalizedFactors_of_isUnit (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)),
            zero_add]
      have hmS2 : multK S₂ P = 1 := by rw [← hnf_C c2⁻¹ (inv_ne_zero hc2) S₂]; exact hm2
      have hL : multK (S₁ * C₁ ^ 2) P = multK S₁ P + 2 * multK C₁ P := by
        unfold multK
        rw [UniqueFactorizationMonoid.normalizedFactors_mul hS10 (pow_ne_zero 2 hC1),
          sq, UniqueFactorizationMonoid.normalizedFactors_mul hC1 hC1, Multiset.count_add, Multiset.count_add]; ring
      have hR : multK (S₂ * C₂ ^ 2) P = multK S₂ P + 2 * multK C₂ P := by
        unfold multK
        rw [UniqueFactorizationMonoid.normalizedFactors_mul hS20 (pow_ne_zero 2 hC2),
          sq, UniqueFactorizationMonoid.normalizedFactors_mul hC2 hC2, Multiset.count_add, Multiset.count_add]; ring
      rw [hnf_C c1⁻¹ (inv_ne_zero hc1) S₁]; omega
    obtain ⟨t, ht⟩ := hdiv
    refine ⟨Polynomial.C (c1 * c2⁻¹) * t, ?_⟩
    have h1 : S₁ = Polynomial.C c1 * Sm1 := by
      dsimp only [Sm1]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc1, map_one, one_mul]
    rw [h1, ht]; dsimp only [Sm2]
    rw [map_mul]; ring
  have hSdeg : S₁.natDegree = S₂.natDegree :=
    le_antisymm (Polynomial.natDegree_le_of_dvd h12 hS2.ne_zero)
      (Polynomial.natDegree_le_of_dvd h21 hS1.ne_zero)
  have htot := congrArg Polynomial.natDegree heq
  rw [Polynomial.natDegree_mul hS1.ne_zero (pow_ne_zero 2 hC1),
    Polynomial.natDegree_mul hS2.ne_zero (pow_ne_zero 2 hC2),
    Polynomial.natDegree_pow, Polynomial.natDegree_pow] at htot
  exact ⟨hSdeg, by omega⟩

/-! ## Section 2: Frobenius Derivative Linear Map & Exact Kernel Dimension -/

/-- `K`-linear map `u ↦ (f * u)'` on `Polynomial.degreeLT K A`. In characteristic 2, its kernel
equals `{ u ∈ degreeLT K A | split1K (f * u) = 0 }`. -/
noncomputable def frobDerivLinearMap (K : Type*) [Field K] (A : ℕ) (f : K[X]) :
    Polynomial.degreeLT K A →ₗ[K] K[X] where
  toFun u := (f * u.1).derivative
  map_add' u v := by simp [mul_add]
  map_smul' c u := by
    simp only [RingHom.id_apply, SetLike.val_smul, Polynomial.smul_eq_C_mul]
    rw [show f * (Polynomial.C c * u.1) = Polynomial.C c * (f * u.1) by ring,
      Polynomial.derivative_C_mul]

theorem mem_ker_frobDerivLinearMap_iff {A : ℕ} {f : K[X]} {u : Polynomial.degreeLT K A} :
    u ∈ LinearMap.ker (frobDerivLinearMap K A f) ↔ split1K (f * u.1) = 0 := by
  rw [LinearMap.mem_ker]
  change (f * u.1).derivative = 0 ↔ split1K (f * u.1) = 0
  rw [derivative_eq_split1K_sq, sq_eq_zero_iff]

theorem mem_ker_frobDerivLinearMap_iff_exists_sq {A : ℕ} {f S C : K[X]}
    (hS : Squarefree S) (hC : C ≠ 0) (hfac : f = S * C ^ 2)
    (u : Polynomial.degreeLT K A) :
    u ∈ LinearMap.ker (frobDerivLinearMap K A f) ↔ ∃ U : K[X], u.1 = S * U ^ 2 := by
  rw [mem_ker_frobDerivLinearMap_iff]
  constructor
  · intro h0
    have hsp := frobenius_split_exists_K (f * u.1)
    rw [h0, zero_pow (by decide), mul_zero, add_zero] at hsp
    set V := split0K (f * u.1)
    have hC2 : C ^ 2 ∣ V ^ 2 := ⟨S * u.1, by rw [← hsp, hfac]; ring⟩
    obtain ⟨V₁, hV₁⟩ := dvd_of_sq_dvd_sq hC2
    have hSu : S * u.1 = V₁ ^ 2 := by
      have h1 : C ^ 2 * (S * u.1) = C ^ 2 * V₁ ^ 2 := by
        calc C ^ 2 * (S * u.1) = S * C ^ 2 * u.1 := by ring
          _ = f * u.1 := by rw [← hfac]
          _ = V ^ 2 := hsp
          _ = (C * V₁) ^ 2 := by rw [hV₁]
          _ = C ^ 2 * V₁ ^ 2 := by ring
      exact mul_left_cancel₀ (pow_ne_zero 2 hC) h1
    obtain ⟨U, hU⟩ := sqfree_dvd_of_dvd_sq hS ⟨u.1, hSu.symm⟩
    refine ⟨U, mul_left_cancel₀ hS.ne_zero ?_⟩
    rw [hSu, hU]; ring
  · rintro ⟨U, hu⟩
    have heq : f * u.1 = (S * C * U) ^ 2 + Polynomial.X * (0 : K[X]) ^ 2 := by
      rw [hfac, hu]; ring
    rw [heq, split1K_frob]

/-- Exact dimension of the Frobenius-freezing linear kernel `W = ker(u ↦ (f * u)')` inside
`Polynomial.degreeLT K A`. -/
theorem finrank_ker_frobDerivLinearMap {A : ℕ} {f S C : K[X]}
    (hS : Squarefree S) (hC : C ≠ 0) (hfac : f = S * C ^ 2) :
    Module.finrank K (LinearMap.ker (frobDerivLinearMap K A f)) =
      if A ≤ S.natDegree then 0 else (A - S.natDegree + 1) / 2 := by
  set k : ℕ := if A ≤ S.natDegree then 0 else (A - S.natDegree + 1) / 2
  have hk_bound : ∀ i : Fin k, S.natDegree + 2 * i.1 < A := fun i => by
    have hi : i.1 < k := i.2
    dsimp only [k] at hi
    split_ifs at hi with hle <;> omega
  have hsum_mem : ∀ v : Fin k → K,
      (∑ i : Fin k, Polynomial.C (v i) * (S * Polynomial.X ^ (2 * i.1))) ∈ Polynomial.degreeLT K A := fun v => by
    rw [Polynomial.mem_degreeLT]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe A)).mpr (fun i _ => ?_)
    by_cases hvi : v i = 0
    · rw [hvi, map_zero, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hne : Polynomial.C (v i) * (S * Polynomial.X ^ (2 * i.1)) ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr hvi)
          (mul_ne_zero hS.ne_zero (pow_ne_zero _ Polynomial.X_ne_zero))
      rw [Polynomial.degree_eq_natDegree hne, Polynomial.natDegree_C_mul hvi,
        Polynomial.natDegree_mul hS.ne_zero (pow_ne_zero _ Polynomial.X_ne_zero),
        Polynomial.natDegree_X_pow]
      exact WithBot.coe_lt_coe.mpr (hk_bound i)
  have hsum_ker : ∀ v : Fin k → K,
      (⟨∑ i : Fin k, Polynomial.C (v i) * (S * Polynomial.X ^ (2 * i.1)), hsum_mem v⟩ :
        Polynomial.degreeLT K A) ∈ LinearMap.ker (frobDerivLinearMap K A f) := fun v => by
    rw [mem_ker_frobDerivLinearMap_iff_exists_sq hS hC hfac]
    refine ⟨∑ i : Fin k, Polynomial.C (sqrtK (v i)) * Polynomial.X ^ i.1, ?_⟩
    have hsq_sum : ∀ (s : Finset (Fin k)) (g : Fin k → K[X]), (∑ i ∈ s, g i) ^ 2 = ∑ i ∈ s, (g i) ^ 2 := by
      intro s g; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, CharTwo.add_sq, ih, Finset.sum_insert ha]
    rw [hsq_sum, Finset.mul_sum]
    dsimp only
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_pow, ← Polynomial.C_pow, sq_sqrtK, ← pow_mul, mul_comm i.1 2]; ring
  let φ : (Fin k → K) →ₗ[K] LinearMap.ker (frobDerivLinearMap K A f) :=
    { toFun := fun v => ⟨⟨∑ i : Fin k, Polynomial.C (v i) * (S * Polynomial.X ^ (2 * i.1)), hsum_mem v⟩, hsum_ker v⟩
      map_add' := fun v w => by
        apply Subtype.ext; apply Subtype.ext; dsimp only
        change (∑ i : Fin k, Polynomial.C (v i + w i) * (S * Polynomial.X ^ (2 * i.1))) =
          (∑ i : Fin k, Polynomial.C (v i) * (S * Polynomial.X ^ (2 * i.1))) +
          (∑ i : Fin k, Polynomial.C (w i) * (S * Polynomial.X ^ (2 * i.1)))
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by rw [map_add, add_mul])
      map_smul' := fun c v => by
        apply Subtype.ext; apply Subtype.ext
        simp only [RingHom.id_apply, SetLike.val_smul, Polynomial.smul_eq_C_mul, Pi.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [map_mul, mul_assoc]) }
  have hbij : Function.Bijective φ := by
    constructor
    · intro v w hvw
      have hval : (∑ i : Fin k, Polynomial.C (v i) * (S * Polynomial.X ^ (2 * i.1))) =
          ∑ i : Fin k, Polynomial.C (w i) * (S * Polynomial.X ^ (2 * i.1)) :=
        congrArg (fun x => x.1.1) hvw
      have hfac1 : S * ∑ i : Fin k, Polynomial.C (v i) * Polynomial.X ^ (2 * i.1) =
          S * ∑ i : Fin k, Polynomial.C (w i) * Polynomial.X ^ (2 * i.1) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        calc ∑ i : Fin k, S * (Polynomial.C (v i) * Polynomial.X ^ (2 * i.1))
            = ∑ i : Fin k, Polynomial.C (v i) * (S * Polynomial.X ^ (2 * i.1)) :=
              Finset.sum_congr rfl (fun _ _ => by ring)
          _ = ∑ i : Fin k, Polynomial.C (w i) * (S * Polynomial.X ^ (2 * i.1)) := hval
          _ = _ := Finset.sum_congr rfl (fun _ _ => by ring)
      have hcan := mul_left_cancel₀ hS.ne_zero hfac1
      funext i
      have hcoeff := congrArg (fun p : K[X] => p.coeff (2 * i.1)) hcan
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
      rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at hcoeff
      · simpa using hcoeff
      · intro j _ hji; rw [ite_eq_right (by intro h; exact hji (Fin.ext (by omega))), mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
      · intro j _ hji; rw [ite_eq_right (by intro h; exact hji (Fin.ext (by omega))), mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rintro ⟨u, hu⟩
      obtain ⟨U, hU⟩ := (mem_ker_frobDerivLinearMap_iff_exists_sq hS hC hfac u).mp hu
      refine ⟨fun i => (U.coeff i.1) ^ 2, ?_⟩
      apply Subtype.ext; apply Subtype.ext; dsimp only [φ]
      change (∑ i : Fin k, Polynomial.C ((U.coeff i.1) ^ 2) * (S * Polynomial.X ^ (2 * i.1))) = u.1
      rw [hU]
      have hU2 : U ^ 2 = ∑ i : Fin k, Polynomial.C ((U.coeff i.1) ^ 2) * Polynomial.X ^ (2 * i.1) := by
        by_cases hU0 : U = 0
        · subst hU0; simp
        · have hUdeg : U.natDegree < k := by
            have hu0 : u.1 ≠ 0 := by rw [hU]; exact mul_ne_zero hS.ne_zero (pow_ne_zero 2 hU0)
            have hult : u.1.natDegree < A := natDegree_lt_of_mem_degreeLTK u.2 hu0
            rw [hU, Polynomial.natDegree_mul hS.ne_zero (pow_ne_zero 2 hU0), Polynomial.natDegree_pow] at hult
            dsimp only [k]; rw [ite_eq_right (by omega)]; omega
          ext n
          rw [Polynomial.finsetSum_coeff]
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · rw [show j + j = 2 * j by ring, coeff_sq_even_K]
            by_cases hjk : j < k
            · rw [Finset.sum_eq_single ⟨j, hjk⟩]
              · simp
              · intro i _ hij; rw [ite_eq_right (by intro h; exact hij (Fin.ext (by dsimp only; omega))), mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Finset.sum_eq_zero (fun i _ => by rw [ite_eq_right (by omega), mul_zero]),
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_pow (by decide)]
          · rw [coeff_sq_odd_K]
            symm; exact Finset.sum_eq_zero (fun i _ => by rw [ite_eq_right (by omega), mul_zero])
      rw [hU2, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
  let e : (Fin k → K) ≃ₗ[K] LinearMap.ker (frobDerivLinearMap K A f) := LinearEquiv.ofBijective φ hbij
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-! ## Section 3: Exact Maximal Conductor Degree & Patched Theorem 1 -/

/-- Exact maximal conductor degree over `a : MonicDegK K A` whenever `1 ≤ A`, `Λ * b = S * C^2 ≠ 0`,
and `h = 0 ∨ h.natDegree < A + b.natDegree`. -/
theorem exists_monicDeg_split1_natDegree_eq {A : ℕ} (hA : 1 ≤ A)
    {b h Λ S C : K[X]} (hΛb : Λ * b ≠ 0) (hS0 : S ≠ 0) (hC0 : C ≠ 0)
    (hfac : Λ * b = S * C ^ 2)
    (hh_deg : h = 0 ∨ h.natDegree < A + b.natDegree) :
    ∃ a : MonicDegK K A,
      (split1K (Λ * (a.1 * b + h))).natDegree + 1 =
        (A + S.natDegree + 1) / 2 + C.natDegree := by
  have hΛ0 : Λ ≠ 0 := left_ne_zero_of_mul hΛb
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hΛb
  set N := A + (Λ * b).natDegree
  have hN_fac : N = A + S.natDegree + 2 * C.natDegree := by
    dsimp only [N]
    rw [hfac, Polynomial.natDegree_mul hS0 (pow_ne_zero 2 hC0), Polynomial.natDegree_pow]; ring
  have hΛh_lt : ∀ k : ℕ, N ≤ k → (Λ * h).coeff k = 0 := fun k hk => by
    rcases hh_deg with rfl | hlt
    · simp
    · by_cases hh0 : h = 0
      · simp [hh0]
      · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        rw [Polynomial.natDegree_mul hΛ0 hh0]
        have hΛb_deg : (Λ * b).natDegree = Λ.natDegree + b.natDegree := Polynomial.natDegree_mul hΛ0 hb0
        dsimp only [N] at hk; omega
  have hdeg_le_N : ∀ a : MonicDegK K A, ∀ k : ℕ, N < k → (Λ * (a.1 * b + h)).coeff k = 0 := fun a k hk => by
    rw [show Λ * (a.1 * b + h) = Λ * b * a.1 + Λ * h by ring, Polynomial.coeff_add,
      hΛh_lt k (le_of_lt hk), add_zero]
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    rw [Polynomial.natDegree_mul hΛb a.2.1.ne_zero, a.2.2]; dsimp only [N] at hk; omega
  rcases Nat.even_or_odd N with ⟨M, hNM⟩ | ⟨M, hNM⟩
  · -- Case `N = 2 * M` even (since `1 ≤ A`, `1 ≤ M`)
    have hM1 : 1 ≤ M := by dsimp only [N] at hNM; omega
    let a₁ : MonicDegK K A := ⟨Polynomial.X ^ A, Polynomial.monic_X_pow A, Polynomial.natDegree_X_pow A⟩
    have hlt_pow : (Polynomial.X ^ (A - 1) : K[X]).degree < (Polynomial.X ^ A : K[X]).degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]; exact_mod_cast (by omega : A - 1 < A)
    let a₂ : MonicDegK K A := ⟨Polynomial.X ^ A + Polynomial.X ^ (A - 1),
      (Polynomial.monic_X_pow A).add_of_left hlt_pow,
      by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt_pow, Polynomial.natDegree_X_pow]⟩
    have hdiff_ne : (Λ * (a₂.1 * b + h)).coeff (2 * (M - 1) + 1) ≠
        (Λ * (a₁.1 * b + h)).coeff (2 * (M - 1) + 1) := by
      intro heq
      have hsub0 : (Λ * (a₂.1 * b + h) - Λ * (a₁.1 * b + h)).coeff (2 * (M - 1) + 1) = 0 := by
        rw [Polynomial.coeff_sub, heq, sub_self]
      have halg : Λ * (a₂.1 * b + h) - Λ * (a₁.1 * b + h) = Λ * b * Polynomial.X ^ (A - 1) := by
        dsimp only [a₁, a₂]; ring
      rw [halg] at hsub0
      have hidx : 2 * (M - 1) + 1 = (Λ * b * Polynomial.X ^ (A - 1)).natDegree := by
        rw [Polynomial.natDegree_mul hΛb (pow_ne_zero _ Polynomial.X_ne_zero),
          Polynomial.natDegree_X_pow]; dsimp only [N] at hNM; omega
      rw [hidx] at hsub0
      exact Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero hΛb (pow_ne_zero _ Polynomial.X_ne_zero)) hsub0
    have hex : ∃ a : MonicDegK K A, (Λ * (a.1 * b + h)).coeff (2 * (M - 1) + 1) ≠ 0 := by
      by_cases h1 : (Λ * (a₁.1 * b + h)).coeff (2 * (M - 1) + 1) = 0
      · exact ⟨a₂, fun h2 => hdiff_ne (h2.trans h1.symm)⟩
      · exact ⟨a₁, h1⟩
    obtain ⟨a, ha_ne⟩ := hex
    refine ⟨a, ?_⟩
    have hsp_deg : (split1K (Λ * (a.1 * b + h))).natDegree = M - 1 := by
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => ?_)
        rw [coeff_split1K, hdeg_le_N a (2 * j + 1) (by omega), map_zero]
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [coeff_split1K]; exact fun h0 => ha_ne ((sqrtK_eq_zero_iff _).mp h0)
    rw [hsp_deg]; omega
  · -- Case `N = 2 * M + 1` odd
    let a : MonicDegK K A := ⟨Polynomial.X ^ A, Polynomial.monic_X_pow A, Polynomial.natDegree_X_pow A⟩
    refine ⟨a, ?_⟩
    have ha_ne : (Λ * (a.1 * b + h)).coeff (2 * M + 1) ≠ 0 := by
      rw [show Λ * (a.1 * b + h) = Λ * b * Polynomial.X ^ A + Λ * h by dsimp only [a]; ring,
        Polynomial.coeff_add, hΛh_lt (2 * M + 1) (by omega), add_zero]
      have hidx : 2 * M + 1 = (Λ * b * Polynomial.X ^ A).natDegree := by
        rw [Polynomial.natDegree_mul hΛb (pow_ne_zero _ Polynomial.X_ne_zero),
          Polynomial.natDegree_X_pow]; dsimp only [N] at hNM; omega
      rw [hidx]
      exact Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero hΛb (pow_ne_zero _ Polynomial.X_ne_zero))
    have hsp_deg : (split1K (Λ * (a.1 * b + h))).natDegree = M := by
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => ?_)
        rw [coeff_split1K, hdeg_le_N a (2 * j + 1) (by omega), map_zero]
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [coeff_split1K]; exact fun h0 => ha_ne ((sqrtK_eq_zero_iff _).mp h0)
    rw [hsp_deg]; omega

private theorem natDegree_core_add_sq_ge {b S_b R_b Λ S C : K[X]}
    (hb : b ≠ 0) (hΛ : Λ ≠ 0) (hSb : Squarefree S_b) (hb_fac : b = S_b * R_b ^ 2)
    (hS : Squarefree S) (hC : C ≠ 0) (hΛb_fac : Λ * b = S * C ^ 2) :
    b.natDegree - R_b.natDegree ≤ S.natDegree + C.natDegree := by
  have hRb0 : R_b ≠ 0 := fun h0 => hb (by rw [hb_fac, h0, zero_pow (by decide), mul_zero])
  obtain ⟨S_Λ, R_Λ, _, hSΛ_sf, hRΛ0, hΛ_fac⟩ := exists_sqfree_core_mul_sq hΛ
  set g := EuclideanDomain.gcd S_Λ S_b
  have hg0 : g ≠ 0 := fun h0 => hSb.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  obtain ⟨u, hu⟩ := EuclideanDomain.gcd_dvd_left S_Λ S_b
  obtain ⟨v, hv⟩ := EuclideanDomain.gcd_dvd_right S_Λ S_b
  have hu0 : u ≠ 0 := fun h0 => hSΛ_sf.ne_zero (by rw [hu, h0, mul_zero])
  have hv0 : v ≠ 0 := fun h0 => hSb.ne_zero (by rw [hv, h0, mul_zero])
  have hcop_uv : IsCoprime u v := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab S_Λ S_b
    refine ⟨EuclideanDomain.gcdA S_Λ S_b, EuclideanDomain.gcdB S_Λ S_b, ?_⟩
    apply mul_left_cancel₀ hg0
    calc g * (EuclideanDomain.gcdA S_Λ S_b * u + EuclideanDomain.gcdB S_Λ S_b * v)
        = (g * u) * EuclideanDomain.gcdA S_Λ S_b + (g * v) * EuclideanDomain.gcdB S_Λ S_b := by ring
      _ = S_Λ * EuclideanDomain.gcdA S_Λ S_b + S_b * EuclideanDomain.gcdB S_Λ S_b := by rw [← hu, ← hv]
      _ = g := hbez.symm
      _ = g * 1 := (mul_one g).symm
  have huv_sf : Squarefree (u * v) :=
    squarefree_mul_of_isCoprime hcop_uv (hSΛ_sf.squarefree_of_dvd ⟨g, by rw [mul_comm, hu]⟩)
      (hSb.squarefree_of_dvd ⟨g, by rw [mul_comm, hv]⟩)
  have hu' : S_Λ = g * u := hu
  have hv' : S_b = g * v := hv
  have hprod_eq : S * C ^ 2 = (u * v) * (R_Λ * R_b * g) ^ 2 := by
    rw [← hΛb_fac, hΛ_fac, hb_fac, hu', hv']; ring
  have hC'0 : R_Λ * R_b * g ≠ 0 := mul_ne_zero (mul_ne_zero hRΛ0 hRb0) hg0
  obtain ⟨hS_eq, hC_eq⟩ := natDegree_sqfree_core_unique hS hC huv_sf hC'0 hprod_eq
  have hdeg_b : b.natDegree = S_b.natDegree + 2 * R_b.natDegree := by
    rw [hb_fac, Polynomial.natDegree_mul hSb.ne_zero (pow_ne_zero 2 hRb0), Polynomial.natDegree_pow]
  have hdeg_SΛ : S_Λ.natDegree = g.natDegree + u.natDegree := by
    rw [hu, Polynomial.natDegree_mul hg0 hu0]
  have hdeg_Sb : S_b.natDegree = g.natDegree + v.natDegree := by
    rw [hv, Polynomial.natDegree_mul hg0 hv0]
  have hdeg_uv : (u * v).natDegree = u.natDegree + v.natDegree := Polynomial.natDegree_mul hu0 hv0
  have hdeg_C' : (R_Λ * R_b * g).natDegree = R_Λ.natDegree + R_b.natDegree + g.natDegree := by
    rw [Polynomial.natDegree_mul (mul_ne_zero hRΛ0 hRb0) hg0, Polynomial.natDegree_mul hRΛ0 hRb0]
  omega

/-- **Patched Theorem 1 (General Characteristic-2 Finite Field `K`)**:
For any `A ≥ 1`, nonzero `b = S_b * R_b ^ 2` with squarefree core `S_b`, `h = 0 ∨ h.natDegree < A + b.natDegree`,
and any `a`-independent nonzero multiplier `Λ`, either the Frobenius-freezing linear kernel
`W = ker(u ↦ (Λ * b * u)')` is trivial (`finrank W = 0`), or there exists `a : MonicDegK K A` with
`(split1K (Λ * (a.1 * b + h))).natDegree + 1 ≥ finrank W + (b.natDegree - R_b.natDegree)`. -/
theorem thm_frob_rank_nullity_obstruction_Fq
    {A : ℕ} (hA : 1 ≤ A) {b S_b R_b h Λ : K[X]}
    (hb : b ≠ 0) (hΛ : Λ ≠ 0) (hSb : Squarefree S_b) (hb_fac : b = S_b * R_b ^ 2)
    (hh_deg : h = 0 ∨ h.natDegree < A + b.natDegree) :
    let W := LinearMap.ker (frobDerivLinearMap K A (Λ * b))
    Module.finrank K W = 0 ∨
      ∃ a : MonicDegK K A,
        Module.finrank K W + (b.natDegree - R_b.natDegree) ≤
          (split1K (Λ * (a.1 * b + h))).natDegree + 1 := by
  intro W
  have hΛb : Λ * b ≠ 0 := mul_ne_zero hΛ hb
  obtain ⟨S, C, _, hSsf, hC0, hΛb_fac⟩ := exists_sqfree_core_mul_sq hΛb
  have hdim := finrank_ker_frobDerivLinearMap (A := A) hSsf hC0 hΛb_fac
  by_cases hle : A ≤ S.natDegree
  · left; rw [hdim, ite_eq_left hle]
  · right
    rw [hdim, ite_eq_right hle]
    obtain ⟨a, ha⟩ := exists_monicDeg_split1_natDegree_eq hA hΛb hSsf.ne_zero hC0 hΛb_fac hh_deg
    have hgap := natDegree_core_add_sq_ge hb hΛ hSb hb_fac hSsf hC0 hΛb_fac
    refine ⟨a, ?_⟩
    rw [ha]
    have hceil : (A + S.natDegree + 1) / 2 = (A - S.natDegree + 1) / 2 + S.natDegree := by omega
    omega

/-- **Exact Equality Witness at `Λ = S_b`**: the squarefree core `Λ = S_b` always attains
`finrank W = (A + 1) / 2 ≥ 1` and exact gap `b.natDegree - R_b.natDegree`. -/
theorem thm_frob_rank_nullity_eq_at_core
    {A : ℕ} (hA : 1 ≤ A) {b S_b R_b h : K[X]}
    (hb : b ≠ 0) (hSb : Squarefree S_b) (hb_fac : b = S_b * R_b ^ 2)
    (hh_deg : h = 0 ∨ h.natDegree < A + b.natDegree) :
    let W := LinearMap.ker (frobDerivLinearMap K A (S_b * b))
    Module.finrank K W = (A + 1) / 2 ∧
      ∃ a : MonicDegK K A,
        (split1K (S_b * (a.1 * b + h))).natDegree + 1 =
          Module.finrank K W + (b.natDegree - R_b.natDegree) := by
  intro W
  have hRb0 : R_b ≠ 0 := fun h0 => hb (by rw [hb_fac, h0, zero_pow (by decide), mul_zero])
  have hfac : S_b * b = (1 : K[X]) * (S_b * R_b) ^ 2 := by rw [hb_fac]; ring
  have hC0 : S_b * R_b ≠ 0 := mul_ne_zero hSb.ne_zero hRb0
  have hdim := finrank_ker_frobDerivLinearMap (A := A) (squarefree_one) hC0 hfac
  simp only [Polynomial.natDegree_one, Nat.sub_zero] at hdim
  rw [ite_eq_right (by omega)] at hdim
  obtain ⟨a, ha⟩ := exists_monicDeg_split1_natDegree_eq hA (mul_ne_zero hSb.ne_zero hb)
    one_ne_zero hC0 hfac hh_deg
  simp only [Polynomial.natDegree_one, add_zero] at ha
  have hdeg_b : b.natDegree = S_b.natDegree + 2 * R_b.natDegree := by
    rw [hb_fac, Polynomial.natDegree_mul hSb.ne_zero (pow_ne_zero 2 hRb0), Polynomial.natDegree_pow]
  have hdeg_C : (S_b * R_b).natDegree = S_b.natDegree + R_b.natDegree :=
    Polynomial.natDegree_mul hSb.ne_zero hRb0
  exact ⟨hdim, a, by dsimp only [W]; rw [hdim, ha, hdeg_C]; omega⟩

/-- Even-part Frobenius splitting identity: `split0K F = split1K (X * F)`. -/
theorem split0K_eq_split1K_X_mul (F : K[X]) : split0K F = split1K (Polynomial.X * F) := by
  ext j
  rw [coeff_split0K, coeff_split1K, Polynomial.coeff_X_mul]

/-- **Even-Part Freezing Symmetry**: freezing `split0K (Λ * (a * b + h))` instead of `split1K`
is equivalent to replacing `Λ` by `X * Λ`, obeying the identical lower bound. -/
theorem thm_frob_rank_nullity_even_freeze
    {A : ℕ} (hA : 1 ≤ A) {b S_b R_b h Λ : K[X]}
    (hb : b ≠ 0) (hΛ : Λ ≠ 0) (hSb : Squarefree S_b) (hb_fac : b = S_b * R_b ^ 2)
    (hh_deg : h = 0 ∨ h.natDegree < A + b.natDegree) :
    let W := LinearMap.ker (frobDerivLinearMap K A ((Polynomial.X * Λ) * b))
    Module.finrank K W = 0 ∨
      ∃ a : MonicDegK K A,
        Module.finrank K W + (b.natDegree - R_b.natDegree) ≤
          (split0K (Λ * (a.1 * b + h))).natDegree + 1 := by
  have h := thm_frob_rank_nullity_obstruction_Fq hA hb (mul_ne_zero Polynomial.X_ne_zero hΛ) hSb hb_fac hh_deg
  rcases h with h0 | ⟨a, ha⟩
  · exact Or.inl h0
  · refine Or.inr ⟨a, ?_⟩
    rwa [split0K_eq_split1K_X_mul, ← mul_assoc]

/-! ## Section 4: Exact Pointwise Chen + Möbius Identity -/

omit [CharP K 2] in
/-- **Exact Pointwise Chen + Möbius Identity** over any characteristic-2 finite field `K`:
for `n ≥ 1`, `z = n / 3`, and any shift `h` with `h = 0 ∨ h.natDegree < n`, letting
`S_rough := { P ∈ I_n : ∀ Q ∈ smoothPrimesK K z, ¬ Q ∣ P + h }`,
we have `2 * Twin(n, h) = Chen_P2(n, h, z) - Sq(n, h, z) - S_μ(n, h, z)`. -/
theorem chen_mobius_identity_Fq {n : ℕ} (hn : 1 ≤ n) {h : K[X]}
    (hh : h = 0 ∨ h.natDegree < n) :
    let z := n / 3
    let In := monicIrredFinsetK K n
    let Srough := In.filter (fun P => ∀ Q ∈ smoothPrimesK K z, ¬ (Q ∣ P + h))
    (2 : ℤ) * ((In.filter (fun P => Irreducible (P + h))).card : ℤ) =
      (Srough.card : ℤ) -
      ((Srough.filter (fun P => ¬ Squarefree (P + h))).card : ℤ) -
      ∑ P ∈ Srough, muK (P + h) := by
  intro z In Srough
  have hPh_mon : ∀ P ∈ In, (P + h).Monic ∧ (P + h).natDegree = n := fun P hP => by
    obtain ⟨hPm, hPd, _⟩ := mem_monicIrredFinsetK.mp hP
    rcases hh with rfl | hlt
    · simpa using ⟨hPm, hPd⟩
    · have hdeg_lt : h.degree < P.degree := by
        rw [Polynomial.degree_eq_natDegree hPm.ne_zero, hPd]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt)
      exact ⟨hPm.add_of_left hdeg_lt, by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_lt, hPd]⟩
  have htwin_eq : In.filter (fun P => Irreducible (P + h)) = Srough.filter (fun P => Irreducible (P + h)) := by
    ext P; simp only [Srough, Finset.mem_filter]
    constructor
    · rintro ⟨hP, hIrr⟩
      refine ⟨⟨hP, fun Q hQ hdvd => ?_⟩, hIrr⟩
      obtain ⟨hQm, hQ1, hQz, hQIrr⟩ := mem_smoothPrimesK.mp hQ
      have hPhd := (hPh_mon P hP).2
      rcases hIrr.dvd_iff.mp hdvd with hu | hass
      · exact hQIrr.not_isUnit hu
      · obtain ⟨u, hu⟩ := hass
        have hdeg := congrArg Polynomial.natDegree hu
        rw [Polynomial.natDegree_mul hIrr.ne_zero u.ne_zero,
          Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero, hPhd] at hdeg
        omega
    · rintro ⟨⟨hP, _⟩, hIrr⟩; exact ⟨hP, hIrr⟩
  rw [htwin_eq]
  have hcard_le2 : ∀ P ∈ Srough,
      1 ≤ (UniqueFactorizationMonoid.normalizedFactors (P + h)).card ∧
      (UniqueFactorizationMonoid.normalizedFactors (P + h)).card ≤ 2 := fun P hP => by
    obtain ⟨hPIn, hrough⟩ := Finset.mem_filter.mp hP
    obtain ⟨hmon, hdeg⟩ := hPh_mon P hPIn
    set nf := UniqueFactorizationMonoid.normalizedFactors (P + h)
    have hprod_deg : (nf.map Polynomial.natDegree).sum = n := by
      have hp := prod_normalizedFactors_monic hmon
      have hdeg_m : ∀ s : Multiset K[X], (∀ Q ∈ s, Q.Monic) → s.prod.natDegree = (s.map Polynomial.natDegree).sum := by
        intro s; induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro hs; rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
          have ham := hs a (Multiset.mem_cons_self a s)
          have hsm : s.prod.Monic := by
            simpa using Polynomial.monic_multiset_prod_of_monic s id (fun c hc => hs c (Multiset.mem_cons_of_mem hc))
          rw [Polynomial.natDegree_mul ham.ne_zero hsm.ne_zero, ih (fun c hc => hs c (Multiset.mem_cons_of_mem hc))]
      rw [← hdeg, ← hp]
      exact (hdeg_m nf (fun Q hQ => monic_of_mem_irredSuppK (Multiset.mem_toFinset.mpr hQ))).symm
    have hgt_z : ∀ Q ∈ nf, z + 1 ≤ Q.natDegree := fun Q hQ => by
      have hQm := monic_of_mem_irredSuppK (Multiset.mem_toFinset.mpr hQ)
      have hQIrr := UniqueFactorizationMonoid.irreducible_of_normalized_factor Q hQ
      have hQdvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ
      by_contra hlt; push Not at hlt
      exact hrough Q (mem_smoothPrimesK.mpr ⟨hQm, Irreducible.natDegree_pos hQIrr, by omega, hQIrr⟩) hQdvd
    have hsum_ge : nf.card * (z + 1) ≤ n := by
      rw [← hprod_deg]
      have hgen : ∀ s : Multiset K[X], (∀ Q ∈ s, z + 1 ≤ Q.natDegree) → s.card * (z + 1) ≤ (s.map Polynomial.natDegree).sum := by
        intro s; induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro hs; rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
          have ha := hs a (Multiset.mem_cons_self a s)
          have hs' := ih (fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ))
          have : (s.card + 1) * (z + 1) = s.card * (z + 1) + (z + 1) := by ring
          omega
      exact hgen nf hgt_z
    have hne0 : nf.card ≠ 0 := fun h0 => by
      have hemp : nf = 0 := Multiset.card_eq_zero.mp h0
      rw [hemp, Multiset.map_zero, Multiset.sum_zero] at hprod_deg; omega
    refine ⟨by omega, ?_⟩
    by_contra hgt
    have h3 : 3 * (n / 3 + 1) ≤ nf.card * (n / 3 + 1) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [z] at hsum_ge
    omega
  have hpt : ∀ P ∈ Srough,
      (2 : ℤ) * (if Irreducible (P + h) then 1 else 0) =
        1 - (if ¬ Squarefree (P + h) then 1 else 0) - muK (P + h) := fun P hP => by
    obtain ⟨hPIn, _⟩ := Finset.mem_filter.mp hP
    obtain ⟨hmon, _⟩ := hPh_mon P hPIn
    obtain ⟨h1, h2⟩ := hcard_le2 P hP
    by_cases hIrr : Irreducible (P + h)
    · have hsf : Squarefree (P + h) := hIrr.squarefree
      rw [ite_eq_left hIrr, ite_eq_right (not_not.mpr hsf), muK_irreducible hIrr]; ring
    · rw [ite_eq_right hIrr, mul_zero]
      have hcard2 : (UniqueFactorizationMonoid.normalizedFactors (P + h)).card = 2 := by
        by_contra hne2
        have hcard1 : (UniqueFactorizationMonoid.normalizedFactors (P + h)).card = 1 := by omega
        obtain ⟨Q, hQeq⟩ := Multiset.card_eq_one.mp hcard1
        have hQIrr := UniqueFactorizationMonoid.irreducible_of_normalized_factor Q
          (by rw [hQeq]; exact Multiset.mem_singleton_self Q)
        have hQp : Q = P + h := by
          have := prod_normalizedFactors_monic hmon
          rwa [hQeq, Multiset.prod_singleton] at this
        exact hIrr (hQp ▸ hQIrr)
      by_cases hsf : Squarefree (P + h)
      · rw [ite_eq_right (not_not.mpr hsf)]
        unfold muK; rw [ite_eq_left hsf, hcard2]; norm_num
      · rw [ite_eq_left hsf, muK_of_not_squarefree hsf]; ring
  have hsum := Finset.sum_congr rfl hpt
  rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  exact hsum

end GeneralChar2Field

/-! ## Section 5: Fixed `q = 2` (`ZMod 2`) Specializations -/

/-- **Patched Theorem 1 over `𝔽₂[X]` (`ZMod 2`)**: exact Frobenius rank–nullity degree-gap
obstruction for any `a`-independent nonzero multiplier `Λ : (ZMod 2)[X]`. -/
theorem thm_frob_rank_nullity_obstruction_F2
    {A : ℕ} (hA : 1 ≤ A) {b S_b R_b h Λ : (ZMod 2)[X]}
    (hb : b ≠ 0) (hΛ : Λ ≠ 0) (hSb : Squarefree S_b) (hb_fac : b = S_b * R_b ^ 2)
    (hh_deg : h = 0 ∨ h.natDegree < A + b.natDegree) :
    let W := LinearMap.ker (frobDerivLinearMap (ZMod 2) A (Λ * b))
    Module.finrank (ZMod 2) W = 0 ∨
      ∃ a : MonicDegK (ZMod 2) A,
        Module.finrank (ZMod 2) W + (b.natDegree - R_b.natDegree) ≤
          (split1K (Λ * (a.1 * b + h))).natDegree + 1 :=
  thm_frob_rank_nullity_obstruction_Fq hA hb hΛ hSb hb_fac hh_deg

/-- **Exact Pointwise Chen + Möbius Identity over `𝔽₂[X]` (`ZMod 2`)**. -/
theorem chen_mobius_identity_F2 {n : ℕ} (hn : 1 ≤ n) {h : (ZMod 2)[X]}
    (hh : h = 0 ∨ h.natDegree < n) :
    let z := n / 3
    let In := monicIrredFinsetK (ZMod 2) n
    let Srough := In.filter (fun P => ∀ Q ∈ smoothPrimesK (ZMod 2) z, ¬ (Q ∣ P + h))
    (2 : ℤ) * ((In.filter (fun P => Irreducible (P + h))).card : ℤ) =
      (Srough.card : ℤ) -
      ((Srough.filter (fun P => ¬ Squarefree (P + h))).card : ℤ) -
      ∑ P ∈ Srough, muK (P + h) :=
  chen_mobius_identity_Fq hn hh

end SuperPolyChar2.FrobObstruction
