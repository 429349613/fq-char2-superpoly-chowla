import SuperPolyChar2.Part63RayResidual
import SuperPolyChar2.Part46l5ResidueCounts
import SuperPolyChar2.Part36b1bRarePairsAndDivisors
import Char2Chowla.Part27b2CSplitAndRegimesFq
import Char2Chowla.Part29bTDualSubBoxAndCRTFq

/-! # Principal ray: exact finite truncation and a divisor-count tail

This concerns all residual monics on the unit support, for arbitrary monic
finite modulus (including repeated factors and the unit modulus).
-/

namespace SuperPolyChar2.Part63

open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open Char2Chowla.Part29b Part36b1b
open scoped Classical
attribute [local instance] fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] {R : K[X]}

-- Isolated finite argument of Part47jCharacterWeights.monic_divisor_mobius,
-- to keep this ray-count calculation independent of its analytic imports.
omit [Fintype K] in
private theorem supp_product {F : K[X]} (hm : F.Monic) (hs : Squarefree F) :
    (∏ P ∈ irredSuppK F,P)=F := by
  classical
  have nd := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
  rw [irredSuppK,←Multiset.toFinset_eq nd]
  simpa [Finset.prod] using prod_normalizedFactors_monic hm

/-- Möbius inversion on the true monic divisors, including F=1. -/
private theorem monic_divisor_mobius {F : K[X]} (hm : F.Monic) :
    ∑ D ∈ monicDivisorsK F, muK D = if F=1 then 1 else 0 := by
  classical
  let S := irredSuppK F
  let prodP := fun U : Finset K[X] => ∏ p ∈ U,p
  have stats {U : Finset K[X]} (hu : U ⊆ S) :
      (prodP U).Monic ∧ Squarefree (prodP U) ∧ irredSuppK (prodP U)=U ∧ prodP U ∣ F := by
    have hmon (p) (hp:p∈U) := monic_of_mem_irredSuppK (hu hp)
    have hprime (p) (hp:p∈U) := prime_of_mem_irredSuppK (hu hp)
    exact ⟨monic_prod_of_monic U id hmon, squarefree_of_monic_prod_primes_K U hmon hprime,
      irredSuppK_prod_monic_primes U (fun p h => ⟨hmon p h,hprime p h⟩),
      (prod_monic_primes_dvd_iff_K hmon hprime F).mpr (fun p h =>
        ((mem_irredSuppK_iff hm.ne_zero).mp (hu h)).2.2)⟩
  have setEq : (monicDivisorsK F).filter Squarefree = S.powerset.image prodP := by
    ext D
    constructor
    · intro hd
      obtain ⟨hd,hs⟩ := mem_filter.mp hd
      obtain ⟨hD,hDF⟩ := (mem_monicDivisorsK hm.ne_zero).mp hd
      refine mem_image.mpr ⟨irredSuppK D,mem_powerset.mpr ?_, supp_product hD hs⟩
      intro p hp
      obtain ⟨pm,pi,pd⟩ := (mem_irredSuppK_iff hD.ne_zero).mp hp
      exact (mem_irredSuppK_iff hm.ne_zero).mpr ⟨pm,pi,pd.trans hDF⟩
    · intro hi
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hi
      obtain ⟨hmU,hs,_,hD⟩ := stats (mem_powerset.mp hU)
      exact mem_filter.mpr ⟨(mem_monicDivisorsK hm.ne_zero).mpr ⟨hmU,hD⟩,hs⟩
  have inj : Set.InjOn prodP S.powerset := by
    intro U hU V hV eq
    exact (stats (mem_powerset.mp hU)).2.2.1.symm.trans
      ((congrArg irredSuppK eq).trans (stats (mem_powerset.mp hV)).2.2.1)
  have supp0 : S=∅ ↔ F=1 := by
    constructor
    · intro e
      have empty : normalizedFactors F = 0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro p hp
        have h : p∈S := Multiset.mem_toFinset.mpr hp
        simp [e] at h
      simpa [empty] using (prod_normalizedFactors_monic hm).symm
    · rintro rfl
      simp [S,irredSuppK]
  simp only [muK,←sum_filter]
  rw [setEq,sum_image inj]
  calc
    (∑ U ∈ S.powerset, (-1:ℤ)^(normalizedFactors (prodP U)).card) =
        ∑ U ∈ S.powerset, (-1:ℤ)^U.card := by
      apply sum_congr rfl
      intro U hU
      obtain ⟨mU,sU,e,_⟩ := stats (mem_powerset.mp hU)
      have nd := (squarefree_iff_nodup_normalizedFactors mU.ne_zero).mp sU
      have count := congrArg Finset.card e
      change (normalizedFactors (prodP U)).toFinset.card=U.card at count
      rw [Multiset.toFinset_card_of_nodup nd] at count
      rw [count]
    _ = _ := by simp only [Finset.sum_powerset_neg_one_pow_card,supp0]

/-- Möbius expansion for the actual finite-character support.
The second polynomial may be zero. -/
theorem principal_unit_expansion (hR : R.Monic) (P : K[X]) :
    (if IsUnit (AdjoinRoot.mk R P) then (1 : ℝ) else 0) =
      ∑ D ∈ monicDivisorsK R, if D ∣ P then (muK D : ℝ) else 0 := by
  have hne : P ≠ 0 ∨ R ≠ 0 := Or.inr hR.ne_zero
  have hG := monicGcdK_monic P R
  have hL := monicGcdK_dvd_left hne
  have hU := monicGcdK_dvd_right hne
  have he : (monicDivisorsK R).filter (fun D => D ∣ P) =
      monicDivisorsK (monicGcdK P R) := by
    ext D
    rw [mem_filter, mem_monicDivisorsK hR.ne_zero, mem_monicDivisorsK hG.ne_zero]
    exact ⟨fun h => ⟨h.1.1, dvd_monicGcdK hne h.2 h.1.2⟩,
      fun h => ⟨⟨h.1, h.2.trans hU⟩, h.2.trans hL⟩⟩
  have hc : IsCoprime P R ↔ monicGcdK P R = 1 := by
    constructor
    · exact fun h => hG.eq_one_of_isUnit (h.isUnit_of_dvd' hL hU)
    intro h
    have hd := dvd_monicGcdK hne (EuclideanDomain.gcd_dvd_left P R)
      (EuclideanDomain.gcd_dvd_right P R)
    rw [h, EuclideanDomain.gcd_eq_gcd_ab] at hd
    obtain ⟨z,hz⟩ := hd
    exact ⟨EuclideanDomain.gcdA P R * z, EuclideanDomain.gcdB P R * z,
      by rw [hz]; ring⟩
  rw [← sum_filter, he, ← Int.cast_sum, monic_divisor_mobius hG]
  simp [Part46l5.unit_mk_iff, hc]

private theorem principal_q_one (K : Type*) [Field K] [Fintype K] : 1 ≤ (qK K : ℝ) := by
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)

/-- Exact inclusion-exclusion on monics of a specified degree. -/
theorem principal_residual_truncation (hR : R.Monic) (w : ℕ) :
    (Fintype.card (ResidualMonic R w) : ℝ) = (qK K : ℝ)^w *
      ∑ D ∈ monicDivisorsK R,
        if D.natDegree ≤ w then (muK D : ℝ) / (qK K : ℝ)^D.natDegree else 0 := by
  have hq : 0 < (qK K : ℝ) := zero_lt_one.trans_le (principal_q_one K)
  calc
    _ = ∑ P : MonicDegK K w,
        if IsUnit (AdjoinRoot.mk R P.val) then (1 : ℝ) else 0 := by
      unfold ResidualMonic
      rw [Fintype.card_subtype, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by
      simp_rw [principal_unit_expansion hR]
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro D hD
      have hm := ((mem_monicDivisorsK hR.ne_zero).mp hD).1
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      change ((dvdFinsetK K w D).card : ℝ) * (muK D : ℝ) = _
      rw [card_monicDegK_dvd w hm]
      split_ifs with hd
      · rw [Nat.cast_pow, pow_sub₀ _ (ne_of_gt hq) hd]
        ring
      · simp

/-- Degree equal to the finite modulus degree: exactly one monic lift of
each invertible residue, including when R = 1. -/
theorem principal_residual_degree (hR : R.Monic) :
    Fintype.card (ResidualMonic R R.natDegree) = Nat.card (AdjoinRoot R)ˣ := by
  let f (P : ResidualMonic R R.natDegree) : (AdjoinRoot R)ˣ := P.property.unit
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_congr (Equiv.ofBijective f _)
  constructor
  · intro P Q he
    apply Subtype.ext
    apply Subtype.ext
    have heq : AdjoinRoot.mk R P.val.val = AdjoinRoot.mk R Q.val.val :=
      congrArg Units.val he
    have hd := AdjoinRoot.mk_eq_mk.mp heq
    have hdP := P.val.property
    have hdQ := Q.val.property
    by_contra hne
    have hlt := degree_sub_lt_left
      (show P.val.val.degree = Q.val.val.degree by
        rw [degree_eq_natDegree hdP.1.ne_zero, degree_eq_natDegree hdQ.1.ne_zero,
          hdP.2, hdQ.2]) hdP.1.ne_zero (hdP.1.trans hdQ.1.symm)
    rw [degree_eq_natDegree hdP.1.ne_zero, hdP.2, ← natDegree_lt_iff_degree_lt
      (sub_ne_zero.mpr hne)] at hlt
    exact hlt.not_ge (natDegree_le_of_dvd hd (sub_ne_zero.mpr hne))
  · intro u
    obtain ⟨P,hP⟩ := AdjoinRoot.mk_surjective (u : AdjoinRoot R)
    have hlt := degree_modByMonic_lt P hR
    let x : MonicDegK K R.natDegree := ⟨R + (P %ₘ R), hR.add_of_left hlt,
      natDegree_add_eq_left_of_degree_lt hlt⟩
    have hx : AdjoinRoot.mk R x.val = (u : AdjoinRoot R) := by
      change AdjoinRoot.mk R (R + P %ₘ R) = _
      rw [map_add, AdjoinRoot.mk_self, zero_add, ← hP]
      exact AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub P R)
    exact ⟨⟨x, hx.symm ▸ u.isUnit⟩, Units.ext hx⟩

/-- The full Euler density is exactly the unit count divided by |R|. -/
theorem principal_residual_density (hR : R.Monic) :
    (∑ D ∈ monicDivisorsK R, (muK D : ℝ) / (qK K : ℝ)^D.natDegree) =
      (Nat.card (AdjoinRoot R)ˣ : ℝ) / (qK K : ℝ)^R.natDegree := by
  have hq : 0 < (qK K : ℝ) := zero_lt_one.trans_le (principal_q_one K)
  apply (eq_div_iff (pow_ne_zero _ hq.ne')).mpr
  rw [mul_comm, ← principal_residual_degree hR, principal_residual_truncation hR]
  congr 1
  apply sum_congr rfl
  intro D hD
  rw [ite_eq_left (natDegree_le_of_dvd ((mem_monicDivisorsK hR.ne_zero).mp hD).2 hR.ne_zero)]

/-- Only divisors longer than the residual can contribute to the discrepancy;
each such divisor costs at most 1/q.  This is zero for w ≥ deg R. -/
theorem principal_residual_late_bound (hR : R.Monic) (w : ℕ) :
    (qK K : ℝ) * |(Fintype.card (ResidualMonic R w) : ℝ) -
        (qK K : ℝ)^w * ((Nat.card (AdjoinRoot R)ˣ : ℝ) / (qK K : ℝ)^R.natDegree)| ≤
      (((monicDivisorsK R).filter (fun D => w < D.natDegree)).card : ℝ) := by
  have hq := principal_q_one K
  have hq' : 0 < (qK K : ℝ) := zero_lt_one.trans_le hq
  rw [← principal_residual_density hR, principal_residual_truncation hR, ← mul_sub,
    ← sum_sub_distrib, abs_mul, abs_of_pos (pow_pos hq' _), ← mul_assoc, ← pow_succ']
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_pos hq' _).le).trans ?_
  rw [mul_sum, ← sum_boole]
  apply sum_le_sum
  intro D _
  by_cases h : D.natDegree ≤ w
  · rw [ite_eq_left h, sub_self, abs_zero, mul_zero, ite_eq_right (not_lt.mpr h)]
  · have ht := lt_of_not_ge h
    rw [ite_eq_right h, zero_sub, abs_neg, abs_div, abs_of_pos (pow_pos hq' _),
      ite_eq_left ht, ← mul_div_assoc, div_le_iff₀ (pow_pos hq' _), one_mul]
    have hu : |(muK D : ℝ)| ≤ 1 := by exact_mod_cast abs_muK_le_one D
    exact (mul_le_of_le_one_right (pow_pos hq' _).le hu).trans
      (pow_le_pow_right₀ hq ht)

/-- The principal-ray residual count differs from its unit-density main term
by at most the number of monic divisors, with no loss in the ray depth. -/
theorem principal_residual_error (hR : R.Monic) (w : ℕ) :
    |(Fintype.card (ResidualMonic R w) : ℝ) -
        (qK K : ℝ)^w * ((Nat.card (AdjoinRoot R)ˣ : ℝ) / (qK K : ℝ)^R.natDegree)| ≤
      ((monicDivisorsK R).card : ℝ) := by
  apply (le_mul_of_one_le_left (abs_nonneg _) (principal_q_one K)).trans
  apply (principal_residual_late_bound hR w).trans
  exact_mod_cast card_filter_le _ _

/-- Actual principal Fourier coefficient, regardless of infinity depth. -/
theorem principal_ray_value (R : K[X]) (w δ : ℕ) :
    residualSum w (1 : RayChar (ResidualRay R δ)) =
      (Fintype.card (ResidualMonic R w) : ℂ) := by
  simp [residualSum, charVal]

/-- Derive the cardinality of the joint ray (including the infinite place)
from the complete fibre and the finite count, not a duality assumption. -/
theorem principal_ray_card (hR : R.Monic) (δ : ℕ) [Fintype (ResidualRay R δ)] :
    (Fintype.card (ResidualRay R δ) : ℝ) =
      (qK K : ℝ)^(R.natDegree + δ) *
        ((Nat.card (AdjoinRoot R)ˣ : ℝ) / (qK K : ℝ)^R.natDegree) := by
  have he := residual_complete_formula hR (w := R.natDegree + δ) le_rfl
    (1 : RayChar (ResidualRay R δ))
  rw [principal_ray_value, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.cast_one,
    one_mul, ite_eq_left rfl, Nat.cast_inj] at he
  rw [← he, principal_residual_truncation hR, ← principal_residual_density hR]
  congr 1
  apply sum_congr rfl
  intro D hD
  exact ite_eq_left ((natDegree_le_of_dvd ((mem_monicDivisorsK hR.ne_zero).mp hD).2
    hR.ne_zero).trans (Nat.le_add_right _ _))

/-- Principal coefficient after the same normalization as the nonprincipal
bucket.  The main term is A/q^t, not A times a second density factor. -/
theorem principal_ray_normalized (hR : R.Monic) (w δ m t : ℕ)
    [Fintype (ResidualRay R δ)] (A : ℂ) (hdeg : t + w = m + (R.natDegree + δ)) :
    ‖A * residualSum w (1 : RayChar (ResidualRay R δ)) /
        ((qK K : ℂ)^m * Fintype.card (ResidualRay R δ)) - A / (qK K : ℂ)^t‖ ≤
      ‖A‖ * ((monicDivisorsK R).card : ℝ) /
        ((qK K : ℝ)^m * Fintype.card (ResidualRay R δ)) := by
  let B := (qK K : ℝ)^w * ((Nat.card (AdjoinRoot R)ˣ : ℝ) / (qK K : ℝ)^R.natDegree)
  have he : (qK K : ℂ)^m * Fintype.card (ResidualRay R δ) =
      (qK K : ℂ)^t * (B : ℂ) := by
    have hr : (qK K : ℝ)^m * Fintype.card (ResidualRay R δ) =
        (qK K : ℝ)^t * B := by
      unfold B
      rw [principal_ray_card hR, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, hdeg]
    exact_mod_cast congrArg Complex.ofReal hr
  have hp : (qK K : ℂ) ≠ 0 := by
    exact_mod_cast (show qK K ≠ 0 from Fintype.card_pos.ne')
  have hc : (Fintype.card (ResidualRay R δ) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  have hb : (B : ℂ) ≠ 0 := (mul_ne_zero_iff.mp (he ▸ mul_ne_zero (pow_ne_zero m hp) hc)).2
  have hmain : A / (qK K : ℂ)^t =
      A * (B : ℂ) / ((qK K : ℂ)^m * Fintype.card (ResidualRay R δ)) := by
    rw [he, mul_div_mul_right _ _ hb]
  rw [hmain, ← sub_div, ← mul_sub, principal_ray_value, norm_div, norm_mul, norm_mul,
    norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact principal_residual_error hR w

end SuperPolyChar2.Part63
