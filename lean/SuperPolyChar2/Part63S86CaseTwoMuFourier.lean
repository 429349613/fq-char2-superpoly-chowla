import SuperPolyChar2.Part63S86CaseTwoPhase
import SuperPolyChar2.Part36b1bRarePairsAndDivisors
import Char2Chowla.Part27b2CSplitAndRegimesFq
import Char2Chowla.Part27b1ACauchySchwarzAndCongrFq
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Genuine Möbius Fourier product for a monic polynomial, including
non-squarefree polynomials. Compact smooth kernels can be made Schwartz
by Mathlib's HasCompactSupport.toSchwartzMap. -/

namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset UniqueFactorizationMonoid Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Char2Chowla.Part27b2CS Char2Chowla.Part27b1A SuperPolyChar2.Part36b1b
open MeasureTheory
open scoped Classical FourierTransform RealInnerProductSpace
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

omit [Fintype K] in
private theorem mu_of_product {U : Finset K[X]} (mp : ∀ p∈U, p.Monic ∧ Prime p) :
    (muK (∏ p∈U,p):ℂ)=(-1:ℂ)^U.card := by
  have M (p : K[X]) (hp : p∈U) := (mp p hp).1
  have Pr (p : K[X]) (hp : p∈U) := (mp p hp).2
  have hm : (∏ p∈U,p).Monic := monic_prod_of_monic U id M
  have sf := squarefree_of_monic_prod_primes_K U M Pr
  have nd := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp sf
  have hc : (UniqueFactorizationMonoid.normalizedFactors (∏ p∈U,p)).card=U.card := by
    rw [←Multiset.toFinset_card_of_nodup nd]
    exact congrArg Finset.card (irredSuppK_prod_monic_primes U mp)
  rw [muK,ite_eq_left sf,hc]
  norm_num

private theorem squarefree_subsets {F : K[X]} (fm : F.Monic) (w : K[X]→ℂ) :
    (∑ D ∈ (monicDivisorsK F).filter Squarefree, w D) =
      ∑ U ∈ (irredSuppK F).powerset, w (∏ P∈U,P) := by
  let S := irredSuppK F
  let tag := fun U : Finset K[X] => ∏ P∈U,P
  have H (U : Finset K[X]) (hu : U⊆S) :
      (tag U).Monic ∧ Squarefree (tag U) ∧ irredSuppK (tag U)=U ∧ tag U∣F := by
    have mon (P : K[X]) (hp : P∈U) := monic_of_mem_irredSuppK (hu hp)
    have pr (P : K[X]) (hp : P∈U) := prime_of_mem_irredSuppK (hu hp)
    exact ⟨monic_prod_of_monic U id mon,squarefree_of_monic_prod_primes_K U mon pr,
      irredSuppK_prod_monic_primes U (fun P hp => ⟨mon P hp,pr P hp⟩),
      (prod_monic_primes_dvd_iff_K mon pr F).mpr
        (fun P hp => ((mem_irredSuppK_iff fm.ne_zero).mp (hu hp)).2.2)⟩
  have e : (monicDivisorsK F).filter Squarefree = S.powerset.image tag := by
    ext D
    constructor
    · rintro hD
      obtain ⟨dp,ds⟩ := mem_filter.mp hD
      obtain ⟨dm,df⟩ := (mem_monicDivisorsK fm.ne_zero).mp dp
      apply mem_image.mpr
      refine ⟨irredSuppK D,mem_powerset.mpr (fun P hp => ?_),?_⟩
      · obtain ⟨pm,pi,pd⟩ := (mem_irredSuppK_iff dm.ne_zero).mp hp
        exact (mem_irredSuppK_iff fm.ne_zero).mpr ⟨pm,pi,pd.trans df⟩
      · exact (eq_prod_irredSuppK_of_monic_sqf dm ds).symm
    · rintro hD
      obtain ⟨U,hu,rfl⟩ := mem_image.mp hD
      obtain ⟨um,us,_,ud⟩ := H U (mem_powerset.mp hu)
      exact mem_filter.mpr ⟨(mem_monicDivisorsK fm.ne_zero).mpr ⟨um,ud⟩,us⟩
  rw [e,sum_image]
  intro U hu V hv he
  exact (H U (mem_powerset.mp hu)).2.2.1.symm.trans
    ((congrArg irredSuppK he).trans (H V (mem_powerset.mp hv)).2.2.1)

theorem mobius_fourier_product {F : K[X]} (fm : F.Monic) (z : ℂ) :
    (∑ D ∈ monicDivisorsK F, (muK D:ℂ)*Complex.exp (z*D.natDegree)) =
      ∏ P∈irredSuppK F,(1-Complex.exp (z*P.natDegree)) := by
  let w (D : K[X]) := (muK D:ℂ)*Complex.exp (z*D.natDegree)
  have W : (∑ D∈monicDivisorsK F,w D)=∑ D∈(monicDivisorsK F).filter Squarefree,w D := by
    rw [sum_filter]
    apply sum_congr rfl
    intro D _
    by_cases hd : Squarefree D
    · simp [hd]
    · simp [w,hd,muK_of_not_squarefree hd]
  change (∑ D∈monicDivisorsK F,w D)=_
  rw [W,squarefree_subsets fm]
  simp only [sub_eq_add_neg,prod_one_add]
  apply sum_congr rfl
  intro U hu
  have hs := mem_powerset.mp hu
  have a (P : K[X]) (hp : P∈U) := monic_of_mem_irredSuppK (hs hp)
  unfold w
  have de := natDegree_prod_of_monic U id a
  simp only [id_eq] at de
  rw [mu_of_product (fun P hp=>⟨a P hp,prime_of_mem_irredSuppK (hs hp)⟩),de]
  simp only [Nat.cast_sum,mul_sum,Complex.exp_sum,prod_neg]

/-- Every fixed polynomial moment of a Schwartz Fourier transform is
Lebesgue integrable. Case 2 uses only this elementary consequence,
not the stronger Gevrey decay needed in Case 1. -/
theorem schwartz_weighted_L1 (f : SchwartzMap ℝ ℂ) (m : ℕ) :
    Integrable (fun t : ℝ => (1+|t|)^m * ‖f t‖) := by
  have h := f.integrable_pow_mul volume m
  have hi : Integrable (fun t : ℝ => (2:ℝ)^m*(‖f t‖ + ‖t‖^m*‖f t‖)) :=
    (f.integrable.norm.add h).const_mul _
  apply hi.mono' (by fun_prop)
  filter_upwards [] with t
  rw [Real.norm_of_nonneg (by positivity)]
  have p : (1+|t|)^m ≤ (2:ℝ)^m + (2:ℝ)^m*|t|^m := by
    by_cases ht : |t|≤1
    · exact (pow_le_pow_left₀ (by positivity) (by linarith only [ht] : 1+|t|≤2) m).trans
        (le_add_of_nonneg_right (by positivity))
    · have H := pow_le_pow_left₀ (by positivity : 0≤1+|t|)
        (by linarith only [lt_of_not_ge ht] : 1+|t|≤2*|t|) m
      rw [mul_pow] at H
      exact H.trans (le_add_of_nonneg_left (by positivity))
  apply (mul_le_mul_of_nonneg_right p (norm_nonneg _)).trans_eq
  rw [Real.norm_eq_abs]
  ring

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.mobius_fourier_product
#print axioms SuperPolyChar2.Part63.S86CaseTwo.schwartz_weighted_L1
