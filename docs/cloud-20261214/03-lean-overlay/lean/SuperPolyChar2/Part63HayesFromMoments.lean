import SuperPolyChar2.Part63HayesPrimeInput
import SuperPolyChar2.Part63OneSidedRadius

/-! One-sided split point counts suffice for the actual Hayes root input.
This file does not supply the split point counts. -/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1
open Part53RaySeries Part53RayPolynomial Part53RayEuler
open scoped Classical
noncomputable section

structure HayesOneSidedMoments (K : Type*) [Field K] [Fintype K] : Prop where
  nonprincipal : ∀ {M : K[X]}, M.Monic → ∀ {k : ℕ} (χ : Ray M k →* ℂ),
    (∃ g, χ g ≠ 1) → ∃ s : ℕ, 0 < s ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → 0 < n → -((rayWeight M k χ).trace (s*n)).re ≤
        C * (Real.sqrt (qK K))^(s*n)

theorem HayesOneSidedMoments.toSqrtRoots {K : Type*} [Field K] [Fintype K]
    (H : HayesOneSidedMoments K) : HayesSqrtRoots K := by
  constructor
  intro M hm k χ hnp z hz
  obtain ⟨a,ha,hta⟩ := ray_reciprocal_traces hm χ hnp
  obtain ⟨s,hs,C,hC,N,hmean⟩ := H.nonprincipal hm χ hnp
  have hzprod := hz
  rw [IsRoot.def,ha,eval_prod] at hzprod
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hzprod
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X] at hi
  have hz0 : z ≠ 0 := by
    intro h0
    simp [h0] at hi
  have he : a i = z⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff hz0).mpr (sub_eq_zero.mp hi).symm
  rw [← he]
  have hq : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast (Fintype.card_pos (α := K))
  apply reciprocal_bound_of_eventual_progression_moments (Real.sqrt_pos.2 hq)
    hC a hs N
  intro n hN hn
  simpa only [hta (s*n) (Nat.mul_pos hs hn), Complex.neg_re, neg_neg] using hmean n hN hn

end
end SuperPolyChar2.Part63
