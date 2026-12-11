import SuperPolyChar2.Part55OrdinaryRIApproxRecurrence
import SuperPolyChar2.Part55OrdinaryRILowerEnvelope

/-! # The actual lower approximants inherit the upper geometric tail -/
namespace SuperPolyChar2.Part55OrdinaryRIApproxError

open Polynomial Finset
open Part55OrdinaryRIWalk Part55OrdinaryRIOneStep Part55OrdinaryRIPhysicalChild
open Part55OrdinaryRITransitions Part55OrdinaryRIActualRecurrence
open Part55OrdinaryRIApproxRecurrence Part55OrdinaryRILowerEnvelope
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {h : K[X]}

theorem lower_error (w : ℕ) (w1 : 1 ≤ w) (k : ℕ)
    (i : State h) (wz : w ≤ i.z) (fit : fitB false i)
    {A C : ℝ} (A0 : 0 ≤ A) (C0 : 0 ≤ C)
    (coh : ∀ d, w ≤ d → d ≤ i.z → ∀ pick : K[X]→Prop,
      degreeCoefficient i.P d pick ≤ A*(i.z:ℝ)/(d:ℝ)^2)
    (bf : ∀ j : State h, w ≤ j.z → |upEval j.R j.P-upperApprox w w1 k j| ≤ C*radius j) :
    |lowEval i.R i.P-lowerApprox w w1 k i| ≤ (2*A*C*Real.exp 1)*radius i := by
  rw [lowEval_row w w1 i fit,lowerApprox,add_sub_add_left_eq_sub]
  unfold row
  rw [←sum_sub_distrib]
  simp only [←mul_sub]
  exact lower_row_bound w w1 i wz fit (fun j=>upEval j.R j.P-upperApprox w w1 k j)
    A0 C0 coh (fun j _=>bf j)

end
end SuperPolyChar2.Part55OrdinaryRIApproxError

#print axioms SuperPolyChar2.Part55OrdinaryRIApproxError.lower_error
