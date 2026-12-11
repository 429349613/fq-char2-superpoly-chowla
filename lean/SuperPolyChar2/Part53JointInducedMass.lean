import SuperPolyChar2.Part53ConductorSupport
import SuperPolyChar2.Part53JointPrimitiveMass

/-! # Fourth energy for the actual finite shell and infinity core -/
namespace SuperPolyChar2.Part53JointInducedMass
open Polynomial Finset Part47c Part53GaussShell Part53FiniteGaussSupport
open Part53ConductorSupport
open scoped Classical
noncomputable section

/-- Uniform bound for the joint fourth mass of a finite imprimitive
lift and the actual infinity coefficient at its primitive height. -/
theorem actual_joint_shell_fourth {A B : F[X]} [Fintype (AdjoinRoot A)]
    [Fintype (AdjoinRoot B)] [Fintype (AdjoinRoot (A*B))]
    (ha : A.Monic) (hb : B.Monic) (pos : 0<A.natDegree)
    (cop : IsCoprime A B) (sf : Squarefree B)
    (chi : PolynomialCharacter (A*B)) (psi : PolynomialCharacter A)
    (prim : Part48b.Primitive psi)
    (inducing : ∀ P : F[X], IsCoprime P (A*B) → chi.value P=psi.value P)
    {k : ℕ} (hk : 0<k) (xi : Part53HayesActualMass.U k→*ℂ)
    (primI : xi (Part53HayesActualMass.lastDigit k hk)≠1) :
    (∑ a : AdjoinRoot (A*B), ∑ b : Part53HayesBinary.Digits k,
      if IsUnit a then
        ‖normalized (residueCharacter chi) a *
          Part53HayesActualMass.coeff xi (Part53HayesActualMass.digitWeight b)‖^4
      else 0) ≤
      (144*(63/64:ℝ)^A.natDegree*((2:ℝ)⁻¹)^(2*((k-1)/2))) *
        (Part47e.residueUnitCount B:ℝ)⁻¹^3 := by
  let M (a : AdjoinRoot (A*B)) : ℝ :=
    if IsUnit a then ‖normalized (residueCharacter chi) a‖^4 else 0
  let I (b : Part53HayesBinary.Digits k) : ℝ :=
    ‖Part53HayesActualMass.coeff xi (Part53HayesActualMass.digitWeight b)‖^4
  have E (a : AdjoinRoot (A*B)) (b : Part53HayesBinary.Digits k) :
      (if IsUnit a then
        ‖normalized (residueCharacter chi) a *
          Part53HayesActualMass.coeff xi (Part53HayesActualMass.digitWeight b)‖^4 else 0)
        = M a * I b := by
    by_cases hu : IsUnit a
    · simp [M,I,hu,mul_pow]
    · simp [M,hu]
  simp_rw [E,←mul_sum,←sum_mul]
  have FM : (∑ a,M a) =
      (Fintype.card (AdjoinRoot A):ℝ)^2/(nUnits (AdjoinRoot A):ℝ)^3 *
        (Part47e.residueUnitCount B:ℝ)⁻¹^3 :=
    actual_shell_fourth ha hb pos cop sf chi psi prim inducing
  rw [FM, mul_right_comm
    ((Fintype.card (AdjoinRoot A):ℝ)^2/(nUnits (AdjoinRoot A):ℝ)^3)
    ((Part47e.residueUnitCount B:ℝ)⁻¹^3)
    (∑ b,I b)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul (finite_core_decay ha)
    (Part53HayesActualMass.binary_primitive_fourth hk xi primI)
    (by unfold I; positivity) (by positivity)

end
end SuperPolyChar2.Part53JointInducedMass
#print axioms SuperPolyChar2.Part53JointInducedMass.actual_joint_shell_fourth

