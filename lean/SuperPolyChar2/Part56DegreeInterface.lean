import SuperPolyChar2.Part56KloostermanCurve
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The precise degree-form input for the native Hasse route -/
namespace SuperPolyChar2.Part56DegreeInterface
open Part56KloostermanCurve

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Finite-field Kloosterman sharp bound conditional on the actual
curve endomorphism degree formula. The formula is a hypothesis
here, not a substitute for proving Frobenius and kernel degrees. -/
theorem kloosterman_bound_of_degree_form {a : K} (ha : a≠0) (b : K)
    (degree : ℤ→ℤ→ℤ) (nn : ∀ m n, 0≤degree m n)
    (formula : ∀ m n : ℤ, degree m n=m^2+
      ((Fintype.card K:ℤ)+1-(ellipticCount (a*b):ℤ))*m*n+(Fintype.card K:ℤ)*n^2) :
    |(kloosterman a b:ℝ)|≤2*Real.sqrt (Fintype.card K:ℝ) := by
  let t : ℤ := (Fintype.card K:ℤ)+1-(ellipticCount (a*b):ℤ)
  have quad (m n : ℤ) : 0≤m^2+t*m*n+(Fintype.card K:ℤ)*n^2 := by
    rw [←formula]
    exact nn m n
  have bound : t^2≤4*(Fintype.card K:ℤ) :=
    hasse_degree_discriminant t _ quad
  have E : kloosterman a b= -t := by
    rw [kloosterman_point_error ha]
    dsimp [t]
    ring
  have R : (kloosterman a b:ℝ)^2≤4*(Fintype.card K:ℝ) := by
    rw [E,Int.cast_neg,neg_sq]
    exact_mod_cast bound
  rw [←Real.sqrt_sq_eq_abs]
  apply (Real.sqrt_le_sqrt R).trans_eq
  rw [Real.sqrt_mul (by norm_num : 0≤(4:ℝ))]
  rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.sqrt_sq_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]

end SuperPolyChar2.Part56DegreeInterface
#print axioms SuperPolyChar2.Part56DegreeInterface.kloosterman_bound_of_degree_form

