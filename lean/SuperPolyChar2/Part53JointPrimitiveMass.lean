import SuperPolyChar2.Part53HayesActualMass
import SuperPolyChar2.Part53FiniteGaussBinary

/-! # Joint primitive finite--infinite fourth mass in binary characteristic -/
namespace SuperPolyChar2.Part53JointPrimitiveMass
open Polynomial Finset Part47c Part48b
open scoped Classical
noncomputable section

/-- A joint character on the two actual factor groups splits with no
sign or normalization loss. -/
theorem split_character {G H : Type*} [Monoid G] [Monoid H]
    (c : G×H→*ℂ) (x : G) (y : H) : c (x,y)=c (x,1)*c (1,y) := by
  rw [←map_mul]
  congr 1; simp

/-- Exact joint coefficient factorization for finite groups with the
probability normalization on both factors. -/
theorem split_coefficient {G H : Type*} [Monoid G] [Monoid H] [Fintype G] [Fintype H]
    (c : G×H→*ℂ) (a : G→ℂ) (b : H→ℂ) :
    (∑ xy : G×H,c xy*a xy.1*b xy.2)/(Fintype.card (G×H):ℂ) =
      ((∑ x,c (x,1)*a x)/(Fintype.card G:ℂ)) * ((∑ y,c (1,y)*b y)/(Fintype.card H:ℂ)) := by
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_mul_div_comm]
  congr 1
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [split_character]
  ring

/-- The actual primitive finite factor over a monic positive-degree
binary modulus and the actual primitive infinity factor satisfy the
joint fourth-moment budget. This is a fixed-conductor statement:
imprimitive lifts still have to be counted separately. -/
theorem actual_product_fourth {m : (ZMod 2)[X]} [Fintype (AdjoinRoot m)]
    (hm : m.Monic) (mp : 0 < m.natDegree) (chiF : PolynomialCharacter m) (primF : Primitive chiF)
    {k : ℕ} (hk : 0<k) (chiI : Part53HayesActualMass.U k→*ℂ)
    (primI : chiI (Part53HayesActualMass.lastDigit k hk)≠1) :
    let phi := ((univ : Finset (AdjoinRoot m)).filter IsUnit).card
    let F := fun x => Part53FiniteGaussSupport.transform
      (Part53FiniteGaussSupport.residueCharacter chiF)
      (fun u => (Part53FiniteGaussBinary.phase u:ℂ)) x/(phi:ℂ)
    let I := fun a : Part53HayesBinary.Digits k =>
      Part53HayesActualMass.coeff chiI (Part53HayesActualMass.digitWeight a)
    (∑ x,∑ a,‖F x*I a‖^4)≤
      ((Fintype.card (AdjoinRoot m):ℝ)^2/(phi:ℝ)^3)*((2:ℝ)⁻¹)^(2*((k-1)/2)) := by
  intro phi F I
  simp only [norm_mul,mul_pow,←mul_sum,←sum_mul]
  have H : (∑ x,‖F x‖^4)=(Fintype.card (AdjoinRoot m):ℝ)^2/(phi:ℝ)^3 :=
    Part53FiniteGaussBinary.actual_binary_finite_mass hm mp chiF primF
  rw [H]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Part53HayesActualMass.binary_primitive_fourth hk chiI primI

end
end SuperPolyChar2.Part53JointPrimitiveMass
#print axioms SuperPolyChar2.Part53JointPrimitiveMass.actual_product_fourth