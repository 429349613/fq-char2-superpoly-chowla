import SuperPolyChar2.Part56StepanovRows
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.PowerSeries.WellKnown

namespace SuperPolyChar2.Part56StepanovPhaseTaylor

open Polynomial Part56StepanovRows

variable {K : Type*} [Field K] [CharP K 2]

noncomputable def reciprocal (v : K) (hv : v ≠ 0) : PowerSeries K :=
  PowerSeries.invUnitsSub (Units.mk0 v hv)

omit [CharP K 2] in
theorem coeff_reciprocal (v : K) (hv : v ≠ 0) (n : ℕ) :
    PowerSeries.coeff n (reciprocal v hv) = (v^(n+1))⁻¹ := by
  rw [reciprocal, PowerSeries.coeff_invUnitsSub, one_divp, Units.val_inv_eq_inv_val]
  simp

theorem affine_mul_reciprocal (v : K) (hv : v ≠ 0) :
    (PowerSeries.C v + PowerSeries.X) * reciprocal v hv = 1 := by
  have h21 : (1 : K) + 1 = 0 := by
    simpa only [Nat.cast_two, one_add_one_eq_two] using CharP.cast_eq_zero K 2
  have hX : -(PowerSeries.X : PowerSeries K) = PowerSeries.X := by
    ext n
    rw [map_neg, PowerSeries.coeff_X]
    split <;> simp_all [neg_eq_iff_add_eq_zero]
  rw [← hX, ← sub_eq_add_neg, mul_comm, reciprocal]
  exact PowerSeries.invUnitsSub_mul_sub (Units.mk0 v hv)

noncomputable def taylor (u : K) : K[X] →+* PowerSeries K :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.algEquivAevalXAddC u).toRingHom

omit [CharP K 2] in
@[simp] theorem taylor_C (u v : K) : taylor u (C v) = PowerSeries.C v := by
  simp [taylor, Polynomial.algEquivAevalXAddC_apply]

omit [CharP K 2] in
@[simp] theorem taylor_X (u : K) : taylor u X = PowerSeries.C u + PowerSeries.X := by
  simp [taylor, Polynomial.algEquivAevalXAddC_apply, add_comm]

noncomputable def phase (a b c e u : K) (hu : u ≠ 0) (hu1 : u+1 ≠ 0) : PowerSeries K :=
  PowerSeries.C a * reciprocal u hu + PowerSeries.C b * reciprocal (u+1) hu1 +
    PowerSeries.C c * (PowerSeries.C u + PowerSeries.X) + PowerSeries.C e

theorem phase_taylor_mul (a b c e u : K) (hu : u ≠ 0) (hu1 : u+1 ≠ 0) :
    taylor u (denominator K) * phase a b c e u hu hu1 =
      taylor u (clearedPhase a b c e) := by
  simp only [phase, clearedPhase, denominator, map_mul, map_add, map_one, taylor_C, taylor_X]
  let x := PowerSeries.C u + PowerSeries.X
  have h₀ : x * reciprocal u hu = 1 := affine_mul_reciprocal u hu
  have h₁ : (x+1) * reciprocal (u+1) hu1 = 1 := by
    simpa only [x, map_add, map_one, add_right_comm] using affine_mul_reciprocal (u+1) hu1
  change x*(x+1)*(PowerSeries.C a*reciprocal u hu+PowerSeries.C b*reciprocal (u+1) hu1+
    PowerSeries.C c*x+PowerSeries.C e) = _
  rw [mul_add, mul_add, mul_add]
  have ha : x*(x+1)*(PowerSeries.C a*reciprocal u hu) = PowerSeries.C a*(x+1) := by
    calc
      _ = PowerSeries.C a*(x+1)*(x*reciprocal u hu) := by ring
      _ = _ := by rw [h₀, mul_one]
  have hb : x*(x+1)*(PowerSeries.C b*reciprocal (u+1) hu1) = PowerSeries.C b*x := by
    calc
      _ = PowerSeries.C b*x*((x+1)*reciprocal (u+1) hu1) := by ring
      _ = _ := by rw [h₁, mul_one]
  rw [ha, hb]
  change _ = PowerSeries.C a*(x+1)+PowerSeries.C b*x+PowerSeries.C c*x*(x*(x+1))+
    PowerSeries.C e*(x*(x+1))
  ring

omit [CharP K 2] in
theorem phase_coeff_value (a b c e u : K) (hu : u ≠ 0) (hu1 : u+1 ≠ 0) :
    PowerSeries.coeff 0 (phase a b c e u hu hu1) = a/u+b/(u+1)+c*u+e := by
  simp only [phase, map_add, PowerSeries.coeff_C_mul, coeff_reciprocal, PowerSeries.coeff_C,
    PowerSeries.coeff_X, ite_true, Nat.zero_ne_one, ite_false, zero_add, add_zero, pow_one, div_eq_mul_inv]

omit [CharP K 2] in
theorem phase_coeff_zero (a b c e u : K) (hu : u ≠ 0) (hu1 : u+1 ≠ 0) :
    (clearedPhase a b c e).eval u =
      (denominator K).eval u * PowerSeries.coeff 0 (phase a b c e u hu hu1) := by
  rw [phase_coeff_value]
  simp only [clearedPhase, denominator, eval_add, eval_mul, eval_C, eval_X, eval_one]
  field_simp

omit [CharP K 2] in
private theorem pow_cancel (v : K) (hv : v ≠ 0) (j : ℕ) (hj : 0 < j) :
    v^(2*j)*(v^(j+1))⁻¹ = v^(j-1) := by
  rw [show 2*j = (j-1)+(j+1) by omega, pow_add, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hv), mul_one]

omit [CharP K 2] in
theorem phase_coeff_pos (a b c e u : K) (hu : u ≠ 0) (hu1 : u+1 ≠ 0)
    (j : ℕ) (hj : 0 < j) :
    (denominator K).eval u ^ (2*j) * PowerSeries.coeff j (phase a b c e u hu hu1) =
      (clearedF a b c j).eval u := by
  have hne : j ≠ 0 := by omega
  have coeff_eq : PowerSeries.coeff j (phase a b c e u hu hu1) =
      a*(u^(j+1))⁻¹ + b*((u+1)^(j+1))⁻¹ + c*(if j=1 then 1 else 0) := by
    simp only [phase, map_add, PowerSeries.coeff_C_mul, coeff_reciprocal,
      PowerSeries.coeff_C, PowerSeries.coeff_X, ite_eq_right hne, zero_add, add_zero]
  rw [coeff_eq]
  unfold clearedF denominator
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_one, eval_pow]
  rw [mul_pow, mul_add, mul_add]
  have A : (u^(2*j)*(u+1)^(2*j))*(a*(u^(j+1))⁻¹) = a*u^(j-1)*(u+1)^(2*j) := by
    calc _ = a*(u^(2*j)*(u^(j+1))⁻¹)*(u+1)^(2*j) := by ring
         _ = _ := by rw [pow_cancel u hu j hj]
  have B : (u^(2*j)*(u+1)^(2*j))*(b*((u+1)^(j+1))⁻¹) = b*u^(2*j)*(u+1)^(j-1) := by
    calc _ = b*u^(2*j)*((u+1)^(2*j)*((u+1)^(j+1))⁻¹) := by ring
         _ = _ := by rw [pow_cancel (u+1) hu1 j hj]
  rw [A, B]
  by_cases hj1 : j=1
  · subst j
    simp
    ring
  · simp [hj1]

end SuperPolyChar2.Part56StepanovPhaseTaylor

#print axioms SuperPolyChar2.Part56StepanovPhaseTaylor.phase_taylor_mul
#print axioms SuperPolyChar2.Part56StepanovPhaseTaylor.phase_coeff_zero
#print axioms SuperPolyChar2.Part56StepanovPhaseTaylor.phase_coeff_pos
