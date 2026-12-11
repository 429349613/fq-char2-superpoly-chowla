import SuperPolyChar2.Part56NativeFrobeniusCoordinate
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Finite.Basic

/-! # Polynomial cancellation for the native Frobenius-minus-identity map -/
namespace SuperPolyChar2.Part56NativeFrobeniusPoles

open Polynomial
variable {K : Type*} [Field K] [CharP K 2]

/-- Common-denominator numerator of x^q+c/x²+(A/D)²+A/D, with D=X*d. -/
noncomputable def numerator (q : ℕ) (c : K) (d A : K[X]) : K[X] :=
  X^q*(X*d)^2+C c*d^2+A^2+A*(X*d)

theorem numerator_eval_zero (q : ℕ) (c : K) (d A : K[X])
    (hd : d.eval 0 = 1) (hA : (A.eval 0)^2 = c) :
    (numerator q c d A).eval 0 = 0 := by
  simp [numerator,hd,hA,CharTwo.add_self_eq_zero]

theorem numerator_derivative_zero (q : ℕ) (c : K) (d A : K[X])
    (hd : d.eval 0 = 1) :
    (numerator q c d A).derivative.eval 0 = A.eval 0 := by
  simp [numerator,pow_two,derivative_add,derivative_mul,hd,
    mul_comm,CharTwo.add_self_eq_zero]

/-- Exact cancellation of one and only one X at the ramified abscissa. -/
theorem exact_zero_factor (q : ℕ) (c : K) (d A : K[X])
    (hd : d.eval 0 = 1) (hA : (A.eval 0)^2 = c) (h0 : A.eval 0 ≠ 0) :
    X ∣ numerator q c d A ∧ ¬ X^2 ∣ numerator q c d A := by
  constructor
  · have E := numerator_eval_zero q c d A hd hA
    have H : X-C (0:K) ∣ numerator q c d A := dvd_iff_isRoot.mpr E
    simpa using H
  · rintro ⟨B,e⟩
    have E := numerator_derivative_zero q c d A hd
    rw [e] at E
    have Z : (derivative (X^2 * B)).eval 0 = 0 := by
      simp [pow_two,derivative_mul]
    exact h0 (E.symm.trans Z)

omit [CharP K 2] in
/-- At a root of the reduced finite-place denominator d, the entire
quadratic denominator factor cancels exactly when A vanishes there.
If A does not vanish, even the first linear factor cannot cancel. -/
theorem nonzero_place_cancellation (q : ℕ) (c : K) (d A : K[X]) (a : K)
    (hd : d.eval a = 0) :
    ((X-C a)^2 ∣ numerator q c d A ↔ A.eval a = 0) ∧
    (X-C a ∣ numerator q c d A ↔ A.eval a = 0) := by
  have evaln : (numerator q c d A).eval a = (A.eval a)^2 := by simp [numerator,hd]
  have first : X-C a ∣ numerator q c d A ↔ A.eval a = 0 := by
    rw [dvd_iff_isRoot, IsRoot.def,evaln,pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)]
  refine ⟨⟨fun h => first.mp ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans h),?_⟩,first⟩
  intro h
  obtain ⟨B,hB⟩ : X-C a ∣ d := dvd_iff_isRoot.mpr hd
  obtain ⟨E,hE⟩ : X-C a ∣ A := dvd_iff_isRoot.mpr h
  rw [hB,hE,numerator]
  refine ⟨X^q*(X*B)^2+C c*B^2+E^2+E*(X*B),?_⟩
  ring


omit [CharP K 2] in
/-- The polynomial numerator of the Artin–Schreier Frobenius sum,
recursively cleared by X^(2^r). -/
noncomputable def traceNum (c : K) : ℕ → K[X]
  | 0 => 0
  | r+1 => (traceNum c r)^2 + X^(2^(r+1)-2)*(X^3+C c)

omit [CharP K 2] in
theorem traceNum_at_zero (c : K) (r : ℕ) :
    (traceNum c (r+1)).eval 0 = c^(2^r) := by
  induction r with
  | zero => simp [traceNum]
  | succ r ih =>
    have hr : 1 ≤ 2^r := Nat.one_le_pow _ _ (by decide)
    have he : 2^(r+1+1)-2 ≠ 0 := by
      rw [pow_succ, pow_succ]
      omega
    rw [traceNum, eval_add, eval_pow, ih, eval_mul, eval_pow, eval_X,
      zero_pow he, zero_mul, add_zero, pow_succ (2:ℕ) r, pow_mul]

omit [CharP K 2] in
noncomputable def actualA (c : K) (r : ℕ) : K[X] := traceNum c r+X^(2^r)

noncomputable def actualD (K : Type*) [Field K] (r : ℕ) : K[X] := 1+X^(2^r-1)

/-- Ramified-zero cancellation for the specific polynomial inputs
to the Frobenius-minus-identity x-map. -/
theorem actual_zero_factor [Fintype K] (c : K) (r : ℕ)
    (hq : Fintype.card K = 2^(r+1)) (hc : c ≠ 0) :
    X ∣ numerator (2^(r+1)) c (actualD K (r+1)) (actualA c (r+1)) ∧
    ¬ X^2 ∣ numerator (2^(r+1)) c (actualD K (r+1)) (actualA c (r+1)) := by
  have hr : 1 ≤ 2^r := Nat.one_le_pow _ _ (by decide)
  have H : 2^(r+1)-1 ≠ 0 := by rw [pow_succ]; omega
  have a : (actualA c (r+1)).eval 0 = c^(2^r) := by
    simp [actualA,traceNum_at_zero,zero_pow (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0))]
  apply exact_zero_factor
  · simp [actualD, zero_pow H]
  · rw [a,←pow_mul,←pow_succ,←hq]
    exact FiniteField.pow_card c
  · rw [a]
    exact pow_ne_zero _ hc


/-- The concrete polynomial evaluates to X^(2^r)(z^(2^r)+z)
on the generic Artin–Schreier equation. This verifies the clearing
factor without assuming the degree of any rational function. -/
theorem traceNum_eval (c a z : K) (ha : a ≠ 0)
    (hf : z^2+z=a+c/a^2) (r : ℕ) :
    (traceNum c r).eval a = a^(2^r)*(z^(2^r)+z) := by
  induction r with
  | zero => simp [traceNum,CharTwo.add_self_eq_zero]
  | succ r ih =>
    have h2 : 2 ≤ 2^(r+1) := by
      have H : 1 ≤ 2^r := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ]
      omega
    have ep : a^(2^(r+1)-2)*a^2=a^(2^(r+1)) := by
      rw [← pow_add, Nat.sub_add_cancel h2]
    have term : a^(2^(r+1)-2)*(a^3+c)=a^(2^(r+1))*(a+c/a^2) := by
      rw [← ep]
      field_simp
    have hz : (z^(2^r)+z)^2+(a+c/a^2)=(z^(2^r))^2+z := by
      rw [CharTwo.add_sq]
      linear_combination -hf + (CharP.cast_eq_zero K 2)*z^2
    rw [traceNum,eval_add,eval_pow,ih,eval_mul,eval_pow,eval_X,
      eval_add,eval_pow,eval_X,eval_C,term,pow_succ (2:ℕ) r,
      pow_mul a,pow_mul z,mul_pow,← mul_add,hz]

/-- At a nonzero K-rational abscissa of a K-point, actual A evaluates
to the nonzero abscissa, and hence the pole survives. -/
theorem actualA_at_rational_point [Fintype K] (c a z : K) (ha : a ≠ 0)
    (hf : z^2+z=a+c/a^2) {r : ℕ} (hq : Fintype.card K = 2^r) :
    (actualA c r).eval a = a := by
  have ap : a^(2^r)=a := hq ▸ FiniteField.pow_card a
  have zp : z^(2^r)=z := hq ▸ FiniteField.pow_card z
  simp [actualA,traceNum_eval c a z ha hf r,ap,zp,CharTwo.add_self_eq_zero]


/-- The polynomial trace numerator agrees with the explicit
Frobenius sum even when the Artin–Schreier equation has no K-root. -/
theorem traceNum_eval_sum (c a : K) (ha : a ≠ 0) (r : ℕ) :
    (traceNum c r).eval a = a^(2^r) *
      (∑ i ∈ Finset.range r, (a+c/a^2)^(2^i)) := by
  induction r with
  | zero => simp [traceNum]
  | succ r ih =>
    have h2 : 2 ≤ 2^(r+1) := by
      have H : 1 ≤ 2^r := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ]
      omega
    have ep : a^(2^(r+1)-2)*a^2=a^(2^(r+1)) := by
      rw [← pow_add, Nat.sub_add_cancel h2]
    have term : a^(2^(r+1)-2)*(a^3+c)=a^(2^(r+1))*(a+c/a^2) := by
      rw [← ep]
      field_simp
    rw [traceNum,eval_add,eval_pow,ih,eval_mul,eval_pow,eval_X,
      eval_add,eval_pow,eval_X,eval_C,term,pow_succ (2:ℕ) r,
      pow_mul a,mul_pow,← mul_add, Finset.sum_range_succ']
    congr 1
    rw [sum_pow_char 2 (Finset.range r) (fun i => (a+c/a^2)^(2^i))]
    simp only [pow_zero,pow_one,pow_succ (2:ℕ),pow_mul]

theorem actual_nonzero_factor [Fintype K] (c a : K) (ha : a ≠ 0) {r : ℕ}
    (hq : Fintype.card K = 2^(r+1)) :
    (X-C a)^2 ∣ numerator (2^(r+1)) c (actualD K (r+1)) (actualA c (r+1)) ↔
      (∑ i ∈ Finset.range (r+1), (a+c/a^2)^(2^i)) = 1 := by
  have d : (actualD K (r+1)).eval a = 0 := by
    have p := FiniteField.pow_card_sub_one_eq_one a ha
    rw [hq] at p
    simp [actualD,p,CharTwo.add_self_eq_zero]
  rw [(nonzero_place_cancellation _ _ _ _ _ d).1]
  have ap := FiniteField.pow_card a
  rw [hq] at ap
  rw [actualA,eval_add,eval_pow,eval_X,traceNum_eval_sum c a ha, ap]
  let S := ∑ i ∈ Finset.range (r+1), (a+c/a^2)^(2^i)
  change a*S+a=0 ↔ S=1
  rw [show a*S+a=a*(S+1) by ring, mul_eq_zero, or_iff_right ha]
  exact ⟨fun e => by simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left e,
    fun e => by rw [e,CharTwo.add_self_eq_zero]⟩

end SuperPolyChar2.Part56NativeFrobeniusPoles
#print axioms SuperPolyChar2.Part56NativeFrobeniusPoles.exact_zero_factor
#print axioms SuperPolyChar2.Part56NativeFrobeniusPoles.nonzero_place_cancellation
#print axioms SuperPolyChar2.Part56NativeFrobeniusPoles.actual_zero_factor

#print axioms SuperPolyChar2.Part56NativeFrobeniusPoles.traceNum_eval
#print axioms SuperPolyChar2.Part56NativeFrobeniusPoles.actualA_at_rational_point

#print axioms SuperPolyChar2.Part56NativeFrobeniusPoles.actual_nonzero_factor
