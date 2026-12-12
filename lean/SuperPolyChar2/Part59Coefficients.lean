import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Part 59. Coefficients for linear sections and two hyperplane deletions

The one-factor and two-factor cases use ν = 2 and ν = 4 respectively.
The statements here are polynomial identities and inequalities for finite sums.
-/

namespace SuperPolyChar2.Part59

open Finset Polynomial

/-- The numerical multiplicity before deleting the two hyperplanes. -/
def sliceMultiplicity (ν R i : ℕ) : ℕ :=
  ∑ j ∈ range (i + 1), (ν - 1).choose j * (R - ν).choose (i - j) * 2 ^ (i - j)

/-- Coefficient majorant after the two deletions. -/
noncomputable def coeffCap (ν R i : ℕ) : ℝ :=
  ∑ j ∈ range (i + 1),
    ((ν + 1).choose j : ℝ) * ((R - ν).choose (i - j) : ℝ) * 2 ^ (i - j)

private theorem scaled_binomial_coeff (n i : ℕ) :
    ((1 + C 2 * X : ℝ[X]) ^ n).coeff i = (n.choose i : ℝ) * 2 ^ i := by
  have h := comp_C_mul_X_coeff (p := (1 + X : ℝ[X]) ^ n) (r := (2 : ℝ)) (n := i)
  rw [pow_comp, add_comp, one_comp, X_comp, coeff_one_add_X_pow] at h
  exact h

private theorem binomial_product_coeff (a b i : ℕ) :
    ((1 + X : ℝ[X]) ^ a * (1 + C 2 * X) ^ b).coeff i =
      ∑ j ∈ range (i + 1), (a.choose j : ℝ) * (b.choose (i - j) : ℝ) * 2 ^ (i - j) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_one_add_X_pow, scaled_binomial_coeff, mul_assoc]

theorem sliceMultiplicity_eq_coeff (ν R i : ℕ) :
    (sliceMultiplicity ν R i : ℝ) =
      ((1 + X : ℝ[X]) ^ (ν - 1) * (1 + C 2 * X) ^ (R - ν)).coeff i := by
  rw [binomial_product_coeff, sliceMultiplicity]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem coeffCap_eq_coeff (ν R i : ℕ) :
    coeffCap ν R i =
      ((1 + X : ℝ[X]) ^ (ν + 1) * (1 + C 2 * X) ^ (R - ν)).coeff i :=
  (binomial_product_coeff (ν + 1) (R - ν) i).symm

/-- Convolution by the binomial weights of the two deleted hyperplanes. -/
theorem coeffCap_eq_excision {ν R i : ℕ} (hν : 1 ≤ ν) :
    coeffCap ν R i =
      ∑ j ∈ range (i + 1), ((2 : ℕ).choose j : ℝ) * (sliceMultiplicity ν R (i - j) : ℝ) := by
  rw [coeffCap_eq_coeff, show ν + 1 = 2 + (ν - 1) by omega, pow_add, mul_assoc,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_one_add_X_pow, sliceMultiplicity_eq_coeff]

theorem coeffCap_nonneg (ν R i : ℕ) : 0 ≤ coeffCap ν R i := by
  unfold coeffCap
  exact sum_nonneg fun _ _ => by positivity

/-- Retain a single nonnegative term in the evaluation at t. -/
theorem coeffCap_mul_pow_le {ν R i : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    coeffCap ν R i * t ^ i ≤ (1 + t) ^ (ν + 1) * (1 + 2 * t) ^ (R - ν) := by
  let p : ℝ[X] := (1 + X) ^ (ν + 1) * (1 + C 2 * X) ^ (R - ν)
  have hc (k : ℕ) : 0 ≤ p.coeff k := (coeffCap_eq_coeff ν R k) ▸ coeffCap_nonneg ν R k
  calc
    coeffCap ν R i * t ^ i = p.coeff i * t ^ i := by rw [coeffCap_eq_coeff]
    _ ≤ ∑ k ∈ range (p.natDegree + i + 1), p.coeff k * t ^ k :=
      single_le_sum (f := fun k => p.coeff k * t ^ k)
        (fun k _ => mul_nonneg (hc k) (pow_nonneg ht k)) (mem_range.mpr (by omega))
    _ = p.eval t := (eval_eq_sum_range' (p := p) (by omega) t).symm
    _ = _ := by simp only [p, eval_mul, eval_pow, eval_add, eval_one, eval_X, eval_C]

/-- The uniform coefficient bound at t = 1/42. -/
theorem coeffCap_le {ν R i : ℕ} (hν : ν ≤ R) :
    coeffCap ν R i ≤ (43 / 42 : ℝ) ^ 2 * 42 ^ i * (22 / 21 : ℝ) ^ R := by
  have h := coeffCap_mul_pow_le (ν := ν) (R := R) (i := i)
    (show (0 : ℝ) ≤ 1 / 42 by norm_num)
  rw [show (1 : ℝ) + 1 / 42 = 43 / 42 by norm_num,
      show (1 : ℝ) + 2 * (1 / 42) = 22 / 21 by norm_num,
      one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h
  have hp : (43 / 42 : ℝ) ^ ν ≤ (22 / 21 : ℝ) ^ ν :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    coeffCap ν R i ≤ (43 / 42 : ℝ) ^ (ν + 1) * (22 / 21 : ℝ) ^ (R - ν) * 42 ^ i := h
    _ = 43 / 42 * ((43 / 42 : ℝ) ^ ν * (22 / 21 : ℝ) ^ (R - ν)) * 42 ^ i := by
      rw [pow_succ]
      ring
    _ ≤ (43 / 42 : ℝ) ^ 2 * ((22 / 21 : ℝ) ^ ν * (22 / 21 : ℝ) ^ (R - ν)) * 42 ^ i := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num)
        (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity) (by positivity))
        (by positivity)
    _ = _ := by
      rw [← pow_add, Nat.add_sub_of_le hν]
      ring

end SuperPolyChar2.Part59
