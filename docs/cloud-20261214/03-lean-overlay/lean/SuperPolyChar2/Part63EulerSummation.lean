import SuperPolyChar2.Part63CollarAlgebra
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-! # Finite Euler summation for one and two variables

The coefficient map for multiplication by 1-z is adjoint to the
forward difference of the test function (with its terminal term).
The cutoffs below use the *unnormalized* half weight n/2-i, including
index k.  No analytic estimate for Euler products is assumed here.
-/

namespace SuperPolyChar2.Part63.EulerSummation

open Finset

noncomputable section

/-- Coefficients of (1-z)H(z), with the negative-index coefficient set to zero. -/
def coeff (H : ℕ → ℝ) : ℕ → ℝ
  | 0 => H 0
  | i+1 => H (i+1) - H i

/-- Coefficients of (1-z)(1-w)H(z,w). -/
def coeff₂ (H : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  coeff (fun a => coeff (H a) j) i

/-- The positive-index interior of the two-dimensional stencil. -/
theorem coeff₂_succ_succ (H : ℕ → ℕ → ℝ) (i j : ℕ) :
    coeff₂ H (i+1) (j+1) =
      H (i+1) (j+1) - H (i+1) j - H i (j+1) + H i j := by
  simp only [coeff₂, coeff]
  ring

def diff (w : ℕ → ℝ) (i : ℕ) : ℝ := w i - w (i+1)

/-- The finite terminal term is present even for a nonzero endpoint weight. -/
theorem sum_with_boundary (H w : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range (N+1), w i * coeff H i) =
      (∑ i ∈ range N, diff w i * H i) + w N * H N := by
  induction N with
  | zero => simp [coeff]
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ, coeff, diff]
    ring

theorem sum_identity (H w : ℕ → ℝ) {N : ℕ} (hw : w N = 0) :
    (∑ i ∈ range N, w i * coeff H i) = ∑ i ∈ range N, diff w i * H i := by
  have h := sum_with_boundary H w N
  rw [sum_range_succ, hw, zero_mul, zero_mul, add_zero, add_zero] at h
  exact h

/-- Exact rectangular pairing, with zero terminal values outside the sum.
The coefficient at index zero in either direction is included. -/
theorem sum_identity₂ (H : ℕ → ℕ → ℝ) (w v : ℕ → ℝ) {N M : ℕ}
    (hw : w N = 0) (hv : v M = 0) :
    (∑ i ∈ range N, ∑ j ∈ range M, w i * v j * coeff₂ H i j) =
      ∑ i ∈ range N, ∑ j ∈ range M, diff w i * diff v j * H i j := by
  calc
    _ = ∑ j ∈ range M, v j * (∑ i ∈ range N, w i * coeff (fun a => coeff (H a) j) i) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      unfold coeff₂
      ring
    _ = ∑ i ∈ range N, diff w i * (∑ j ∈ range M, v j * coeff (H i) j) := by
      simp_rw [sum_identity _ w hw, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp_rw [sum_identity _ v hv, mul_sum, mul_assoc]

/-- Cut at the last retained integer index k. -/
def cut (n k i : ℕ) : ℝ := if i ≤ k then halfWeight n i else 0

theorem cut_terminal {k N : ℕ} (n : ℕ) (hk : k < N) :
    cut n k N = 0 := ite_eq_right (Nat.not_le.mpr hk)

/-- Inside the cutoff the first difference is exactly one, also for odd n. -/
theorem diff_cut_of_lt {i k n : ℕ} (hk : 2*k ≤ n) (hi : i < k) :
    diff (cut n k) i = 1 := by
  have hn : 2*((i:ℝ)+1) ≤ n := by
    exact_mod_cast (show 2*(i+1) ≤ n by omega)
  unfold diff cut halfWeight
  rw [ite_eq_left (Nat.le_of_lt hi), ite_eq_left (Nat.succ_le_of_lt hi), Nat.cast_succ,
    max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

theorem diff_cut_last (n k : ℕ) : diff (cut n k) k = halfWeight n k := by
  simp [diff, cut]

theorem diff_cut_of_gt (n : ℕ) {i k : ℕ} (hi : k < i) :
    diff (cut n k) i = 0 := by
  simp [diff, cut, Nat.not_le.mpr hi, Nat.not_le.mpr (show k < i+1 by omega)]

theorem diff_cut_bounds {n k : ℕ} (hk : 2*k ≤ n) (i : ℕ) :
    0 ≤ diff (cut n k) i ∧ diff (cut n k) i ≤ n := by
  rcases lt_trichotomy i k with hi|hi|hi
  · rw [diff_cut_of_lt hk hi]
    exact ⟨zero_le_one, by exact_mod_cast (show 1 ≤ n by omega)⟩
  · subst i
    rw [diff_cut_last]
    exact ⟨le_max_left _ _, max_le (by positivity) (by
      have : (0:ℝ) ≤ n := by positivity
      have : (0:ℝ) ≤ k := by positivity
      linarith)⟩
  · rw [diff_cut_of_gt _ hi]
    exact ⟨le_rfl, by positivity⟩

theorem sum_half (H : ℕ → ℝ) {k n : ℕ} (hk : 2*k ≤ n) :
    (∑ i ∈ range (k+1), halfWeight n i * coeff H i) =
      (∑ i ∈ range k, H i) + halfWeight n k * H k := by
  rw [sum_with_boundary]
  congr 1
  apply sum_congr rfl
  intro i hi
  have h := diff_cut_of_lt hk (mem_range.mp hi)
  have hi' := mem_range.mp hi
  simp only [diff, cut, ite_eq_left (Nat.le_of_lt hi'), ite_eq_left (Nat.succ_le_of_lt hi')] at h
  rw [diff, h, one_mul]

/-- A two-dimensional sharp cutoff, including its last row, last column
and corner with the actual (possibly half-integral) endpoint weight. -/
theorem sum_half₂ (H : ℕ → ℕ → ℝ) {k n : ℕ} (hk : 2*k ≤ n) :
    (∑ i ∈ range (k+1), ∑ j ∈ range (k+1),
      halfWeight n i * halfWeight n j * coeff₂ H i j) =
      (∑ i ∈ range k, ((∑ j ∈ range k, H i j) + halfWeight n k * H i k)) +
      halfWeight n k * ((∑ j ∈ range k, H k j) + halfWeight n k * H k k) := by
  have hrow (j : ℕ) :
      (∑ i ∈ range (k+1), halfWeight n i * halfWeight n j * coeff₂ H i j) =
      (∑ i ∈ range k, halfWeight n j * coeff (H i) j) +
        halfWeight n k * (halfWeight n j * coeff (H k) j) := by
    calc
      _ = halfWeight n j * (∑ i ∈ range (k+1),
          halfWeight n i * coeff (fun a => coeff (H a) j) i) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        unfold coeff₂
        ring
      _ = _ := by
        rw [sum_half _ hk, mul_add, mul_sum]
        ring
  rw [sum_comm]
  simp_rw [hrow]
  rw [sum_add_distrib, sum_comm, ← mul_sum]
  simp_rw [sum_half _ hk]

private theorem local_tail {A R x : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R)
    (hx : 0 ≤ x) (hxA : x ≤ A) (u : ℝ) {k d : ℕ} (hd : x = 1 ∨ k ≤ d) :
    |x * u - u| * R ^ k ≤ (A+1) * (|u| * R ^ d) := by
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  rcases hd with h|h
  · rw [h, one_mul, sub_self, abs_zero, zero_mul]
    positivity
  · rw [show x * u - u = (x - 1) * u by ring, abs_mul, mul_assoc]
    refine mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) ?_ (by positivity)
      (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR h) (abs_nonneg _)

/-- A finite one-variable Euler tail. When k grows linearly with n and
the weighted coefficient norm is subexponential, the right-hand side
after dividing by R^k has exponential decay for fixed R>1. -/
theorem sum_cut_tail (H : ℕ → ℝ) {n k N : ℕ} (hk : 2*k ≤ n) (hN : k < N)
    {R : ℝ} (hR : 1 ≤ R) :
    |(∑ i ∈ range N, cut n k i * coeff H i) - ∑ i ∈ range N, H i| * R^k ≤
      ((n : ℝ)+1) * ∑ i ∈ range N, |H i| * R^i := by
  rw [sum_identity H _ (cut_terminal n hN), ← sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _)
    (pow_nonneg (le_trans zero_le_one hR) k)) ?_
  rw [sum_mul, mul_sum]
  apply sum_le_sum
  intro i _
  obtain ⟨h₀,h₁⟩ := diff_cut_bounds hk i
  refine local_tail (by positivity) hR h₀ h₁ (H i) ?_
  rcases lt_or_ge i k with hi|hi
  · exact Or.inl (diff_cut_of_lt hk hi)
  · exact Or.inr hi

/-- A finite two-variable tail bound against the complete rectangular
coefficient mass. Only indices where i+j ≥ k can contribute an error.
The bound does not assume a positive coefficient or a fixed modulus. -/
theorem sum_cut_tail₂ (H : ℕ → ℕ → ℝ) {n k N : ℕ} (hk : 2*k ≤ n) (hN : k < N)
    {R : ℝ} (hR : 1 ≤ R) :
    |(∑ i ∈ range N, ∑ j ∈ range N, cut n k i * cut n k j * coeff₂ H i j) -
      ∑ i ∈ range N, ∑ j ∈ range N, H i j| * R^k ≤
      ((n : ℝ)^2+1) * ∑ i ∈ range N, ∑ j ∈ range N, |H i j| * R^(i+j) := by
  rw [sum_identity₂ H _ _ (cut_terminal n hN) (cut_terminal n hN), ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  have hs (T : ℕ → ℕ → ℝ) :
      |∑ i ∈ range N, ∑ j ∈ range N, T i j| ≤
      ∑ i ∈ range N, ∑ j ∈ range N, |T i j| :=
    le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
  refine le_trans (mul_le_mul_of_nonneg_right (hs _)
    (pow_nonneg (le_trans zero_le_one hR) k)) ?_
  simp_rw [sum_mul, mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  obtain ⟨hi₀,hi₁⟩ := diff_cut_bounds hk i
  obtain ⟨hj₀,hj₁⟩ := diff_cut_bounds hk j
  have hprod : diff (cut n k) i * diff (cut n k) j ≤ (n : ℝ)^2 := by
    rw [sq]
    exact mul_le_mul hi₁ hj₁ hj₀ (by positivity)
  refine local_tail (sq_nonneg _) hR (mul_nonneg hi₀ hj₀) hprod (H i j) ?_
  rcases lt_or_ge (i+j) k with h|h
  · left
    rw [diff_cut_of_lt hk (show i < k by omega),
      diff_cut_of_lt hk (show j < k by omega), one_mul]
  · exact Or.inr h

end
end SuperPolyChar2.Part63.EulerSummation

#print axioms SuperPolyChar2.Part63.EulerSummation.sum_identity
#print axioms SuperPolyChar2.Part63.EulerSummation.sum_identity₂
#print axioms SuperPolyChar2.Part63.EulerSummation.sum_half
#print axioms SuperPolyChar2.Part63.EulerSummation.sum_half₂
#print axioms SuperPolyChar2.Part63.EulerSummation.sum_cut_tail
#print axioms SuperPolyChar2.Part63.EulerSummation.sum_cut_tail₂
