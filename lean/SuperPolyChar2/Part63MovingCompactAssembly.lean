import SuperPolyChar2.Part63MovingCompactSplit

/-! Exact compact assembly using the actual gated Mangoldt bracket. This is
an arithmetic identity, not an estimate for the signed cofactor correlation. -/

namespace SuperPolyChar2.Part63

open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

theorem movingBracket_right_add_sub (n : ℕ) (h : K[X]) (A B C D : K[X] → ℝ) :
    movingGatedBracket n h A (fun f => B f - C f + D f) =
      movingGatedBracket n h A B - movingGatedBracket n h A C +
        movingGatedBracket n h A D := by
  unfold movingGatedBracket
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  by_cases hf : IsCoprime h f.val
  · simp only [hf, ite_true]
    ring
  · simp [hf]

theorem movingCompactCofactor_eq_collar_sub (n cutoff : ℕ) (f : K[X]) :
    movingCompactCofactorWeight n cutoff f =
      movingCollarWeight n cutoff f - movingLambda f + movingCompactDivisorWeight n cutoff f := by
  rw [movingCollarWeight, movingCompactWeight_eq_sub]
  ring

/-- When the mixed short-divisor/prime term has the same principal term
as the short-divisor square, their coefficients are 2 and -1. The two
remaining gated correlations must still be bounded separately. -/
theorem movingCompact_mainSplit [CharP K 2] (n cutoff : ℕ) {h : K[X]} (hd : h.degree < n) :
    movingCompact n cutoff h =
      2 * movingGatedBracket n h (movingCompactDivisorWeight n cutoff) movingLambda -
      movingGatedBracket n h (movingCompactDivisorWeight n cutoff)
        (movingCompactDivisorWeight n cutoff) -
      2 * movingGatedBracket n h (movingCompactDivisorWeight n cutoff)
        (movingCollarWeight n cutoff) +
      movingGatedBracket n h (movingCompactCofactorWeight n cutoff)
        (movingCompactCofactorWeight n cutoff) := by
  have hm :
      movingGatedBracket n h (movingCompactDivisorWeight n cutoff)
        (movingCompactCofactorWeight n cutoff) =
      movingGatedBracket n h (movingCompactDivisorWeight n cutoff) (movingCollarWeight n cutoff) -
      movingGatedBracket n h (movingCompactDivisorWeight n cutoff) movingLambda +
      movingGatedBracket n h (movingCompactDivisorWeight n cutoff)
        (movingCompactDivisorWeight n cutoff) := by
    have he : movingCompactCofactorWeight (K := K) n cutoff = fun f =>
        movingCollarWeight n cutoff f - movingLambda f + movingCompactDivisorWeight n cutoff f :=
      funext (movingCompactCofactor_eq_collar_sub n cutoff)
    rw [he]
    exact movingBracket_right_add_sub n h _ _ _ _
  rw [movingCompact_four, movingGatedBracket_comm hd
    (movingCompactCofactorWeight n cutoff) (movingCompactDivisorWeight n cutoff), hm]
  ring

set_option maxHeartbeats 1500000 in
private theorem compact_four_abs (a b c d : ℝ) :
    |2*a - b - 2*c + d| ≤ 2 * |a| + |b| + 2 * |c| + |d| := by
  have subAbs (x y : ℝ) : |x-y| ≤ |x| + |y| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le x 0 y
  have h1 : |2*a - b - 2*c + d| ≤ |2*a - b - 2*c| + |d| :=
    abs_add_le (2*a - b - 2*c) d
  have h2 : |2*a - b - 2*c| ≤ |2*a - b| + |2*c| :=
    subAbs (2*a - b) (2*c)
  have h3 : |2*a - b| ≤ |2*a| + |b| := subAbs (2*a) b
  have h4 (x : ℝ) : |2*x| = 2*|x| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  rw [h4 a] at h3
  rw [h4 c] at h2
  linarith only [h1, h2, h3]

/-- An explicit bound for the normalized compact error. The four quantities
on the right correspond to actual arithmetic estimates, not assumed identities. -/
theorem movingCompact_normalized_error_le [CharP K 2] (n cutoff : ℕ)
    {h : K[X]} (hd : h.degree < n) (S : ℝ) :
    |movingCompact n cutoff h / S - 1| ≤
      2 * |movingGatedBracket n h (movingCompactDivisorWeight n cutoff) movingLambda / S - 1| +
      |movingGatedBracket n h (movingCompactDivisorWeight n cutoff)
        (movingCompactDivisorWeight n cutoff) / S - 1| +
      2 * |movingGatedBracket n h (movingCompactDivisorWeight n cutoff)
        (movingCollarWeight n cutoff) / S| +
      |movingGatedBracket n h (movingCompactCofactorWeight n cutoff)
        (movingCompactCofactorWeight n cutoff) / S| := by
  let a := movingGatedBracket n h (movingCompactDivisorWeight n cutoff) movingLambda / S - 1
  let b := movingGatedBracket n h (movingCompactDivisorWeight n cutoff)
    (movingCompactDivisorWeight n cutoff) / S - 1
  let c := movingGatedBracket n h (movingCompactDivisorWeight n cutoff)
    (movingCollarWeight n cutoff) / S
  let d := movingGatedBracket n h (movingCompactCofactorWeight n cutoff)
    (movingCompactCofactorWeight n cutoff) / S
  change |movingCompact n cutoff h / S - 1| ≤ 2 * |a| + |b| + 2 * |c| + |d|
  have he : movingCompact n cutoff h / S - 1 = 2*a - b - 2*c + d := by
    rw [movingCompact_mainSplit n cutoff hd]
    dsimp [a, b, c, d]
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  exact compact_four_abs a b c d

end
end SuperPolyChar2.Part63