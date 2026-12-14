import SuperPolyChar2.Part63MovingTwinAssembly

/-! Exact finite arithmetic interfaces for the compact and collar terms.
No estimate for any signed correlation is assumed or asserted here. -/
namespace SuperPolyChar2.Part63

open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

def movingCompactDivisorWeight (n cutoff : ℕ) (f : K[X]) : ℝ :=
  ∑ d ∈ (range (n+1)).filter (fun d => d ≤ cutoff),
    halfWeight n d * movingMuRow d f

def movingCompactCofactorWeight (n cutoff : ℕ) (f : K[X]) : ℝ :=
  ∑ d ∈ (range (n+1)).filter (fun d => d ≤ cutoff),
    halfWeight n d * movingMuRow (n-d) f

theorem movingCompactWeight_eq_sub (n cutoff : ℕ) (f : K[X]) :
    movingCompactWeight n cutoff f =
      movingCompactDivisorWeight n cutoff f - movingCompactCofactorWeight n cutoff f := by
  simp only [movingCompactWeight, movingCompactDivisorWeight, movingCompactCofactorWeight,
    mul_sub, sum_sub_distrib]

theorem movingBracket_sub_sub (n : ℕ) (h : K[X]) (A B C D : K[X] → ℝ) :
    movingGatedBracket n h (fun f => A f - B f) (fun f => C f - D f) =
       movingGatedBracket n h A C - movingGatedBracket n h A D -
        movingGatedBracket n h B C + movingGatedBracket n h B D := by
  unfold movingGatedBracket
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  by_cases hh : IsCoprime h f.val
  · simp only [hh, ite_true]
    ring
  · simp [hh]

theorem movingCompact_four (n cutoff : ℕ) (h : K[X]) :
    movingCompact n cutoff h =
      movingGatedBracket n h (movingCompactDivisorWeight n cutoff)
        (movingCompactDivisorWeight n cutoff) -
      movingGatedBracket n h (movingCompactDivisorWeight n cutoff)
        (movingCompactCofactorWeight n cutoff) -
      movingGatedBracket n h (movingCompactCofactorWeight n cutoff)
        (movingCompactDivisorWeight n cutoff) +
      movingGatedBracket n h (movingCompactCofactorWeight n cutoff)
        (movingCompactCofactorWeight n cutoff) := by
  have he : movingCompactWeight (K := K) n cutoff = fun f =>
      movingCompactDivisorWeight n cutoff f - movingCompactCofactorWeight n cutoff f :=
    funext (movingCompactWeight_eq_sub n cutoff)
  unfold movingCompact
  rw [he, movingBracket_sub_sub]

def movingCollarWeight (n cutoff : ℕ) (f : K[X]) : ℝ :=
  movingLambda f - movingCompactWeight n cutoff f

theorem movingCollar_three (n cutoff : ℕ) (h : K[X]) :
    movingGatedBracket n h movingLambda movingLambda - movingCompact n cutoff h =
      movingGatedBracket n h (movingCompactWeight n cutoff) (movingCollarWeight n cutoff) +
      movingGatedBracket n h (movingCollarWeight n cutoff) (movingCompactWeight n cutoff) +
      movingGatedBracket n h (movingCollarWeight n cutoff) (movingCollarWeight n cutoff) := by
  unfold movingCompact movingCollarWeight movingGatedBracket
  rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  by_cases hh : IsCoprime h f.val
  · simp only [hh, ite_true]
    ring
  · simp [hh]

theorem movingCollar_two [CharP K 2] (n cutoff : ℕ) {h : K[X]} (hd : h.degree < n) :
    movingGatedBracket n h movingLambda movingLambda - movingCompact n cutoff h =
      2 * movingGatedBracket n h (movingCompactWeight n cutoff) (movingCollarWeight n cutoff) +
      movingGatedBracket n h (movingCollarWeight n cutoff) (movingCollarWeight n cutoff) := by
  rw [movingCollar_three, movingGatedBracket_comm hd (movingCollarWeight n cutoff)
    (movingCompactWeight n cutoff)]
  ring

/-- A normalized two-term sufficient error bound. The arithmetic estimates
on the two signed terms are separate, not replaced by estimates termwise
on their divisor expansions. -/
theorem movingCollar_abs_le [CharP K 2] (n cutoff : ℕ) {h : K[X]} (hd : h.degree < n) :
    |movingGatedBracket n h movingLambda movingLambda - movingCompact n cutoff h| ≤
      2 * |movingGatedBracket n h (movingCompactWeight n cutoff) (movingCollarWeight n cutoff)| +
        |movingGatedBracket n h (movingCollarWeight n cutoff) (movingCollarWeight n cutoff)| := by
  rw [movingCollar_two n cutoff hd]
  simpa only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] using
    (abs_add_le (2 * movingGatedBracket n h (movingCompactWeight n cutoff) (movingCollarWeight n cutoff))
      (movingGatedBracket n h (movingCollarWeight n cutoff) (movingCollarWeight n cutoff)))

end
end SuperPolyChar2.Part63
