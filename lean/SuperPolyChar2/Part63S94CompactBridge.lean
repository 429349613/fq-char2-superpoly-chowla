import SuperPolyChar2.Part63S86SmoothCompactSplit
import SuperPolyChar2.Part63S94SmoothVariation

/-! S94 exact compact channel splitting. The actual smooth remainder is
used only on monic polynomials of the right degree. The signed cofactor
correlation is not estimated by this identity. -/

namespace SuperPolyChar2.Part63

open Polynomial Finset Part46f Part46h1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem s94_smooth_cross_channel {n : ℕ} (hn : 0 < n) {h : K[X]}
    (hd : h.degree < n) (w : ℕ → ℝ) :
    movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothCofactor n w) =
      movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothCollar n w) -
      movingGatedBracket n h (movingSmoothDivisor n w) movingLambda +
      movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothDivisor n w) := by
  unfold movingGatedBracket
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  by_cases hu : IsCoprime h f.val
  · have hg : f.val+h ∈ monics K n :=
      mem_monic_layer.mpr ((monicMovingShift hd) f).property
    have H := movingSmoothWeight_complement hn hg w
    rw [movingSmoothWeight_eq_sub] at H
    simp only [hu, ite_true]
    rw [H]
    ring
  · simp [hu]

theorem s94_smooth_compact_channels (x : ℝ) {n : ℕ} (hn : 0 < n) {h : K[X]}
    (hd : h.degree < n) :
    let w := s86SmoothDegreeWeight x n
    s86MovingCompact x n h =
      2 * movingGatedBracket n h (movingSmoothDivisor n w) movingLambda -
      movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothDivisor n w) -
      2 * movingGatedBracket n h (movingSmoothDivisor n w) (movingSmoothCollar n w) +
      movingGatedBracket n h (movingSmoothCofactor n w) (movingSmoothCofactor n w) := by
  dsimp only
  rw [s86MovingCompact_three x n hd,
    s94_smooth_cross_channel hn hd (s86SmoothDegreeWeight x n)]
  ring

end
end SuperPolyChar2.Part63