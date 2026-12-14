import SuperPolyChar2.Part63S94CompactBridge

/-! S94: the smooth cofactor pair is bounded by the original compact
absolute cell sum. This is exact weight arithmetic, not the LA/Brun bound
on that cell sum. -/

namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1
open scoped Classical
noncomputable section

variable {K ι : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

theorem movingGatedBracket_linear_left (n : ℕ) (h : K[X]) (S : Finset ι)
    (w : ι → ℝ) (A : ι → K[X] → ℝ) (B : K[X] → ℝ) :
    movingGatedBracket n h (fun f => ∑ i ∈ S, w i * A i f) B =
      ∑ i ∈ S, w i * movingGatedBracket n h (A i) B := by
  unfold movingGatedBracket
  calc
    _ = ∑ f : MonicDegK K n, ∑ i ∈ S, w i *
        (if IsCoprime h f.val then A i f.val * B (f.val+h) else 0) := by
      apply sum_congr rfl
      intro f _
      by_cases hh : IsCoprime h f.val
      · simp only [hh, ite_true, sum_mul]
        apply sum_congr rfl
        intro i _
        ring
      · simp [hh]
    _ = _ := by rw [sum_comm]; simp only [mul_sum]

theorem movingGatedBracket_linear_right [CharP K 2] (n : ℕ) {h : K[X]}
    (hd : h.degree < n) (S : Finset ι) (w : ι → ℝ)
    (A : K[X] → ℝ) (B : ι → K[X] → ℝ) :
    movingGatedBracket n h A (fun f => ∑ i ∈ S, w i * B i f) =
      ∑ i ∈ S, w i * movingGatedBracket n h A (B i) := by
  rw [movingGatedBracket_comm hd A, movingGatedBracket_linear_left]
  apply sum_congr rfl
  intro i _
  rw [movingGatedBracket_comm hd (B i) A]

def moveCofactorCell (n : ℕ) (h : K[X]) (d e : ℕ) : ℝ :=
  movingGatedBracket n h (movingMuRow (n-d)) (movingMuRow (n-e))

theorem s94_cofactor_cells_expansion [CharP K 2] (n : ℕ) {h : K[X]}
    (hd : h.degree < n) (w : ℕ → ℝ) :
    movingGatedBracket n h (movingSmoothCofactor n w) (movingSmoothCofactor n w) =
      ∑ d ∈ range (n+1), ∑ e ∈ range (n+1), w d * w e * moveCofactorCell n h d e := by
  unfold movingSmoothCofactor moveCofactorCell
  rw [movingGatedBracket_linear_left]
  apply sum_congr rfl
  intro d _
  rw [movingGatedBracket_linear_right n hd]
  simp only [mul_sum, mul_assoc]

theorem s94_smooth_cofactor_domination [CharP K 2] (x : ℝ) (n : ℕ) {h : K[X]}
    (hd : h.degree < n) :
    |movingGatedBracket n h (movingSmoothCofactor n (s86SmoothDegreeWeight x n))
      (movingSmoothCofactor n (s86SmoothDegreeWeight x n))| ≤
      ((n:ℝ)/2)^2 * ∑ d ∈ range (n+1), ∑ e ∈ range (n+1), |moveCofactorCell n h d e| := by
  let w := s86SmoothDegreeWeight x n
  rw [s94_cofactor_cells_expansion n hd]
  change |∑ d ∈ range (n+1), ∑ e ∈ range (n+1), w d * w e * moveCofactorCell n h d e| ≤ _
  calc
    _ ≤ ∑ d ∈ range (n+1), |∑ e ∈ range (n+1), w d * w e * moveCofactorCell n h d e| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ range (n+1), ∑ e ∈ range (n+1), |w d * w e * moveCofactorCell n h d e| :=
      sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ d ∈ range (n+1), ∑ e ∈ range (n+1), ((n:ℝ)/2)^2 * |moveCofactorCell n h d e| := by
      apply sum_le_sum
      intro d _
      apply sum_le_sum
      intro e _
      have hd0 : 0 ≤ w d := s94_smooth_weight_nonneg x n d
      have he0 : 0 ≤ w e := s94_smooth_weight_nonneg x n e
      have hp : w d * w e ≤ ((n:ℝ)/2)^2 := by
        rw [pow_two]
        exact mul_le_mul (s94_smooth_weight_le_half x n d) (s94_smooth_weight_le_half x n e)
          he0 (by positivity)
      rw [abs_mul, abs_of_nonneg (mul_nonneg hd0 he0)]
      exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
    _ = _ := by simp only [mul_sum]

end
end SuperPolyChar2.Part63