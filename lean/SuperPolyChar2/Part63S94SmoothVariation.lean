import SuperPolyChar2.Part63S86SmoothMovingEndpoint

/-! S94: exact variation of the actual smooth degree weight used in the
moving-target endpoint. The weight in Lean is n times the paper weight. -/

namespace SuperPolyChar2.Part63

open Finset
open scoped Classical
noncomputable section

theorem s94_smooth_degree_antitone {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Antitone (s86SmoothDegreeWeight x n) := by
  intro d e hde
  have hde' : (d:ℝ) ≤ e := by exact_mod_cast hde
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hq : (d:ℝ)/(n:ℝ) ≤ (e:ℝ)/(n:ℝ) := div_le_div_of_nonneg_right hde' hn
  have hd : (1/2 - (e:ℝ)/n)*x - 1 ≤ (1/2 - (d:ℝ)/n)*x - 1 :=
    sub_le_sub_right (mul_le_mul_of_nonneg_right (sub_le_sub_left hq _) hx) _
  unfold s86SmoothDegreeWeight halfWeight
  exact mul_le_mul
    (max_le_max le_rfl (sub_le_sub_left hde' _))
    (Real.smoothTransition.monotone hd)
    (Real.smoothTransition.nonneg _)
    (le_max_left _ _)

theorem s94_smooth_degree_diff_nonneg {x : ℝ} (hx : 0 ≤ x) (n d : ℕ) :
    0 ≤ s86SmoothDegreeWeight x n d - s86SmoothDegreeWeight x n (d+1) :=
  sub_nonneg.mpr (s94_smooth_degree_antitone hx n (Nat.le_succ d))

theorem s94_smooth_degree_linear_diff {x : ℝ} (hx : 0 ≤ x) {n d : ℕ}
    (hdeg : 2*(d+1) ≤ n) (hfar : 2 ≤ (1/2 - ((d+1 : ℕ):ℝ)/n)*x) :
    s86SmoothDegreeWeight x n d - s86SmoothDegreeWeight x n (d+1) = 1 := by
  have hstep : (d:ℝ) ≤ ((d+1 : ℕ):ℝ) := by exact_mod_cast Nat.le_succ d
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hfar' : 2 ≤ (1/2 - (d:ℝ)/n)*x :=
    hfar.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (div_le_div_of_nonneg_right hstep hn) _) hx)
  have hdeg' : 2*(((d+1 : ℕ):ℝ)) ≤ (n:ℝ) := by exact_mod_cast hdeg
  rw [s86SmoothDegreeWeight_eq_half_of_far x n d hfar',
    s86SmoothDegreeWeight_eq_half_of_far x n (d+1) hfar, halfWeight, halfWeight]
  rw [max_eq_right (by linarith only [hstep, hdeg']),
    max_eq_right (by linarith only [hdeg'])]
  push_cast
  ring

theorem s94_smooth_weight_nonneg (x : ℝ) (n d : ℕ) :
    0 ≤ s86SmoothDegreeWeight x n d := by
  unfold s86SmoothDegreeWeight halfWeight
  exact mul_nonneg (le_max_left _ _) (Real.smoothTransition.nonneg _)

theorem s94_smooth_weight_le_half (x : ℝ) (n d : ℕ) :
    s86SmoothDegreeWeight x n d ≤ (n:ℝ)/2 := by
  unfold s86SmoothDegreeWeight halfWeight
  calc
    _ ≤ max 0 ((n:ℝ)/2-d) :=
      mul_le_of_le_one_right (le_max_left _ _) (Real.smoothTransition.le_one _)
    _ ≤ _ := max_le (by positivity) (sub_le_self _ (Nat.cast_nonneg d))

private theorem s94_sum_range_diff (f : ℕ → ℝ) (m : ℕ) :
    (∑ d ∈ range m, (f d - f (d+1))) = f 0 - f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    ring

/-- The exact telescoping variation avoids any loss depending on the
cutoff steepness. -/
theorem s94_smooth_degree_total_variation {x : ℝ} (hx : 4 ≤ x) (n : ℕ) :
    (∑ d ∈ range n, |s86SmoothDegreeWeight x n d - s86SmoothDegreeWeight x n (d+1)|) =
      (n:ℝ)/2 := by
  have hx0 : 0 ≤ x := by linarith only [hx]
  simp_rw [abs_of_nonneg (s94_smooth_degree_diff_nonneg hx0 n _)]
  rw [s94_sum_range_diff, s86SmoothDegreeWeight_eq_half_of_far x n 0 (by
    simp only [Nat.cast_zero, zero_div, sub_zero]
    linarith only [hx])]
  have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hzero : s86SmoothDegreeWeight x n n = 0 := by
    unfold s86SmoothDegreeWeight halfWeight
    rw [max_eq_left (by linarith only [hn0]), zero_mul]
  rw [hzero, sub_zero, halfWeight, Nat.cast_zero, sub_zero, max_eq_right (by positivity)]

/-- Canonical S94 choice t₀=floor(n/2500) yields this margin in the
outer-shell splice; the common corner bound remains the S85 version. -/
theorem s94_smooth_outer_shell_margin {δ : ℝ} (hδ : δ < 1/20000) :
    (1:ℝ)/2 + 2*δ + 4993/10000 + 1/2500 < 4999/5000 := by
  linarith only [hδ]

end
end SuperPolyChar2.Part63