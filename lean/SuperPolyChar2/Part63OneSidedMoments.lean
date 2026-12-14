import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! A fiber bound and a one-sided Cesàro argument are enough for the
real-part power-sum route. These statements do not assert a curve-count
bound or a Hayes spectral bound. -/
namespace SuperPolyChar2.Part63
open Finset Filter
open scoped Topology
noncomputable section

theorem fiber_weighted_upper {X : Type*} [Fintype X]
    (w B : X → ℝ) (b m N : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hB : ∀ x, B x ≤ b) (hb : 0 ≤ b)
    (hwSum : ∑ x, w x ≤ m) (hBsum : N ≤ ∑ x, B x) :
    (∑ x, w x * B x) - (∑ x, B x) ≤ m*b-N := by
  have hterm : ∑ x, w x * B x ≤ m*b := calc
    _ ≤ ∑ x, w x*b := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hB x) (hw x)
    _ = (∑ x,w x)*b := by rw [sum_mul]
    _ ≤ m*b := mul_le_mul_of_nonneg_right hwSum hb
  exact sub_le_sub hterm hBsum

def seqAvg (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ range n, g i

theorem seqAvg_mono {g h : ℕ → ℝ} (hle : ∀ i, g i ≤ h i) (n : ℕ) :
    seqAvg g n ≤ seqAvg h n := by
  unfold seqAvg
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hle i) (by positivity)

theorem seqAvg_mul (c : ℝ) (g : ℕ → ℝ) (n : ℕ) :
    seqAvg (fun j => c*g j) n = c*seqAvg g n := by
  simp only [seqAvg, ← mul_sum]
  ring

theorem seqAvg_add (g h : ℕ → ℝ) (n : ℕ) :
    seqAvg (fun j => g j + h j) n = seqAvg g n + seqAvg h n := by
  simp only [seqAvg, sum_add_distrib, mul_add]

theorem seqAvg_sub (g h : ℕ → ℝ) (n : ℕ) :
    seqAvg (fun j => g j - h j) n = seqAvg g n - seqAvg h n := by
  simp only [seqAvg, sum_sub_distrib, mul_sub]

/-- A bounded real sequence with nonnegative limiting first moment and a
positive limiting second moment cannot be upper-dominated by a nonnegative
sequence of Cesàro mean zero. This rules out supercritical finite spectral
radii once their first and second Cesàro moments have been computed. -/
theorem no_positive_square_mean_of_one_sided {u v : ℕ → ℝ} {C a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b)
    (habs : ∀ j, |u j| ≤ C) (hv0 : ∀ j, 0 ≤ v j) (hle : ∀ j, u j ≤ v j)
    (hu : Tendsto (seqAvg u) atTop (𝓝 a))
    (hv : Tendsto (seqAvg v) atTop (𝓝 0))
    (hu2 : Tendsto (seqAvg (fun j => (u j)^2)) atTop (𝓝 b)) : False := by
  have ha0 : a = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' hu hv (seqAvg_mono hle)) ha
  rw [ha0] at hu
  have habs0 : Tendsto (seqAvg (fun j => |u j|)) atTop (𝓝 0) := by
    apply squeeze_zero
    · intro n
      unfold seqAvg
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (sum_nonneg fun i _ => abs_nonneg (u i))
    · intro n
      have hh : seqAvg (fun j => |u j|) n ≤ seqAvg (fun j => 2*v j-u j) n :=
        seqAvg_mono (fun j => by
          by_cases huj : 0 ≤ u j
          · rw [abs_of_nonneg huj]
            linarith only [hle j]
          · rw [abs_of_neg (lt_of_not_ge huj)]
            linarith only [hv0 j]) n
      simpa only [seqAvg_sub, seqAvg_mul] using hh
    · simpa using (hv.const_mul (2:ℝ)).sub hu
  have h2upper (n : ℕ) : seqAvg (fun j => (u j)^2) n ≤ C*seqAvg (fun j => |u j|) n := by
    rw [← seqAvg_mul]
    apply seqAvg_mono
    intro j
    rw [← sq_abs, pow_two]
    exact mul_le_mul_of_nonneg_right (habs j) (abs_nonneg _)
  have hb0 : b ≤ 0 := le_of_tendsto_of_tendsto' hu2
    (by simpa using habs0.const_mul C) h2upper
  exact (not_lt_of_ge hb0) hb

end
end SuperPolyChar2.Part63
