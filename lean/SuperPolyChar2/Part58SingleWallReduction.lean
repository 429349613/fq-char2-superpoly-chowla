import SuperPolyChar2.Part58WallBridge
import SuperPolyChar2.Part58WallQuad
import SuperPolyChar2.Part58CRTPair
import SuperPolyChar2.Part58MixedIdentification

/-! # Part 58: fixed-shift twins from a single strict moving-divisor inequality

Over F₂[T] with h = T²+T and L = floor(9n/20), the first three
correlations have main term S 2^n. The lower triangle of the fourth
correlation is negligible. No sign estimate above the line is assumed
until the last theorem.
-/
namespace SuperPolyChar2.Part58
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part36b1b Part46f Part46h1 Part53AdditiveVaughanArithmetic
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 800000

open Part58CRT Part58Euler Part58MixedIdentification

theorem below_wall_limits :
    Tendsto (fun n : ℕ => bracket n (U n) Lambda / (2:ℝ)^n) atTop (𝓝 S) ∧
    Tendsto (fun n : ℕ => bracket n Lambda (U n) / (2:ℝ)^n) atTop (𝓝 S) ∧
    Tendsto (fun n : ℕ => bracket n (U n) (U n) / (2:ℝ)^n) atTop (𝓝 S) ∧
    Tendsto (fun n : ℕ => Tle n / (2:ℝ)^n) atTop (𝓝 0) :=
  ⟨mixed_main mixed_identification, mixed_flip_main mixed_identification,
    UU_main pair_euler, Tle_small pair_euler⟩

theorem normalized_remainder :
    Tendsto (fun n : ℕ => (bracket n Lambda Lambda - Tgt n) / (2:ℝ)^n) atTop (𝓝 S) :=
  normalized_remainder_of_euler mixed_identification pair_euler

/-- The actual ordered prime-pair count, without prime powers. -/
theorem twins_minus_wall :
    Tendsto (fun n : ℕ => ((n:ℝ)^2 * (twins n).card - quadrupleWall n) / (2:ℝ)^n)
      atTop (𝓝 S) := by
  have H := normalized_remainder.sub power_error_tendsto
  rw [sub_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (2:ℕ)] with n hn
  rw [Tgt_eq_quadrupleWall hn]
  ring

/-- The only analytic premise is on the strict part of the true four-factor sum.
The lower limit is taken in the extended reals to avoid any boundedness convention.
This theorem does not assert the premise. -/
theorem Part58SingleWallReduction
    (wall : ((-S:ℝ) : EReal) <
      liminf (fun n : ℕ => ((quadrupleWall n / (2:ℝ)^n : ℝ) : EReal)) atTop) :
    ∀ᶠ n : ℕ in atTop, ∃ P : R, P.Monic ∧ P.natDegree = n ∧
      Irreducible P ∧ Irreducible (P+(X^2+X)) := by
  apply twins_of_remainder normalized_remainder
  have e : (fun n : ℕ => ((Tgt n / (2:ℝ)^n : ℝ) : EReal)) =ᶠ[atTop]
      (fun n : ℕ => ((quadrupleWall n / (2:ℝ)^n : ℝ) : EReal)) := by
    filter_upwards [eventually_gt_atTop (2:ℕ)] with n hn
    rw [Tgt_eq_quadrupleWall hn]
  unfold SingleWall
  rwa [liminf_congr e]

end
end SuperPolyChar2.Part58
#print axioms SuperPolyChar2.Part58.below_wall_limits
#print axioms SuperPolyChar2.Part58.normalized_remainder
#print axioms SuperPolyChar2.Part58.twins_minus_wall
#print axioms SuperPolyChar2.Part58.Part58SingleWallReduction
