import SuperPolyChar2.Part54CStripMainIdentity
import SuperPolyChar2.Part54CStripModelMain

/-! # Assemble the exact binary zero-mode main and its profile estimate -/
namespace SuperPolyChar2.Part54CStripConcreteMain
open Polynomial Finset Filter
open Char2Chowla.Part27a1
open Part54CStripBinaryBox Part54CStripAdmissible Part54CStripModelMain
open Part54CBernoulliPolynomial Part55SwitchProfile Part55ChenThreshold
open scoped Classical BigOperators
set_option maxHeartbeats 1200000

noncomputable abbrev weightedZeroMode := Part54CStripMainIdentity.weightedZeroMode

private theorem means_agree (n : ℕ) :
    Part54CStripMainIdentity.jointMean shift n = jointMean shift n := by
  unfold Part54CStripMainIdentity.jointMean jointMean
  apply sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ])
  intro a _
  apply sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ])
  intro b _
  apply sum_congr (Finset.ext fun _ => by simp only [Finset.mem_univ])
  intro c _
  rfl

theorem weighted_zero_mode_eq (n : ℕ) (hn : 100≤n) :
    weightedZeroMode n = (2:ℝ)^(n-4) * jointMean shift n := by
  rw [←means_agree]
  exact Part54CStripMainIdentity.weighted_zero_mode_eq n hn

theorem weighted_zero_mode_upper :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ n : ℕ in atTop, weightedZeroMode n ≤ C*(qK F:ℝ)^n/(n:ℝ)^3 := by
  have cap : ∀ᶠ n : ℕ in atTop, ∀ p∈majorPlaces shift n, residueRecip p≤1/4 :=
    Eventually.of_forall (fun _ _ hp => (major_residue_quarter hp).2)
  have deg : ∀ᶠ n : ℕ in atTop, shift.natDegree<zDegree n := by
    filter_upwards [eventually_ge_atTop (100:ℕ)] with n hn
    rw [shift_natDegree]
    unfold zDegree
    omega
  obtain ⟨C,C0,HC⟩ := joint_mean_upper shift shift_monic.ne_zero shift_admissible cap deg
  refine ⟨C,C0,?_⟩
  filter_upwards [HC,eventually_ge_atTop (100:ℕ)] with n H hn
  rw [weighted_zero_mode_eq n hn]
  calc
    _ ≤ (2:ℝ)^(n-4) * (C/(n:ℝ)^3) := mul_le_mul_of_nonneg_left H (by positivity)
    _ ≤ (2:ℝ)^n * (C/(n:ℝ)^3) := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by positivity)
    _ = _ := by
      have q : (qK F:ℝ) = 2 := by norm_num [qK]
      rw [q]
      ring

end SuperPolyChar2.Part54CStripConcreteMain
#print axioms SuperPolyChar2.Part54CStripConcreteMain.weighted_zero_mode_eq
#print axioms SuperPolyChar2.Part54CStripConcreteMain.weighted_zero_mode_upper
