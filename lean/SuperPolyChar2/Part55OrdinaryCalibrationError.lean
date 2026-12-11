import SuperPolyChar2.Part55OrdinaryCalibrationRate
import SuperPolyChar2.Part55OrdinaryCalibrationSieve

/-! # Vanishing normalized discrepancy for actual weighted calibration rows -/
namespace SuperPolyChar2.Part55OrdinaryCalibrationError
open Filter Finset Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part55OrdinaryCalibrationSieve Part55OrdinaryCalibrationRate
open Part55UniversalMertens Part55SwitchProfile Part53GeneralPooledLimit
open scoped Topology Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def remainder (T : ℕ → Finset K[X]) (w : ℕ → K[X] → ℂ) (c : ℂ) (n : ℕ) : ℂ :=
  (∑ F∈monics K n, weightedDivisor (T n) (w n) F*(1+c*(lambdaK F:ℂ))) -
    (∑ D∈T n, w n D*(qK K:ℂ)^(n-D.natDegree))

theorem weighted_relative_tendsto
    {δ u : ℝ} (δ0 : 0<δ) (δ1 : δ≤1) (up : 0<u)
    (T : ℕ → Finset K[X]) (w : ℕ → K[X] → ℂ) {c : ℂ} (hc : ‖c‖≤1)
    (hT : ∀ᶠ n in atTop, ∀ D ∈ T n, D.Monic ∧ D.natDegree≤level δ n ∧ ‖w n D‖≤1) :
    Tendsto (fun n => ‖remainder T w c n‖/
      ((qK K:ℝ)^n*universalMertensProduct K (strictCut u n))) atTop (𝓝 0) := by
  have q0 : (0:ℝ)<qK K := by exact_mod_cast (Fintype.card_pos (α:=K))
  apply squeeze_zero' (Eventually.of_forall (fun n => div_nonneg (norm_nonneg _) <|
    mul_nonneg (pow_nonneg q0.le _) (universal_positive (K:=K) _).le)) _
    (normalized_remainder_tendsto K δ0 δ1 up)
  filter_upwards [hT] with n hn
  exact div_le_div_of_nonneg_right
    (weighted_monic_calibration n (level δ n) (level_le δ δ0.le n) (T n) (w n) c hn hc)
    (mul_nonneg (pow_nonneg q0.le _) (universal_positive (K:=K) _).le)

end
end SuperPolyChar2.Part55OrdinaryCalibrationError
#print axioms SuperPolyChar2.Part55OrdinaryCalibrationError.weighted_relative_tendsto

