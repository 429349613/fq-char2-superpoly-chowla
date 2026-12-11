import SuperPolyChar2.Part55OrdinaryClassicalProfiles
import SuperPolyChar2.Part55UniversalMertens

/-! # Classical profile limits for arithmetic parity calibration -/
namespace SuperPolyChar2.Part55OrdinaryCalibrationLimit
open Filter
open Part53DickmanBuchstab Part53GeneralPooledLimit Part53GeneralRoughPopulation
open Part55UniversalMertens Part55SwitchProfile Char2Chowla.Part27a1
open scoped Topology
noncomputable section

variable (K : Type*) [Field K] [Fintype K] [CharP K 2]

def parityMass (u c : ℝ) (n : ℕ) : ℝ :=
  (total K .rough n (strictCut u n) + c*total K .liouville n (strictCut u n)) /
    ((qK K:ℝ)^n * universalMertensProduct K (strictCut u n))

theorem parityMass_tendsto {u : ℝ} (hu : 1 < u) (c : ℝ) :
    Tendsto (parityMass K u c) atTop
      (𝓝 (Real.exp Real.eulerMascheroniConstant *
        (buchstab u - c*dickman (u-1)/u))) := by
  have up : 0 < u := by linarith
  have Q := strictCut_ratio_tendsto up
  have M := (universal_mertens (K:=K)).comp (strictCut_tendsto up)
  have den := Q.mul M
  have ene : u*Real.exp (-Real.eulerMascheroniConstant) ≠ 0 := by positivity
  have R := strict_pooled_classical K .rough hu
  have L := (strict_pooled_classical K .liouville hu).const_mul c
  have T := (R.add L).div den ene
  simp only [classicalConstant] at T
  have N : (u * buchstab u + c * (-dickman (u - 1))) /
       (u * Real.exp (-Real.eulerMascheroniConstant)) =
      Real.exp Real.eulerMascheroniConstant * (buchstab u - c * dickman (u - 1) / u) := by
    rw [Real.exp_neg]
    field_simp [up.ne',(Real.exp_pos Real.eulerMascheroniConstant).ne']
    ring
  rw [N] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have zp : (0:ℝ)<strictCut u n := by
    exact_mod_cast (show 0 < strictCut u n by unfold strictCut; omega)
  have V := universal_positive (K:=K) (strictCut u n)
  have qp : (0:ℝ)<qK K := by exact_mod_cast (Fintype.card_pos (α:=K))
  dsimp [parityMass,Function.comp_def]
  field_simp [np.ne',zp.ne',V.ne',qp.ne']

end
end SuperPolyChar2.Part55OrdinaryCalibrationLimit

#print axioms SuperPolyChar2.Part55OrdinaryCalibrationLimit.parityMass_tendsto
