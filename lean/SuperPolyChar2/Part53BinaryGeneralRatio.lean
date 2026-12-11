import SuperPolyChar2.Part53GeneralAdmissibleRatio
import SuperPolyChar2.Part53GeneralFullVariance
import SuperPolyChar2.Part53U3ScreenSchedule

/-! # Actual binary almost-all strict fixed-u rough-class parity ratios -/
namespace SuperPolyChar2.Part53BinaryGeneralRatio
open Polynomial Finset Filter
open Part53GeneralAdmissibleRatio Part53GeneralBoxNormalization Part53DickmanBuchstab
open Part53ArithmeticBoxes Part53HayesBinary Part53RaySeries Part53TwinNormalizationTransfer
open Part53AdmissibleU3Ratio (maskedRatioFailures)
open Part53FixedRoughBinPrime (Population)
open Part53U3ScreenSchedule (screen log_diverges screenMultiplier screenMultiplier_lower)
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

abbrev F := ZMod 2

local instance screenResidue (w : ℕ) : Fintype (AdjoinRoot (screen w)) :=
  Part46l4.residueFintype (Part53UniversalScreen.W_monic F w)

local instance screenRay (w : ℕ) : Fintype (Ray (screen w) w) := by
  letI : Fintype (Part53HayesActualMass.U w) :=
    Fintype.ofEquiv (Digits w) (Part53HayesCoordinates.fullBinaryDigits w).symm
  infer_instance

local instance screenChars (w : ℕ) : Fintype (MulChar (Ray (screen w) w) ℂ) :=
  Fintype.ofFinite _

private theorem variance_of_eventual_height (u : ℝ) (hu : 1<u) (h : ℕ → ℕ)
    (lim : Tendsto h atTop atTop) (fit : ∀ᶠ n in atTop,h n≤n) (s : Population) :
    Tendsto (offboxVariance screen h u s) atTop (𝓝 0) := by
  let v (n : ℕ) := min (h n) n
  have fitv (n : ℕ) : v n≤n := min_le_right _ _
  have ev : h =ᶠ[atTop] v := fit.mono (fun n hn => (min_eq_left hn).symm)
  have hv := lim.congr' ev
  have T := Part53GeneralFullVariance.actual_binary_offbox_variance_at hu v fitv hv s
  apply T.congr'
  filter_upwards [fit, ev] with n hn eq
  change h n = v n at eq
  rw [offboxVariance_eq screen h u s hn]
  revert hn
  rw [eq]
  intro _
  rfl

/-- An unconditional actual ratio limit on the admissible binary shifts,
for either signed rough-layer weight and every fixed real u>1. -/
theorem actual_binary_strict_ratio (s : Population) (hs : s ≠ .rough)
    {u ε : ℝ} (hu : 1<u) (ep : 0<ε) :
    Tendsto (maskedRatioFailures (fun n x => shiftedProfile u s n (tail x))
      (fun n x => shiftedProfile u .rough n (tail x))
      (-dickman (u-1)/(u*buchstab u)) ε) atTop (𝓝 0) := by
  let cap (n : ℕ) := Nat.log 2 (Nat.log 2 n)
  have hcap : Tendsto cap atTop atTop := log_diverges.comp log_diverges
  apply ratio_from_general_variance screen (Part53UniversalScreen.W_monic F)
    s hs hu (by norm_num : 0<(1:ℝ)/9) ep cap hcap
    (fun _ _ => True) (fun _ => Eventually.of_forall (fun _ => trivial))
  · intro h _
    apply Eventually.of_forall
    intro n x hx
    change (1:ℝ)/9 ≤ screenMultiplier (h n) (tail x)
    exact screenMultiplier_lower (Nat.lt_succ_self (h n)) ((mem_filter.mp hx).2)
  · intro h _ hl fit t
    exact variance_of_eventual_height u hu h hl (fit.mono (fun n hn => by omega)) t

theorem actual_binary_strict_mu_ratio {u ε : ℝ} (hu : 1<u) (ep : 0<ε) :
    Tendsto (maskedRatioFailures (fun n x => shiftedProfile u .moebius n (tail x))
      (fun n x => shiftedProfile u .rough n (tail x))
      (-dickman (u-1)/(u*buchstab u)) ε) atTop (𝓝 0) :=
  actual_binary_strict_ratio .moebius (by decide) hu ep

theorem actual_binary_strict_lambda_ratio {u ε : ℝ} (hu : 1<u) (ep : 0<ε) :
    Tendsto (maskedRatioFailures (fun n x => shiftedProfile u .liouville n (tail x))
      (fun n x => shiftedProfile u .rough n (tail x))
      (-dickman (u-1)/(u*buchstab u)) ε) atTop (𝓝 0) :=
  actual_binary_strict_ratio .liouville (by decide) hu ep

end
end SuperPolyChar2.Part53BinaryGeneralRatio

#print axioms SuperPolyChar2.Part53BinaryGeneralRatio.actual_binary_strict_mu_ratio
#print axioms SuperPolyChar2.Part53BinaryGeneralRatio.actual_binary_strict_lambda_ratio

