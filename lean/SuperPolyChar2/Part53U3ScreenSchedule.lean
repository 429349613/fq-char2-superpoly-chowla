import SuperPolyChar2.Part53UniversalScreen
import SuperPolyChar2.Part53LogScheduleAsymptotic
import SuperPolyChar2.Part53U3MovingMain
import SuperPolyChar2.Part53ActualRayPhase
import SuperPolyChar2.Part53U3PrincipalGlue

/-! # Simultaneous binary screen and slow moving-box schedule -/
namespace SuperPolyChar2.Part53U3ScreenSchedule
open Polynomial Filter Finset
open Part53RaySeries Part53HayesBinary Part53UniversalScreen Part53U3MovingMain
open Part53ArithmeticBoxes Part53BoxParseval Part53MixedActualAssembly
open Part53FixedRoughBinPrime Part53RoughU3Constants
open scoped Classical Topology
noncomputable section

abbrev F := ZMod 2
abbrev screen (w : ℕ) : F[X] := W F w

local instance screenResidue (w : ℕ) : Fintype (AdjoinRoot (screen w)) :=
  Part46l4.residueFintype (W_monic F w)

local instance screenRay (w : ℕ) : Fintype (Ray (screen w) w) := by
  letI : Fintype (Part53HayesActualMass.U w) :=
    Fintype.ofEquiv (Digits w) (Part53HayesCoordinates.fullBinaryDigits w).symm
  infer_instance

local instance screenChars (w : ℕ) : Fintype (MulChar (Ray (screen w) w) ℂ) :=
  Fintype.ofFinite _

def boxWeight (w : ℕ) : ℝ := (2:ℝ)^((screen w).natDegree+w)

abbrev screenTotalError (w n : ℕ) : ℝ :=
  totalError screen boxWeight w n

theorem log_diverges : Tendsto (Nat.log 2) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (2^b)] with n hn
  exact Nat.le_log_of_pow_le (by decide) hn

/-- A canonical slow-box existence theorem. The double-log cap is an
upper bound, not an assertion that the selected diagonal has this order. -/
theorem exists_screen_schedule :
    ∃ w : ℕ → ℕ, Monotone w ∧ (∀ n, w n≤n) ∧ Tendsto w atTop atTop ∧
      (∀ᶠ n in atTop, (screen (w n)).natDegree+w n≤n ∧ w n<n ∧
        w n≤Nat.log 2 (Nat.log 2 n)) ∧
      Tendsto (fun n => screenTotalError (w n) n) atTop (𝓝 0) := by
  let cap (n : ℕ) := Nat.log 2 (Nat.log 2 n)
  have hc : Tendsto cap atTop atTop := log_diverges.comp log_diverges
  obtain ⟨v,vm,vl,vg,ve⟩ := actual_moving_box_main screen (W_monic F) cap hc boxWeight
    (fun k n => k<n) (fun k => eventually_gt_atTop k)
  let w (n : ℕ) := min (v n) n
  have eq : v =ᶠ[atTop] w := by
    filter_upwards [vg] with n hn
    change v n = min (v n) n
    exact (min_eq_left (by omega : v n≤n)).symm
  refine ⟨w, (fun a b h => min_le_min (vm h) h), (fun n => min_le_right _ _),
    vl.congr' eq, ?_, ve.congr' ?_⟩
  · filter_upwards [vg,eq] with n hg e
    change v n = w n at e
    rw [←e]
    exact ⟨hg.1,hg.2.2,hg.2.1⟩
  · exact eq.mono (fun n hn => congrArg (fun j => totalError screen boxWeight j n) hn)

def screenMultiplier (w : ℕ) (h : F[X]) : ℝ :=
  Part53ArithmeticBoxDensity.multiplier w (AdjoinRoot.mk (screen w) h)

theorem principal_error_le {n w : ℕ} (wn : w≤n) (size : (screen w).natDegree+w≤n)
    (x : Digits n) (s : Population) :
    |(n:ℝ)^2 * average (boxMap (screen w) wn).ker
       (correlation (primeProfile n) (roughProfile s n)) x -
       screenMultiplier w (tail x)*(psgn s+Real.log 2)| ≤
    screenTotalError w n := by
  rw [screenMultiplier,Part53U3PrincipalGlue.scaled_box_error_eq (W_monic F w) size wn x s,abs_mul,
    abs_of_nonneg (by positivity : 0≤(2:ℝ)^((screen w).natDegree+w))]
  exact uniform_box_error_le screen boxWeight w n (by unfold boxWeight; positivity)
    (boxMap (screen w) wn x) s

theorem passed_eq (n w : ℕ) (wn : w<n) :
    Part53MovingSingularBridge.passed n w = primesUpTo (K:=F) w := by
  ext P
  simp only [Part53MovingSingularBridge.passed,Part53MovingSingularBridge.full,mem_filter,
    mem_primesUpTo]
  constructor
  · rintro ⟨⟨hm,hi,_⟩,dw⟩
    exact ⟨hm,hi,dw⟩
  · rintro ⟨hm,hi,dw⟩
    exact ⟨⟨hm,hi,by omega⟩,dw⟩

private theorem screen_transport {P Q : F[X]} (e : P=Q)
    [i : Fintype (AdjoinRoot P)] [j : Fintype (AdjoinRoot Q)]
    (w : ℕ) (h : F[X]) :
    Part53ArithmeticBoxDensity.multiplier w (AdjoinRoot.mk P h) =
      Part53ArithmeticBoxDensity.multiplier w (AdjoinRoot.mk Q h) := by
  subst Q
  cases (Subsingleton.elim i j)
  rfl

theorem screenMultiplier_eq_passed (n w : ℕ) (wn : w<n) (h : F[X]) :
    screenMultiplier w h =
      Part53MovingSingularBridge.actualMultiplier (Part53MovingSingularBridge.passed n w)
        (fun _ => w) (Part53MovingSingularBridge.passed_monic n w) w h := by
  unfold screenMultiplier Part53MovingSingularBridge.actualMultiplier
  let S := Part53MovingSingularBridge.passed n w
  let P := Part53MovingSingularBridge.screen S (fun _ => w)
  have e : screen w=P := by
    unfold screen W P Part53MovingSingularBridge.screen S
    rw [←passed_eq n w wn,
      Finset.prod_subtype (Part53MovingSingularBridge.passed n w) (fun (_ : F[X]) => Iff.rfl)]
  exact @screen_transport _ _ e (screenResidue w)
    (Part46l4.residueFintype (Part53MovingSingularBridge.screen_monic S
      (fun _ => w) (Part53MovingSingularBridge.passed_monic n w))) w h

theorem screenMultiplier_lower {n w : ℕ} (wn : w<n) {h : F[X]}
    (ha : (X*(X+1):F[X]) ∣ h) :
    (1:ℝ)/9 ≤ screenMultiplier w h := by
  rw [screenMultiplier_eq_passed n w wn]
  exact Part53MovingSingularBridge.actualMultiplier_admissible_lower _ _
    (Part53MovingSingularBridge.passed_monic n w)
    (Part53MovingSingularBridge.passed_irreducible n w) w ha

end
end SuperPolyChar2.Part53U3ScreenSchedule
#print axioms SuperPolyChar2.Part53U3ScreenSchedule.exists_screen_schedule

#print axioms SuperPolyChar2.Part53U3ScreenSchedule.principal_error_le
#print axioms SuperPolyChar2.Part53U3ScreenSchedule.screenMultiplier_lower
