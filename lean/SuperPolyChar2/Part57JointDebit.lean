import SuperPolyChar2.Part54CActualTransitionEnd
import SuperPolyChar2.Part55ThresholdOrdinaryFinal

/-! # A joint one-sided criterion for binary twins at X² + X

The ordinary table error is kept with its sign. It is charged together with
the scheduled signed Buchstab sum, not bounded by total variation first.
The bound on this joint debit is an open hypothesis, not a consequence of
the transition estimate or of the ordinary main-term calibration.
-/

namespace SuperPolyChar2.Part57JointDebit

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part54CStripBinaryBox Part54CStripAdmissible Part54CScheduledTransition
open Part55ChenThreshold Part55ActualSwitched Part55SwitchProfile Part55UniversalMertens
open Part55OrdinaryActualTables Part55OrdinaryEndpoint Part55SwitchSieveAssembly
open scoped Classical Topology
noncomputable section

def model (n : ℕ) : ℝ :=
  ∑ m ∈ (actualTables shift n).support, (actualTables shift n).coeff m * primeModel n m

def weight (n : ℕ) : F[X] → ℝ :=
  chenWeight n (actualTables shift n).lower (actualTables shift n).upper

def scheduled (n : ℕ) : ℝ :=
  Part54CWeightedTransition.sieveSumReal (Part54CActualTransition.shiftedChen shift n)
    shift n (Part47f.roughCut n) (Part49c.topMark (qK F) shift.natDegree n)

def jointDebit (n : ℕ) : ℝ := model n - ordinary shift n (weight n) + scheduled n

theorem transition_eq (n : ℕ) :
    transitionError shift n = |signed shift n (weight n) - scheduled n| := rfl

/-- Exact remaining surplus after the fixed Part 55 conservatism. -/
theorem finite_debit_bound {s T M U L B W R : ℝ}
    (balance : U - L ≤ 2*T + W + R)
    (main : (ordinaryLower - tolerance/2)*s ≤ M)
    (sw : W ≤ (switchedUpper + tolerance)*s)
    (rep : R ≤ tolerance*s) :
    (569/10000000:ℝ)*s - (M - U + B) - |L-B| ≤ 2*T := by
  norm_num [ordinaryLower,fLower,middleUpper,switchedUpper,tolerance] at main sw rep
  linarith only [main,sw,rep,balance,le_abs_self (L-B)]

/-- A multiplicative scale comparison, adapted from the private scale
estimate of Part55ThresholdNoRepeat. No asymptotic input is assumed. -/
private theorem scale_compare :
    ∀ᶠ n : ℕ in atTop, (qK F:ℝ)^n ≤ 4*correctionBound shift*(n:ℝ)^2*scale shift n := by
  have mm := (universal_mertens (K:=F)).comp ordinary_tends
  have ep := Real.exp_pos (-Real.eulerMascheroniConstant)
  have cp : 0 < correctionBound shift := by unfold correctionBound; positivity
  filter_upwards [mm.eventually_const_le (show Real.exp (-Real.eulerMascheroniConstant)/2 <
      Real.exp (-Real.eulerMascheroniConstant) by linarith),eventually_ge_atTop 1] with n mn nn
  have zl : (zDegree n:ℝ) ≤ n := by
    exact_mod_cast (show zDegree n ≤ n by unfold zDegree; omega)
  have lower : Real.exp (-Real.eulerMascheroniConstant)/2 ≤
      (n:ℝ)*(correctionBound shift*localSieveProduct (zDegree n) shift) :=
    mn.trans ((mul_le_mul_of_nonneg_left
      (local_mertens_lower (zDegree n) shift shift_monic.ne_zero) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right zl (mul_nonneg cp.le (localSieveProduct_nonneg _ _))))
  have k := mul_le_mul_of_nonneg_left lower (Real.exp_pos Real.eulerMascheroniConstant).le
  rw [Real.exp_neg,←mul_div_assoc,mul_inv_cancel₀ (Real.exp_pos _).ne'] at k
  have qpow : (qK F:ℝ)^n ≤ 2*((n:ℝ)*(Iq F n:ℝ)) := by
    exact_mod_cast Iq_lower_bound (K:=F) nn
  calc
    _ ≤ 2*((n:ℝ)*(Iq F n:ℝ)) := qpow
    _ = 4*((n:ℝ)*(Iq F n:ℝ))*(1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left k (by positivity)
    _ = _ := by unfold scale; ring

theorem scale_eventually_pos : ∀ᶠ n in atTop, 0 < scale shift n := by
  filter_upwards [scale_compare] with n h
  have cp : 0 < correctionBound shift := by unfold correctionBound; positivity
  exact pos_of_mul_pos_right ((pow_pos (qK_cast_pos (K:=F)) n).trans_le h) (by positivity)

/-- The unconditional transition error is negligible on the actual
sieve scale, which is not definitionally the dyadic prime-pair scale. -/
theorem transition_small {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n in atTop, transitionError shift n ≤ ε * scale shift n := by
  have cp : 0 < correctionBound shift := by unfold correctionBound; positivity
  have h := Part54CActualTransitionEnd.actual_chen_transition.eventually_le_const
    (show (0:ℝ) < ε / (4*correctionBound shift) by positivity)
  filter_upwards [h,scale_compare,eventually_gt_atTop (0:ℕ)] with n hn hs np
  have qp := pow_pos (qK_cast_pos (K:=F)) n
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 by positivity)
  calc
    _ ≤ ε / (4*correctionBound shift) * (qK F:ℝ)^n := (div_le_iff₀ qp).mp hn
    _ ≤ ε / (4*correctionBound shift) * (4*correctionBound shift*(n:ℝ)^2*scale shift n) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by field_simp

private theorem model_lower :
    ∀ᶠ n in atTop, (ordinaryLower - tolerance/2)*scale shift n ≤ model n := by
  have profiles := Part55OrdinaryRIProfile.profile_limits shift shift_monic.ne_zero
  have mass := Part55OrdinaryMainAssembly.actualMainMass_of_profileLimits shift profiles
  have main := Part55OrdinaryBudget.eventually_ordinary_main shift (actualNorm shift)
    (actualNorm_nonneg shift) mass
  have quad := Part55ChenRemainingIntegrals.chen_analytic_endpoints_certified
  have lo : ordinaryLower ≤ normalizedf (level/z0)-middleModel normalizedF := by
    unfold ordinaryLower
    linarith only [quad.lowerF,quad.upperBand]
  filter_upwards [main,scale_eventually_pos] with n h hn
  have adj : ordinaryLower - tolerance/2 ≤
      normalizedf (level/z0)-middleModel normalizedF-tolerance/2 := by linarith only [lo]
  apply (mul_le_mul_of_nonneg_right adj hn.le).trans
  rw [show scale shift n=(Iq F n:ℝ)*actualNorm shift n by unfold scale actualNorm; ring]
  exact h

/-- This unconditional inequality keeps the full signed debit on the left.
The transition is little-oh. The switched side uses Part 55 at .49999,
but no ordinary .5207 discrepancy estimate is assumed. -/
theorem eventual_debit_bound :
    ∀ᶠ n in atTop, (569/10000000:ℝ)*scale shift n - jointDebit n -
      transitionError shift n ≤ 2*((Part55ConditionalTwin.twinLayer shift n).card:ℝ) := by
  have sw := actual_switched_budget shift shift_monic.ne_zero
  have rep := Part55ThresholdNoRepeat.repeat_band_eventually shift shift_monic.ne_zero
  have quad := Part55ChenRemainingIntegrals.chen_analytic_endpoints_certified
  filter_upwards [eventually_gt_atTop shift.natDegree,eventually_ge_atTop (100:ℕ),
    scale_eventually_pos,model_lower,sw,rep] with n nd nn sp m w r
  have rows := fun P (hp : P ∈ monicIrredFinsetK F n) =>
    actual_brackets shift nd (by unfold zDegree; omega) shift_admissible hp
  have hy : n < 3*yDegree n := by unfold yDegree; omega
  have bal := polynomial_balance shift nd hy (actualTables shift n).lower
    (actualTables shift n).upper (fun P hp => (rows P hp).1)
    (fun P hp p h => ((rows P hp).2 p h).1)
    (fun P hp hr p h => ((rows P hp).2 p h).2 hr)
  have sw' := w.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left quad.upperSwitch tolerance) sp.le)
  rw [transition_eq]
  exact finite_debit_bound (B:=scheduled n) bal m sw' r

/-- Any fixed upper budget with room for the indicated positive
coefficient suffices. The bound on the joint debit remains conditional. -/
theorem binary_twins_of_joint_debit {b c : ℝ} (cp : 0 < c)
    (room : b + 2*c < 569/10000000)
    (debit : ∀ᶠ n in atTop, jointDebit n ≤ b*scale shift n) :
    ∀ᶠ n in atTop, c*scale shift n ≤ ((Part55ConditionalTwin.twinLayer shift n).card:ℝ) ∧
      (Part55ConditionalTwin.twinLayer shift n).Nonempty := by
  have small := transition_small (sub_pos.mpr room)
  filter_upwards [eventual_debit_bound,debit,small,scale_eventually_pos] with n h d e sp
  have lower : c*scale shift n ≤ ((Part55ConditionalTwin.twinLayer shift n).card:ℝ) := by
    linarith only [h,d,e]
  refine ⟨lower,card_pos.mp ?_⟩
  exact_mod_cast (mul_pos cp sp).trans_le lower

theorem binary_twins_at_55ppm
    (debit : ∀ᶠ n in atTop, jointDebit n ≤ (55/1000000:ℝ)*scale shift n) :
    ∀ᶠ n in atTop, (9/20000000:ℝ)*scale shift n ≤
        ((Part55ConditionalTwin.twinLayer shift n).card:ℝ) ∧
      (Part55ConditionalTwin.twinLayer shift n).Nonempty :=
  binary_twins_of_joint_debit (by norm_num) (by norm_num) debit

/-- The two old arithmetic hypotheses imply this one-sided debit estimate.
The converse is not required: no absolute discrepancy estimate can be
inferred just by rearranging the scalar debit inequality. -/
theorem joint_debit_of_separate_budgets
    (ordinaryBV5207 : ∀ᶠ n in atTop,
      (∑ m ∈ (actualTables shift n).support,
        Part52PrimeDiscrepancy.discrepancy n m (-shift)) ≤ (tolerance/2)*scale shift n)
    (sameShiftSignedLiouville : ∀ᶠ n in atTop,
      signed shift n (weight n) ≤ tolerance*scale shift n) :
    ∀ᶠ n in atTop, jointDebit n ≤ (16/1000000:ℝ)*scale shift n := by
  have small := transition_small (show (0:ℝ) < 1/1000000 by norm_num)
  filter_upwards [ordinaryBV5207,sameShiftSignedLiouville,small,
    eventually_gt_atTop shift.natDegree,eventually_ge_atTop (100:ℕ)] with n ap sl e hn n100
  simp_rw [prime_discrepancy_eq] at ap
  have ordinaryError : |ordinary shift n (weight n) - model n| ≤
      (tolerance/2)*scale shift n :=
    ((actualTables shift n).ordinary_progression shift hn (actual_good shift n100)
      (primeModel n)).trans ap
  rw [transition_eq] at e
  unfold jointDebit
  norm_num [tolerance] at ordinaryError sl
  linarith only [neg_le_of_abs_le ordinaryError,neg_le_of_abs_le e,sl]

/-- A single 16 ppm upper bound gives the original quantitative
conclusion. Its proof takes the transition error below 0.9 ppm,
independently of the 1 ppm used in the preceding implication. -/
theorem binary_twins_at_16ppm
    (debit : ∀ᶠ n in atTop, jointDebit n ≤ (16/1000000:ℝ)*scale shift n) :
    ∀ᶠ n in atTop, scale shift n/50000 ≤
        ((Part55ConditionalTwin.twinLayer shift n).card:ℝ) ∧
      (Part55ConditionalTwin.twinLayer shift n).Nonempty := by
  have h := binary_twins_of_joint_debit (c:=1/50000) (by norm_num) (by norm_num) debit
  filter_upwards [h] with n hn
  rw [show scale shift n/50000 = 1/50000*scale shift n by ring]
  exact hn

end
end SuperPolyChar2.Part57JointDebit

#print axioms SuperPolyChar2.Part57JointDebit.transition_eq
#print axioms SuperPolyChar2.Part57JointDebit.finite_debit_bound
#print axioms SuperPolyChar2.Part57JointDebit.scale_eventually_pos
#print axioms SuperPolyChar2.Part57JointDebit.transition_small
#print axioms SuperPolyChar2.Part57JointDebit.eventual_debit_bound
#print axioms SuperPolyChar2.Part57JointDebit.binary_twins_of_joint_debit
#print axioms SuperPolyChar2.Part57JointDebit.binary_twins_at_55ppm
#print axioms SuperPolyChar2.Part57JointDebit.joint_debit_of_separate_budgets
#print axioms SuperPolyChar2.Part57JointDebit.binary_twins_at_16ppm
