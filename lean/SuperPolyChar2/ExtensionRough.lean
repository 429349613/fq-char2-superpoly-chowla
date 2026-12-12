import SuperPolyChar2.Part53BinaryGeneralRatio
import SuperPolyChar2.Part53InfiniteSingular

/-! # Strict rough profiles normalized by the infinite singular series

Transfer at an arbitrary real center, including zero.  In particular the signed
profiles do not require a separate lower bound for the Dickman function.
-/
namespace SuperPolyChar2.ExtensionRough
open Filter Finset Polynomial
open Part53HayesBinary Part53ArithmeticBoxes Part53TwinNormalizationTransfer
open Part53GeneralAdmissibleRatio Part53GeneralBoxNormalization Part53DickmanBuchstab
open Part53FixedRoughBinPrime (Population)
open Part53InfiniteSingular Part53RaySeries
open Part53MovingSingularBridge (full binary_moving_relative_tendsto)
open Part53MovingBoxes (singularTail)
open Part53U3ScreenSchedule (screen screenMultiplier screenMultiplier_eq_passed screenMultiplier_lower)
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1200000

/-- Empirical convergence over a varying collection of binary shifts. -/
def Concentrates (A : ∀ n, Finset (Digits n)) (f : ∀ n, Digits n → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
    (((A n).filter (fun x => ε < |f n x - c|)).card : ℝ) / (A n).card) atTop (𝓝 0)

private theorem drop_zero (f : ∀ n, Digits n → ℝ) (c : ℝ)
    (h : Concentrates admissible f c) : Concentrates nonzeroAdmissible f c := by
  let g (n : ℕ) (x : Digits n) := f n x - c + 1
  have hg : InProbOne admissible g := by
    intro ε hp
    change Tendsto (fun n => failures admissible g ε n) atTop (𝓝 0)
    simpa only [failures, g, add_sub_cancel_right] using h ε hp
  intro ε hp
  have H : Tendsto (fun n => failures nonzeroAdmissible g ε n) atTop (𝓝 0) :=
    inProbOne_nonzero g hg ε hp
  simpa only [failures, g, add_sub_cancel_right] using H

private theorem quotient_limit (A : ∀ n, Finset (Digits n))
    (F M T : ∀ n, Digits n → ℝ) (c : ℝ)
    (middle : ∀ᶠ n in atTop, ∀ x ∈ A n, M n x ≠ 0)
    (left : Concentrates A (fun n x => F n x / M n x) c)
    (right : InProbOne A (fun n x => T n x / M n x)) :
    Concentrates A (fun n x => F n x / T n x) c := by
  intro ε hp
  have hc : ContinuousAt (fun p : ℝ × ℝ => p.1 / p.2) (c, 1) :=
    continuousAt_fst.div continuousAt_snd one_ne_zero
  obtain ⟨d, hd, hh⟩ := Metric.continuousAt_iff.mp hc ε hp
  have lim := (left (d / 2) (by positivity)).add (right (d / 2) (by positivity))
  simp only [add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) ?_
  filter_upwards [middle] with n hn
  let B := (A n).filter (fun x => ε < |F n x / T n x - c|)
  let L := (A n).filter (fun x => d / 2 < |F n x / M n x - c|)
  let R := (A n).filter (fun x => d / 2 < |T n x / M n x - 1|)
  have inc : B ⊆ L ∪ R := by
    intro x hx
    obtain ⟨ha, he⟩ := mem_filter.mp hx
    by_cases a : d / 2 < |F n x / M n x - c|
    · exact mem_union_left _ (mem_filter.mpr ⟨ha, a⟩)
    by_cases b : d / 2 < |T n x / M n x - 1|
    · exact mem_union_right _ (mem_filter.mpr ⟨ha, b⟩)
    have near : dist (F n x / M n x, T n x / M n x) (c, (1 : ℝ)) < d := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt ((le_of_not_gt a).trans_lt (half_lt_self hd))
        ((le_of_not_gt b).trans_lt (half_lt_self hd))
    have bound := hh near
    change dist ((F n x / M n x) / (T n x / M n x)) (c / 1) < ε at bound
    rw [div_div_div_cancel_right₀ (hn x ha), div_one, Real.dist_eq] at bound
    exact (lt_asymm he bound).elim
  have card : B.card ≤ L.card + R.card := (card_le_card inc).trans (card_union_le _ _)
  change (B.card : ℝ) / (A n).card ≤ (L.card : ℝ) / (A n).card + (R.card : ℝ) / (A n).card
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card) (Nat.cast_nonneg _)

private theorem concentration_from_projection
    (F B S : ∀ n, Digits n → ℝ) (c : ℝ)
    (lower : ∀ n, ∀ x ∈ admissible n, (1 : ℝ) / 9 ≤ S n x)
    (center : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ x, |B n x - S n x * c| < e)
    (variance : Tendsto (fun n => (∑ x : Digits n, (F n x - B n x)^2) /
      (Fintype.card (Digits n) : ℝ)) atTop (𝓝 0)) :
    Concentrates admissible (fun n x => F n x / S n x) c := by
  intro ε hp
  let d := ε / 18
  have dp : 0 < d := by unfold d; positivity
  have lim := variance.const_mul (4 / d^2)
  rw [mul_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) ?_
  filter_upwards [center d dp, eventually_ge_atTop (2 : ℕ)] with n hB hn
  let E := (admissible n).filter (fun x => ε < |F n x / S n x - c|)
  have bound : (E.card : ℝ) * d^2 ≤ ∑ x : Digits n, (F n x - B n x)^2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum (g := fun x => (F n x - B n x)^2) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun x _ _ => sq_nonneg _))
    intro x hx
    obtain ⟨ha, he⟩ := mem_filter.mp hx
    have ls := lower n x ha
    have sp : 0 < S n x := by linarith
    rw [div_sub' sp.ne', abs_div, abs_of_pos sp, lt_div_iff₀ sp] at he
    have hd : d ≤ |F n x - B n x| := by
      have tri := abs_add_le (F n x - B n x) (B n x - S n x * c)
      rw [sub_add_sub_cancel] at tri
      have gain := mul_le_mul_of_nonneg_left ls hp.le
      have proj := hB x
      unfold d at proj ⊢
      linarith only [tri, he, gain, proj]
    simpa only [sq_abs] using pow_le_pow_left₀ dp.le hd 2
  change (E.card : ℝ) / (admissible n).card ≤ _
  rw [← Part53AdmissibleU3Assembly.admissible_quarter hn]
  calc
    _ = (4 / d^2) * (((E.card : ℝ) * d^2) / (Fintype.card (Digits n) : ℝ)) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right bound (Nat.cast_nonneg _)) (by positivity)


local instance screenResidue (w : ℕ) : Fintype (AdjoinRoot (screen w)) :=
  Part46l4.residueFintype (Part53UniversalScreen.W_monic (ZMod 2) w)

local instance screenRay (w : ℕ) : Fintype (Ray (screen w) w) := by
  letI : Fintype (Part53HayesActualMass.U w) :=
    Fintype.ofEquiv (Digits w) (Part53HayesCoordinates.fullBinaryDigits w).symm
  infer_instance

local instance screenChars (w : ℕ) : Fintype (MulChar (Ray (screen w) w) ℂ) :=
  Fintype.ofFinite _

private theorem offbox_limit (s : Population) {u : ℝ} (hu : 1 < u)
    (w : ℕ → ℕ) (hw : Tendsto w atTop atTop) (fit : ∀ᶠ n in atTop, w n < n) :
    Tendsto (offboxVariance screen w u s) atTop (𝓝 0) := by
  let v (n : ℕ) := min (w n) n
  have ev : w =ᶠ[atTop] v := fit.mono (fun _ hn => (min_eq_left hn.le).symm)
  have fitv (n : ℕ) : v n ≤ n := min_le_right _ _
  have h := Part53GeneralFullVariance.actual_binary_offbox_variance_at hu v fitv (hw.congr' ev) s
  apply h.congr'
  filter_upwards [fit, ev] with n hn eq
  change w n = v n at eq
  rw [offboxVariance_eq screen w u s hn.le]
  revert hn
  rw [eq]
  intro _
  rfl

private def finiteSeries (n : ℕ) (x : Digits n) := singularTail (full n) (tail x)

private theorem finite_limit (s : Population) {u : ℝ} (hu : 1 < u) :
    Concentrates admissible (fun n x => scaledActual u s n x / finiteSeries n x)
      (classicalConstant s u) := by
  obtain ⟨w, _, hw, fit, center⟩ := exists_normalized_moving_center screen
    (Part53UniversalScreen.W_monic (ZMod 2)) hu id tendsto_id
    (fun k n => k < n) (fun k => eventually_gt_atTop k)
  have wn : ∀ᶠ n in atTop, w n < n := fit.mono (fun _ hn => hn.2.2)
  let S (n : ℕ) (x : Digits n) := screenMultiplier (w n) (tail x)
  have lower (n : ℕ) (x : Digits n) (hx : x ∈ admissible n) : (1 : ℝ) / 9 ≤ S n x :=
    screenMultiplier_lower (Nat.lt_succ_self (w n)) (mem_filter.mp hx).2
  apply quotient_limit admissible (scaledActual u s) S finiteSeries (classicalConstant s u)
  · exact Eventually.of_forall fun n x hx => ne_of_gt (lt_of_lt_of_le (by norm_num) (lower n x hx))
  · refine concentration_from_projection (scaledActual u s) (scaledBox screen w u s) S
      (classicalConstant s u) lower ?_ (offbox_limit s hu w hw wn)
    intro e he
    filter_upwards [wn, center e he] with n hn ha x
    rw [scaledBox, dite_eq_left hn.le]
    exact ha hn.le x s
  · intro ε hp
    have H := binary_moving_relative_tendsto w w hw (fun n _ => w n) hp
    apply H.congr'
    filter_upwards [wn] with n hn
    unfold failures
    simp only [finiteSeries, S, screenMultiplier_eq_passed n (w n) hn, admissible]

private theorem nz_tail {n : ℕ} (x : Digits n) (hx : x ∈ nonzeroAdmissible n) :
    tail x ≠ 0 := by
  intro h
  apply (mem_erase.mp hx).1
  funext i
  rw [← tail_coeff x i, h, coeff_zero]
  rfl

private theorem finite_positive {n : ℕ} (x : Digits n) (hx : x ∈ nonzeroAdmissible n) :
    0 < finiteSeries n x := by
  have nz := nz_tail x hx
  have D := tail_degree x
  rw [degree_eq_natDegree nz] at D
  have d : (tail x).natDegree < n := WithBot.coe_lt_coe.mp D
  have lower := singularSeries_admissible_lower nz (mem_filter.mp (mem_erase.mp hx).2).2
  exact (show (0 : ℝ) < 1/9 by norm_num).trans_le
    (lower.trans (prefix_singularSeries_bounds nz
      (show (tail x).natDegree ≤ n-1 by omega)).2)

private theorem infinite_relative :
    InProbOne nonzeroAdmissible (fun n x => singularSeries (tail x) / finiteSeries n x) := by
  intro ε hp
  have q := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)
  have lim : Tendsto (fun n => 8 * (1/2 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using q.const_mul 8
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [lim.eventually (gt_mem_nhds hp)] with n hn
  unfold failures
  have empty : (nonzeroAdmissible n).filter
      (fun x => ε < |singularSeries (tail x) / finiteSeries n x - 1|) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨ha, hb⟩ := mem_filter.mp hx
    have E := full_relative_error x (nz_tail x ha) (mem_filter.mp (mem_erase.mp ha).2).2
    exact (not_lt_of_ge (E.trans hn.le)) hb
  rw [empty, card_empty, Nat.cast_zero, zero_div]


/-- Actual prime versus rough correlation in the infinite Euler normalization. -/
def normalizedProfile (u : ℝ) (s : Population) (n : ℕ) (x : Digits n) : ℝ :=
  shiftedProfile u s n (tail x) / (singularSeries (tail x) * powerScale n)

/-- No prime-pair or distribution hypothesis is used. The shift space deletes
zero before the infinite singular series enters the normalization. -/
theorem strict_profile_limit (s : Population) {u : ℝ} (hu : 1 < u) :
    Concentrates nonzeroAdmissible (normalizedProfile u s) (classicalConstant s u) := by
  have h := quotient_limit nonzeroAdmissible (scaledActual u s) finiteSeries
    (fun _ x => singularSeries (tail x)) (classicalConstant s u)
    (Eventually.of_forall fun _ x hx => (finite_positive x hx).ne')
    (drop_zero _ _ (finite_limit s hu)) infinite_relative
  have eq : normalizedProfile u s = (fun n x => scaledActual u s n x / singularSeries (tail x)) := by
    funext n x
    rw [normalizedProfile, scaledActual_eq, powerScale, div_mul_eq_div_div, div_div_eq_mul_div]
    ring
  rw [eq]
  exact h

theorem strict_unsigned_limit {u : ℝ} (hu : 1 < u) :
    Concentrates nonzeroAdmissible (normalizedProfile u .rough) (u * buchstab u) :=
  strict_profile_limit .rough hu

theorem strict_moebius_limit {u : ℝ} (hu : 1 < u) :
    Concentrates nonzeroAdmissible (normalizedProfile u .moebius) (-dickman (u - 1)) :=
  strict_profile_limit .moebius hu

theorem strict_liouville_limit {u : ℝ} (hu : 1 < u) :
    Concentrates nonzeroAdmissible (normalizedProfile u .liouville) (-dickman (u - 1)) :=
  strict_profile_limit .liouville hu

end
end SuperPolyChar2.ExtensionRough

#print axioms SuperPolyChar2.ExtensionRough.strict_profile_limit
#print axioms SuperPolyChar2.ExtensionRough.strict_unsigned_limit
#print axioms SuperPolyChar2.ExtensionRough.strict_moebius_limit
#print axioms SuperPolyChar2.ExtensionRough.strict_liouville_limit
