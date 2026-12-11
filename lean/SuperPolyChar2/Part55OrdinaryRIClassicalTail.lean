import SuperPolyChar2.Part55OrdinaryClassicalProfiles
import SuperPolyChar2.Part55OrdinaryRIKernel

/-! # Classical delay profiles satisfy the Rosser tail equations -/
namespace SuperPolyChar2.Part55OrdinaryRIClassicalTail
open Set Filter MeasureTheory intervalIntegral
open Part55OrdinaryClassicalProfiles
open scoped Topology Interval
noncomputable section

def U (s : ℝ) : ℝ := Real.exp Real.eulerMascheroniConstant*upper s-1
def V (s : ℝ) : ℝ := 1-Real.exp Real.eulerMascheroniConstant*lower s

private theorem u_difference {s t : ℝ} (hs : 3 ≤ s) (hst : s ≤ t) :
    s*U s - t*U t = ∫ x in (s-1)..(t-1), V x := by
  have s1 : 1 ≤ s-1 := by linarith
  have t1 : 1 ≤ t-1 := by linarith
  have ls := lower_int s1
  have lt := lower_int t1
  have w := integral_interval_sub_left lt ls
  have es := upper_delay (show 1 ≤ s by linarith)
  have et := upper_delay (show 1 ≤ t by linarith)
  rw [max_eq_right s1] at es
  rw [max_eq_right t1] at et
  unfold V U
  rw [integral_sub intervalIntegrable_const ((ls.symm.trans lt).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  simp only [smul_eq_mul,mul_one]
  calc
    _ = (t-s)-Real.exp Real.eulerMascheroniConstant*(t*upper t-s*upper s) := by ring
    _ = _ := by rw [es,et,←w]; ring

private theorem v_difference {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) :
    s*V s - t*V t = ∫ x in (s-1)..(t-1), U x := by
  have s1 : 1 ≤ s-1 := by linarith
  have t1 : 1 ≤ t-1 := by linarith
  have ls := upper_int s1
  have lt := upper_int t1
  have w := integral_interval_sub_left lt ls
  have es := lower_delay (show 1 ≤ s by linarith)
  have et := lower_delay (show 1 ≤ t by linarith)
  rw [max_eq_right s1] at es
  rw [max_eq_right t1] at et
  unfold V U
  rw [integral_sub ((ls.symm.trans lt).const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  simp only [smul_eq_mul,mul_one]
  calc
    _ = Real.exp Real.eulerMascheroniConstant*(t*lower t-s*lower s)-(t-s) := by ring
    _ = _ := by rw [es,et,←w]; ring

/-- Taking the integral delay equation to infinity requires only integrability
and vanishing of the normalized defects, not a Laplace transform. -/
theorem classical_tail
    (ui : ∀ a ≥ 1, IntegrableOn U (Ioi a))
    (vi : ∀ a ≥ 2, IntegrableOn V (Ioi a))
    (u0 : Tendsto (fun t=>t*U t) atTop (𝓝 0))
    (v0 : Tendsto (fun t=>t*V t) atTop (𝓝 0)) :
    (∀ s ≥ 1, U s = max 0 (3/s-1)+(∫ x in Ioi (max 2 (s-1)), V x)/s) ∧
    (∀ s ≥ 2, V s = (∫ x in Ioi (s-1), U x)/s) := by
  have B : Tendsto (fun t : ℝ => t-1) atTop atTop :=
    tendsto_atTop.mpr (fun M => (eventually_ge_atTop (M+1)).mono (fun _ h=>by linarith))
  have El (s : ℝ) (hs : 3 ≤ s) :
      s*U s = ∫ x in Ioi (s-1), V x := by
    have A := intervalIntegral_tendsto_integral_Ioi (s-1) (vi _ (by linarith)) B
    have C := (tendsto_const_nhds (x:=s*U s)).sub u0
    rw [sub_zero] at C
    exact tendsto_nhds_unique
      (C.congr' ((eventually_ge_atTop s).mono (fun t ht=>u_difference hs ht))) A
  constructor
  · intro s hs
    have sp : 0<s := by linarith
    by_cases sh : 3 ≤ s
    · rw [max_eq_right (by linarith : 2 ≤ s-1)]
      rw [max_eq_left (show 3/s-1 ≤ 0 by
        have R : 3/s ≤ 1 := (div_le_one sp).mpr sh
        linarith)]
      rw [zero_add]
      exact (eq_div_iff sp.ne').mpr (by simpa only [mul_comm] using El s sh)
    · have h3 : s ≤ 3 := le_of_not_ge sh
      have hM : max 2 (s-1)=2 := max_eq_left (by linarith)
      have ep : 0≤3/s-1 := sub_nonneg.mpr ((le_div_iff₀ sp).mpr (by simpa using h3))
      rw [hM,max_eq_right ep]
      have e₃ := El 3 (by norm_num)
      have e : (∫ x in Ioi (2:ℝ), V x) = 2*Real.exp Real.eulerMascheroniConstant-3 := by
        rw [show (2:ℝ)=3-1 by norm_num,←e₃,U,upper_initial (by norm_num) (by norm_num)]
        ring
      rw [e,U,upper_initial hs h3]
      ring
  · intro s hs
    have A := intervalIntegral_tendsto_integral_Ioi (s-1) (ui _ (by linarith)) B
    have C := (tendsto_const_nhds (x:=s*V s)).sub v0
    rw [sub_zero] at C
    have eq := tendsto_nhds_unique
      (C.congr' ((eventually_ge_atTop s).mono (fun t ht=>v_difference hs ht))) A
    exact (eq_div_iff (by linarith : s ≠ 0)).mpr (by simpa only [mul_comm] using eq)


private theorem integrable_of_envelope {f : ℝ → ℝ} {b C : ℝ}
    (hf : ContinuousOn f (Ici b)) (E : ∀ s ≥ b, |f s| ≤ C*Real.exp (-s))
    {a : ℝ} (ab : b ≤ a) : IntegrableOn f (Ioi a) := by
  have hc : ContinuousOn f (Ioi a) :=
    hf.mono (fun x hx => ab.trans (le_of_lt hx))
  apply ((integrableOn_exp_neg_Ioi a).const_mul C).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs]
  exact E x (ab.trans (le_of_lt hx))

private theorem tendsto_of_envelope {f : ℝ → ℝ} {b C : ℝ}
    (E : ∀ s ≥ b, |f s| ≤ C*Real.exp (-s)) :
    Tendsto (fun s=>s*f s) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have T := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul C
  simp only [pow_one,mul_zero] at T
  refine squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_ T
  filter_upwards [eventually_ge_atTop (max b 0)] with s hs
  have sn := (le_max_right b 0).trans hs
  rw [norm_mul,Real.norm_eq_abs s,abs_of_nonneg sn,Real.norm_eq_abs]
  calc
    _ ≤ s*(C*Real.exp (-s)) := mul_le_mul_of_nonneg_left (E _ ((le_max_left b 0).trans hs)) sn
    _ = _ := by ring

theorem classical_tail_of_envelope {C : ℝ}
    (Eplus : ∀ s ≥ 1, |U s| ≤ C*Real.exp (-s))
    (Eminus : ∀ s ≥ 2, |V s| ≤ C*Real.exp (-s)) :
    (∀ s ≥ 1, U s = max 0 (3/s-1)+(∫ x in Ioi (max 2 (s-1)), V x)/s) ∧
    (∀ s ≥ 2, V s = (∫ x in Ioi (s-1), U x)/s) := by
  have hu : ContinuousOn U (Ici 1) := by
    unfold U
    exact (continuousOn_const.mul upper_continuous).sub continuousOn_const
  have hl : ContinuousOn V (Ici 2) := by
    unfold V
    exact (continuousOn_const.sub (continuousOn_const.mul lower_continuous)).mono
      (fun x hx => (by norm_num : (1:ℝ) ≤ 2).trans hx)
  exact classical_tail (fun _ => integrable_of_envelope hu Eplus)
    (fun _ => integrable_of_envelope hl Eminus)
    (tendsto_of_envelope Eplus) (tendsto_of_envelope Eminus)


end
end SuperPolyChar2.Part55OrdinaryRIClassicalTail

#print axioms SuperPolyChar2.Part55OrdinaryRIClassicalTail.classical_tail

#print axioms SuperPolyChar2.Part55OrdinaryRIClassicalTail.classical_tail_of_envelope
