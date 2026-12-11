import SuperPolyChar2.Part55OrdinaryRIContraction

/-! # Uniform continuous two-step kernel envelope at every residual level -/
namespace SuperPolyChar2.Part55OrdinaryRIKernel

open MeasureTheory Set Part55OrdinaryRIContraction
open scoped Topology

private theorem rec_int (M : ℝ) (hM : 0<M) :
    IntegrableOn (fun x : ℝ=>Real.exp (-x)/x) (Ioi M) := by
  apply ((integrableOn_exp_neg_Ioi M).const_mul M⁻¹).mono'
  · exact ((Real.continuous_exp.comp continuous_neg).measurable.div measurable_id).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have xp : 0<x := hM.trans (mem_Ioi.mp hx)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_eq_mul_inv,mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ xp hM).2 (mem_Ioi.mp hx).le) (Real.exp_pos _).le

private theorem Jint : IntegrableOn (fun x : ℝ=>Real.exp (-x)/(2+x)) (Ioi 0) := by
  apply (integrableOn_exp_neg_Ioi 0).mono'
  · exact ((Real.continuous_exp.comp continuous_neg).measurable.div
      (continuous_const.add continuous_id).measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have xp : 0<x := mem_Ioi.mp hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by positivity : 0<2+x)).mpr
    nlinarith [mul_nonneg (Real.exp_pos (-x)).le (show 0≤1+x by positivity)]

theorem exp_reciprocal_tail (M : ℝ) (hM : 2≤M) :
    (∫ x in Ioi M, Real.exp (-x)/x) ≤ Real.exp (-M)*J 0 := by
  have t := (measurePreserving_add_right (volume : Measure ℝ) M).setIntegral_preimage_emb
    (Homeomorph.addRight M).isClosedEmbedding.measurableEmbedding
    (fun x : ℝ => Real.exp (-x)/x) (Ioi M)
  have pre : (fun x : ℝ => x+M) ⁻¹' Ioi M=Ioi 0 := by
    ext x
    simp only [mem_preimage,mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [pre] at t
  rw [←t,J,←MeasureTheory.integral_const_mul]
  have ia : IntegrableOn (fun x : ℝ=>Real.exp (-(x+M))/(x+M)) (Ioi 0) := by
    rw [←pre]
    exact ((measurePreserving_add_right (volume : Measure ℝ) M).restrict_preimage_emb
      (Homeomorph.addRight M).isClosedEmbedding.measurableEmbedding _).integrable_comp_of_integrable
      (rec_int M (by linarith))
  apply integral_mono_ae ia (Jint.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have xp : 0<x := mem_Ioi.mp hx
  rw [neg_add,Real.exp_add,mul_comm (Real.exp (-x)),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_pos _).le
    (by positivity) (by linarith)) (Real.exp_pos _).le

/-- The model kernel for two admitted selections contracts in exp-weighted
sup norm by this certified constant, uniformly for all s >= 1. -/
theorem two_step_kernel (s : ℝ) (hs : 1≤s) :
    (Real.exp (s+1)/s) * (∫ x in Ioi (max 2 (s-1)), Real.exp (-x)/x) < (991/1000:ℝ) := by
  have sp : 0<s := by linarith
  let M := max 2 (s-1)
  have inequality := exp_reciprocal_tail M (le_max_left 2 _)
  have J0 : 0≤J 0 := by
    unfold J
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have xp : 0<x := mem_Ioi.mp hx
    positivity
  have b : Real.exp (s+1-M)/s ≤ Real.exp 1 ^ 2 /3 := by
    rw [←Real.exp_nat_mul]
    norm_num
    by_cases s3 : s≤3
    · have mm : M=2 := max_eq_left (by linarith)
      rw [mm,show s+1-2=s-1 by ring]
      have E : 3/s≤Real.exp (3-s) := by
        apply le_trans _ (Real.add_one_le_exp (3-s))
        apply (div_le_iff₀ sp).mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr s3)]
      have ex := mul_le_mul_of_nonneg_right E (Real.exp_pos (s-1)).le
      rw [←Real.exp_add,show 3-s+(s-1)=2 by ring] at ex
      apply (div_le_div_iff₀ sp (by norm_num)).mpr
      have q := (div_le_iff₀ sp).mp (show 3*Real.exp (s-1)/s ≤ Real.exp 2 from by simpa only [div_mul_eq_mul_div] using ex)
      linarith only [q]
    · have mm : M=s-1 := max_eq_right (by linarith)
      rw [mm,show s+1-(s-1)=2 by ring]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by linarith)
  calc _ ≤ (Real.exp (s+1)/s)*(Real.exp (-M)*J 0) :=
         mul_le_mul_of_nonneg_left inequality (by positivity)
       _ = (Real.exp (s+1-M)/s)*J 0 := by
         rw [show Real.exp (s+1-M) = Real.exp (s+1)*Real.exp (-M) by rw [sub_eq_add_neg,Real.exp_add]]
         ring
       _ ≤ (Real.exp 1^2/3)*J 0 := mul_le_mul_of_nonneg_right b J0
       _ < _ := kernel_margin

end SuperPolyChar2.Part55OrdinaryRIKernel

#print axioms SuperPolyChar2.Part55OrdinaryRIKernel.two_step_kernel
