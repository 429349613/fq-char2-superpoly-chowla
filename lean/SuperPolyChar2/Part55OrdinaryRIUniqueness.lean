import SuperPolyChar2.Part55OrdinaryRIKernel

/-! # Uniqueness of terminal profiles under exponential bounds -/
namespace SuperPolyChar2.Part55OrdinaryRIUniqueness

open Set Filter MeasureTheory Part55OrdinaryRIKernel
open scoped Topology

private theorem normReciInt (M : ℝ) (hM : 0<M) :
    IntegrableOn (fun x : ℝ=>Real.exp (-x)/x) (Ioi M) := by
  apply ((integrableOn_exp_neg_Ioi M).const_mul M⁻¹).mono'
  · exact ((Real.continuous_exp.comp continuous_neg).measurable.div measurable_id).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have xp : 0<x := hM.trans (mem_Ioi.mp hx)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_eq_mul_inv,mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ xp hM).2 (mem_Ioi.mp hx).le) (Real.exp_pos _).le

/-- If the upper/lower differences of two candidate solutions satisfy the
exact terminal recurrence inequalities, then one alternation improves the
exponential bound by the explicit strict constant. -/
theorem weighted_step {f g : ℝ→ℝ}
    (fint : ∀ a ≥ 1, IntegrableOn f (Ioi a))
    (gint : ∀ a ≥ 2, IntegrableOn g (Ioi a))
    (F : ∀ s ≥ 1, f s ≤ (∫ x in Ioi (max 2 (s-1)), g x)/s)
    (G : ∀ u ≥ 2, g u ≤ (∫ x in Ioi (u-1), f x)/u)
    {C : ℝ} (C0 : 0≤C) (E : ∀ s ≥ 1, f s ≤ C*Real.exp (-s)) :
    ∀ s ≥ 1, f s ≤ (991/1000:ℝ)*C*Real.exp (-s) := by
  have U (u : ℝ) (hu : 2≤u) : g u ≤ (C*Real.exp 1)*(Real.exp (-u)/u) := by
    have um : 1≤u-1 := by linarith
    have b : (∫ x in Ioi (u-1), f x) ≤ C*Real.exp (-(u-1)) := by
      rw [←integral_exp_neg_Ioi,←MeasureTheory.integral_const_mul]
      apply integral_mono_ae (fint _ um) ((integrableOn_exp_neg_Ioi _).const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact E x (um.trans (mem_Ioi.mp hx).le)
    calc _ ≤ _ := G u hu
         _ ≤ (C*Real.exp (-(u-1)))/u := div_le_div_of_nonneg_right b (by linarith)
         _ = _ := by rw [show -(u-1) = 1+(-u) by ring,Real.exp_add]; ring
  intro s hs
  have sp : 0<s := by linarith
  let M := max 2 (s-1)
  have M2 : 2≤M := le_max_left ..
  have B : (∫ x in Ioi M, g x) ≤ (C*Real.exp 1)*(∫ x in Ioi M, Real.exp (-x)/x) := by
    rw [←MeasureTheory.integral_const_mul]
    apply integral_mono_ae (gint M M2) ((normReciInt M (by linarith)).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact U x (M2.trans (mem_Ioi.mp hx).le)
  have K := (two_step_kernel s hs).le
  change (Real.exp (s+1)/s)*(∫ x in Ioi M, Real.exp (-x)/x)≤_ at K
  have Ka := mul_le_mul_of_nonneg_right K (show 0≤C*Real.exp (-s) by positivity)
  calc f s ≤ _ := F s hs
       _ ≤ _ := div_le_div_of_nonneg_right B sp.le
       _ = ((Real.exp (s+1)/s)*(∫ x in Ioi M, Real.exp (-x)/x))*(C*Real.exp (-s)) := by
         rw [Real.exp_add]
         have eu : Real.exp s * Real.exp (-s) = 1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
         calc _ = ((C*Real.exp 1)*(∫ x in Ioi M, Real.exp (-x)/x)/s) *
                    (Real.exp s*Real.exp (-s)) := by rw [eu,mul_one]
              _ = _ := by ring
       _ ≤ _ := by simpa only [mul_assoc] using Ka

/-- No exponentially bounded nonnegative defect can solve the homogeneous
equations except zero. Apply to the absolute differences of two solutions. -/
theorem homogeneous_zero {f g : ℝ→ℝ}
    (fint : ∀ a ≥ 1, IntegrableOn f (Ioi a))
    (gint : ∀ a ≥ 2, IntegrableOn g (Ioi a))
    (F : ∀ s ≥ 1, f s ≤ (∫ x in Ioi (max 2 (s-1)), g x)/s)
    (G : ∀ u ≥ 2, g u ≤ (∫ x in Ioi (u-1), f x)/u)
    {C : ℝ} (C0 : 0≤C) (E : ∀ s ≥ 1, f s ≤ C*Real.exp (-s)) :
    ∀ s ≥ 1, f s ≤ 0 := by
  let r : ℝ := 991/1000
  have traces : ∀ (n : ℕ) (s : ℝ), 1≤s → f s ≤ (r^n*C)*Real.exp (-s) := by
    intro n
    induction n with
    | zero => simpa only [pow_zero,one_mul] using E
    | succ n ih =>
      have st := weighted_step fint gint F G (C:=r^n*C) (by dsimp [r]; positivity) ih
      intro s hs
      calc f s ≤ r*(r^n*C)*Real.exp (-s) := st s hs
           _ = _ := by rw [pow_succ]; ring
  intro s hs
  have rr : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by dsimp [r]; norm_num) (by dsimp [r]; norm_num)
  have D := (rr.mul_const C).mul_const (Real.exp (-s))
  simp only [zero_mul] at D
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds D (fun n => traces n s hs)

end SuperPolyChar2.Part55OrdinaryRIUniqueness

#print axioms SuperPolyChar2.Part55OrdinaryRIUniqueness.weighted_step
#print axioms SuperPolyChar2.Part55OrdinaryRIUniqueness.homogeneous_zero
