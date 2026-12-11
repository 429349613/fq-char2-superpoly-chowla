import SuperPolyChar2.Part55OrdinaryRIEndpoints
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Exact change of variables for the outer discrete comparison -/
namespace SuperPolyChar2.Part55OrdinaryRIOuter

open MeasureTheory Set intervalIntegral
open Part55OrdinaryRIGrid Part55OrdinaryRIEndpoints Part55OrdinaryRIKernel

noncomputable def recipExp (u : ℝ) : ℝ := Real.exp (-u)/u

theorem outer_substitution {R a b : ℝ} (Rp : 0<R) (ap : 0<a)
    (ab : a≤b) (br : 3*b≤R) :
    (∫ x in a..b, outer R x) =
      (∫ u in (R/b-1)..(R/a-1), recipExp u)/(Real.exp 1*R) := by
  let f := fun x : ℝ => R/x-1
  let f' := fun x : ℝ => -R/x^2
  have hp (x : ℝ) (hx : x∈uIcc a b) : 0<x ∧ x<R := by
    rw [uIcc_of_le ab] at hx
    exact ⟨ap.trans_le hx.1, by linarith [hx.2]⟩
  have D (x : ℝ) (hx : x∈uIcc a b) : HasDerivAt f (f' x) x := by
    have h := ((hasDerivAt_const x R).div (hasDerivAt_id x) (hp x hx).1.ne').sub_const 1
    simpa [f,f'] using h
  have Dc : ContinuousOn f' (uIcc a b) := by
    intro x hx
    exact (continuousAt_const.div (continuousAt_id.pow _) (pow_ne_zero _ (hp x hx).1.ne')).continuousWithinAt
  have G : ContinuousOn recipExp (f '' uIcc a b) := by
    rintro _ ⟨x,hx,rfl⟩
    have px := hp x hx
    have X : 0<f x := by
      dsimp [f]
      exact sub_pos.mpr ((lt_div_iff₀ px.1).mpr (by linarith))
    exact ((Real.continuous_exp.comp continuous_neg).continuousAt.div continuousAt_id X.ne').continuousWithinAt
  have eq := intervalIntegral.integral_comp_mul_deriv' D Dc G
  have EQ : (∫ x in a..b, (recipExp ∘ f) x*f' x) =
      (∫ x in a..b, -(Real.exp 1*R)*outer R x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have px := hp x hx
    have x1 : R/x-1≠0 := by
      exact (sub_pos.mpr ((lt_div_iff₀ px.1).mpr (by linarith))).ne'
    simp only [Function.comp_apply,recipExp,f,f',outer,Part55OrdinaryRIGrid.inner]
    rw [show -(R/x-1)=1+(-R/x) by ring,Real.exp_add]
    field_simp [px.1.ne',sub_ne_zero.mpr (by linarith : R≠x),x1]
  rw [EQ,intervalIntegral.integral_const_mul,intervalIntegral.integral_symm (a:=f b) (b:=f a)] at eq
  change -(Real.exp 1*R)*(∫ x in a..b, outer R x) =
    -(∫ x in (R/b-1)..(R/a-1), recipExp x) at eq
  exact (eq_div_iff (mul_ne_zero (Real.exp_pos _).ne' Rp.ne')).mpr (by linarith only [eq])

theorem outer_continuous_bound {R a b z : ℝ} (ap : 0<a) (ab : a≤b)
    (zp : 0<z) (sz : z≤R) (bz : b≤z) (br : 3*b≤R) :
    Real.exp (R/z)*Real.exp 1^2*z*(∫ x in a..b,outer R x) ≤ (991/1000:ℝ) := by
  let s := R/z
  have sb : 1≤s := (le_div_iff₀ zp).mpr (by linarith)
  have Rp := zp.trans_le sz
  have bp := ap.trans_le ab
  have A : max 2 (s-1) ≤ R/b-1 := by
    apply max_le
    · have X : 3≤R/b := (le_div_iff₀ bp).mpr (by linarith)
      linarith
    · exact sub_le_sub_right (div_le_div_of_nonneg_left Rp.le bp bz) _
  have B : R/b-1≤R/a-1 := sub_le_sub_right (div_le_div_of_nonneg_left Rp.le ap ab) _
  let N := max 2 (s-1)
  have H : IntegrableOn recipExp (Ioi N) := by
    have Np : 0<N := (by norm_num : (0:ℝ)<2).trans_le (le_max_left _ _)
    apply ((integrableOn_exp_neg_Ioi N).const_mul N⁻¹).mono'
    · exact ((Real.continuous_exp.comp continuous_neg).measurable.div measurable_id).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have xp := Np.trans (mem_Ioi.mp hx)
      rw [recipExp,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_eq_mul_inv,mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ xp Np).2 (mem_Ioi.mp hx).le) (Real.exp_pos _).le
  have ub : (∫ u in (R/b-1)..(R/a-1),recipExp u) ≤ ∫ u in Ioi N,recipExp u := by
    rw [intervalIntegral.integral_of_le B]
    apply setIntegral_mono_set H
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have xp : 0<x := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left 2 (s-1)) |>.trans (mem_Ioi.mp hx)
      unfold recipExp
      positivity
    · apply Filter.Eventually.of_forall
      intro x hx
      exact A.trans_lt hx.1
  have T := (two_step_kernel s sb).le
  change (Real.exp (s+1)/s)*(∫ x in Ioi N,recipExp x) ≤ _ at T
  rw [outer_substitution Rp ap ab br]
  calc _ = (Real.exp (s+1)/s)*(∫ u in (R/b-1)..(R/a-1),recipExp u) := by
         dsimp only [s]
         rw [Real.exp_add]
         field_simp [Rp.ne',zp.ne',(Real.exp_pos 1).ne']
       _ ≤ _ := mul_le_mul_of_nonneg_left ub (by positivity)
       _ ≤ _ := T

end SuperPolyChar2.Part55OrdinaryRIOuter

#print axioms SuperPolyChar2.Part55OrdinaryRIOuter.outer_substitution
#print axioms SuperPolyChar2.Part55OrdinaryRIOuter.outer_continuous_bound
