import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # Strict numerical margin for the two-step RI terminal-path kernel -/
namespace SuperPolyChar2.Part55OrdinaryRIContraction

open MeasureTheory Set intervalIntegral
open scoped Topology

noncomputable def J (a : ℝ) : ℝ := ∫ x in Ioi a, Real.exp (-x)/(2+x)

private theorem integrable_J (a : ℝ) (ha : 0≤a) :
    IntegrableOn (fun x : ℝ=>Real.exp (-x)/(2+x)) (Ioi a) := by
  apply (integrableOn_exp_neg_Ioi a).mono'
  · exact (Real.continuous_exp.comp continuous_neg).measurable.div
      (continuous_const.add continuous_id).measurable |>.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have xp : 0≤x := ha.trans (mem_Ioi.mp hx).le
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by positivity : 0<2+x)).mpr
    nlinarith [mul_nonneg (Real.exp_pos (-x)).le (show 0≤1+x by positivity)]

private theorem piece_bound {a b : ℝ} (ha : 0≤a) (ab : a≤b) :
    J a-J b ≤ (2+a)⁻¹*(Real.exp (-a)-Real.exp (-b)) := by
  have A := intervalIntegral.integral_interval_add_Ioi (integrable_J a ha) (integrable_J b (ha.trans ab))
  have B := intervalIntegral.integral_interval_add_Ioi
    (integrableOn_exp_neg_Ioi a) (integrableOn_exp_neg_Ioi b)
  rw [integral_exp_neg_Ioi,integral_exp_neg_Ioi] at B
  have mono :
      (∫ x in a..b, Real.exp (-x)/(2+x)) ≤ (∫ x in a..b, (2+a)⁻¹*Real.exp (-x)) := by
    apply intervalIntegral.integral_mono_on ab
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mpr
        ((integrable_J a ha).mono_set Ioc_subset_Ioi_self)
    · exact (Real.continuous_exp.comp continuous_neg).const_mul _ |>.intervalIntegrable _ _
    · intro x hx
      have le : a≤x := (mem_Icc.mp hx).1
      rw [div_eq_mul_inv,mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (by linarith : 0<2+x) (by linarith : 0<2+a)).mpr
        (by linarith)) (Real.exp_pos _).le
  rw [intervalIntegral.integral_const_mul] at mono
  change _ + J b = J a at A
  rw [show J a-J b = (∫ x in a..b, Real.exp (-x)/(2+x)) by linarith only [A]]
  have E : (∫ x in a..b, Real.exp (-x)) = Real.exp (-a)-Real.exp (-b) := by linarith only [B]
  rwa [E] at mono

private theorem tail_bound {a : ℝ} (ha : 0≤a) :
    J a ≤ (2+a)⁻¹ * Real.exp (-a) := by
  unfold J
  rw [←integral_exp_neg_Ioi a,←MeasureTheory.integral_const_mul]
  apply integral_mono_ae (integrable_J a ha) ((integrableOn_exp_neg_Ioi a).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have le := (mem_Ioi.mp hx).le
  rw [div_eq_mul_inv,mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (by linarith : 0<2+x) (by linarith : 0<2+a)).mpr
    (by linarith)) (Real.exp_pos _).le

theorem J_upper :
    J 0 ≤ 1/2 - Real.exp (-(1/2:ℝ))/10 - Real.exp (-1)/15 -
      Real.exp (-2)/12 - Real.exp (-3)/20 := by
  have p1 := piece_bound (a:=0) (b:=1/2) (by norm_num) (by norm_num)
  have p2 := piece_bound (a:=1/2) (b:=1) (by norm_num) (by norm_num)
  have p3 := piece_bound (a:=1) (b:=2) (by norm_num) (by norm_num)
  have p4 := piece_bound (a:=2) (b:=3) (by norm_num) (by norm_num)
  have p5 := tail_bound (a:=3) (by norm_num)
  norm_num at p1 p2 p3 p4 p5
  linarith only [p1,p2,p3,p4,p5]

/-- Certified strict margin, independently of numerical quadrature. -/
theorem kernel_margin : Real.exp 1 ^ 2 / 3 * J 0 < (991/1000:ℝ) := by
  let e := Real.exp 1
  have ep : 0<e := Real.exp_pos _
  have eb : e<68/25 := Real.exp_one_lt_d9.trans (by norm_num)
  have invb : (25/68:ℝ) ≤ e⁻¹ := by simpa using ((inv_le_inv₀ (by norm_num : (0:ℝ)<68/25) ep).2 eb.le)
  have X : Real.exp (-(1/2:ℝ)) ^ 2 = e⁻¹ := by
    rw [pow_two,←Real.exp_add,show -(1/2:ℝ) + -(1/2:ℝ) = -1 by ring,Real.exp_neg]
  have hhalf : (3/5:ℝ) ≤ Real.exp (-(1/2:ℝ)) := by
    by_contra! H
    have Ht := pow_lt_pow_left₀ H (Real.exp_pos _).le (by decide : 2≠0)
    rw [X] at Ht
    linarith only [invb,Ht]
  have E2 : Real.exp (-2) = (e⁻¹)^2 := by
    rw [pow_two,←Real.exp_neg,←Real.exp_add]
    congr 1
    ring
  have E3 : Real.exp (-3) = (e⁻¹)^3 := by
    rw [pow_succ,pow_two,←Real.exp_neg,←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  have R2 := pow_le_pow_left₀ (by norm_num) invb 2
  have R3 := pow_le_pow_left₀ (by norm_num) invb 3
  let C : ℝ := 1/2-(3/5)/10-(25/68)/15-(25/68)^2/12-(25/68)^3/20
  have hc : 0≤C := by dsimp [C]; norm_num
  have Jc : J 0≤C := by
    have J0 := J_upper
    rw [E2,E3,show Real.exp (-1)=e⁻¹ by rw [Real.exp_neg]] at J0
    dsimp only [C]
    linarith only [J0,hhalf,invb,R2,R3]
  calc _ ≤ e^2/3*C := mul_le_mul_of_nonneg_left Jc (by positivity)
       _ ≤ (68/25:ℝ)^2/3*C := by gcongr
       _ < _ := by dsimp [C]; norm_num

end SuperPolyChar2.Part55OrdinaryRIContraction

#print axioms SuperPolyChar2.Part55OrdinaryRIContraction.J_upper
#print axioms SuperPolyChar2.Part55OrdinaryRIContraction.kernel_margin
