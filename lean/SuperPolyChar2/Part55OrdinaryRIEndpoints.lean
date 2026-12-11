import SuperPolyChar2.Part55OrdinaryRIGrid
import SuperPolyChar2.Part55OrdinaryRIKernel

/-! # Uniform endpoint bounds in the discrete two-step comparison -/
namespace SuperPolyChar2.Part55OrdinaryRIEndpoints

open Set intervalIntegral Part55OrdinaryRIGrid
open scoped Topology

/-- Endpoint error after exp normalisation stays uniform even for
unbounded residual ratio R/z. -/
theorem outer_endpoint {R z d : ℝ} (zp : 0<z) (dp : 0<d)
    (sz : z≤R) (dz : d≤z) (dR : 3*d≤R) :
    z^2*Real.exp (R/z)*Part55OrdinaryRIGrid.inner R d ≤ 9 := by
  have Rp : 0<R := zp.trans_le sz
  by_cases r3 : 3*z≤R
  · have H := inner_monotone R (show d∈Ioc 0 (R/2) from ⟨dp,by linarith⟩)
      (show z∈Ioc 0 (R/2) from ⟨zp,by linarith⟩) dz
    have A := mul_le_mul_of_nonneg_left H (show 0≤z^2*Real.exp (R/z) by positivity)
    apply A.trans
    unfold Part55OrdinaryRIGrid.inner
    rw [neg_div]
    rw [show z^2*Real.exp (R/z)*(Real.exp (-(R/z))/z^2) =
      Real.exp (R/z)*Real.exp (-(R/z)) by field_simp [zp.ne']]
    rw [←Real.exp_add, add_neg_cancel,Real.exp_zero]
    norm_num
  · have B := inner_monotone R (show d∈Ioc 0 (R/2) from ⟨dp,by linarith⟩)
      (show R/3∈Ioc 0 (R/2) from ⟨by positivity,by linarith⟩) (show d≤R/3 by linarith)
    have A := mul_le_mul_of_nonneg_left B (show 0≤z^2*Real.exp (R/z) by positivity)
    apply A.trans
    unfold Part55OrdinaryRIGrid.inner
    rw [show -R/(R/3) = -3 by field_simp [Rp.ne']]
    have ratio : z^2/(R/3)^2≤9 := by
      apply (div_le_iff₀ (by positivity : 0<(R/3)^2)).mpr
      nlinarith [pow_le_pow_left₀ zp.le sz 2]
    have ex : Real.exp (R/z)*Real.exp (-3) ≤ 1 := by
      rw [←Real.exp_add,←Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have U : R/z≤3 := (div_le_iff₀ zp).mpr (by linarith)
      linarith
    calc _ = (z^2/(R/3)^2)*(Real.exp (R/z)*Real.exp (-3)) := by ring
         _ ≤ 9*(1:ℝ) := mul_le_mul ratio ex (by positivity) (by norm_num)
         _ = _ := by norm_num

private theorem primitive_hasDeriv {R x : ℝ} (Rp : 0<R) (xp : 0<x) :
    HasDerivAt (fun t : ℝ=>Real.exp (-R/t)/R) (Part55OrdinaryRIGrid.inner R x) x := by
  have E := ((Real.hasDerivAt_exp (-R/x)).comp x
    ((hasDerivAt_const x (-R)).div (hasDerivAt_id x) xp.ne')).div_const R
  convert E using 1
  · rfl
  · change Real.exp (-R/x)/x^2 = Real.exp (-R/x)*((0*x - -R*1)/x^2)/R
    field_simp [Rp.ne',xp.ne']
    ring

/-- The continuous inner integral is evaluated exactly, so the discrete
error needs only one right-endpoint correction. -/
theorem inner_integral {R a b : ℝ} (Rp : 0<R) (ap : 0<a) (ab : a≤b) :
    ∫ x in a..b, Part55OrdinaryRIGrid.inner R x = (Real.exp (-R/b)-Real.exp (-R/a))/R := by
  rw [sub_div]
  apply integral_eq_sub_of_hasDerivAt
  · intro x hx
    apply primitive_hasDeriv Rp
    rw [uIcc_of_le ab] at hx
    exact ap.trans_le hx.1
  · apply (continuousOn_of_forall_continuousAt _).intervalIntegrable
    intro x hx
    rw [uIcc_of_le ab] at hx
    have xp := ap.trans_le hx.1
    unfold Part55OrdinaryRIGrid.inner
    exact (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div continuousAt_id xp.ne')).div (continuousAt_id.pow _) (pow_ne_zero _ xp.ne')

end SuperPolyChar2.Part55OrdinaryRIEndpoints

#print axioms SuperPolyChar2.Part55OrdinaryRIEndpoints.outer_endpoint
#print axioms SuperPolyChar2.Part55OrdinaryRIEndpoints.inner_integral
