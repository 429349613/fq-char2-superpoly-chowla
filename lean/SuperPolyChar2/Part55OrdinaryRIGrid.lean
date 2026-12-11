import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Exact monotone-grid estimate for the discrete RI terminal walk -/
namespace SuperPolyChar2.Part55OrdinaryRIGrid

open Set Finset intervalIntegral

noncomputable def inner (r x : ℝ) : ℝ := Real.exp (-r/x)/x^2
noncomputable def outer (r x : ℝ) : ℝ := inner r x * (x/(r-x))

theorem grid_endpoint {a : ℝ} {N : ℕ} {f : ℝ→ℝ}
    (hf : MonotoneOn f (Icc a (a+N))) :
    (∑ j ∈ range (N+1), f (a+j)) ≤ (∫ x in a..a+N, f x) + f (a+N) := by
  rw [sum_range_succ]
  exact add_le_add_left hf.sum_le_integral _

private theorem inner_deriv {r x : ℝ} (hx : x≠0) :
    HasDerivAt (inner r) (Real.exp (-r/x)*(r-2*x)/x^4) x := by
  have exp := (Real.hasDerivAt_exp (-r/x)).comp x
    ((hasDerivAt_const x (-r)).div (hasDerivAt_id x) hx)
  have E := exp.div ((hasDerivAt_id x).pow 2) (pow_ne_zero 2 hx)
  convert E using 1
  · rfl
  · simp only [Pi.pow_apply,Function.comp_apply,id_eq,zero_mul,mul_one,zero_sub,neg_neg,Nat.cast_ofNat]
    norm_num
    field_simp [hx]

/-- The e^(-r/x)/x² kernel is monotone throughout an admitted lower step,
where the upper endpoint is at most half of remaining residual degree. -/
theorem inner_monotone (r : ℝ) : MonotoneOn (inner r) (Ioc 0 (r/2)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 (r/2))
  · intro x hx
    exact (inner_deriv (mem_Ioc.mp hx).1.ne').continuousAt.continuousWithinAt
  · intro x hx
    have hp := (mem_Ioc.mp (interior_subset hx)).1
    exact (inner_deriv hp.ne').differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨p,h⟩ := mem_Ioc.mp (interior_subset hx)
    rw [(inner_deriv p.ne').deriv]
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) (by positivity)

theorem outer_monotone (r : ℝ) : MonotoneOn (outer r) (Ioc 0 (r/3)) := by
  intro x hx y hy hxy
  obtain ⟨xp,xb⟩ := mem_Ioc.mp hx
  obtain ⟨yp,yb⟩ := mem_Ioc.mp hy
  have rp : 0<r := by linarith
  have H := inner_monotone r
    (show x∈Ioc 0 (r/2) from ⟨xp,by linarith⟩)
    (show y∈Ioc 0 (r/2) from ⟨yp,by linarith⟩) hxy
  have Q : x/(r-x) ≤ y/(r-y) := by
    apply (div_le_div_iff₀ (by linarith : 0<r-x) (by linarith : 0<r-y)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hxy rp.le]
  unfold outer
  exact mul_le_mul H Q (by exact div_nonneg xp.le (by linarith)) (by unfold inner; positivity)

end SuperPolyChar2.Part55OrdinaryRIGrid

#print axioms SuperPolyChar2.Part55OrdinaryRIGrid.grid_endpoint
#print axioms SuperPolyChar2.Part55OrdinaryRIGrid.inner_monotone
#print axioms SuperPolyChar2.Part55OrdinaryRIGrid.outer_monotone
