import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Exact change of variables for the limiting first-choice Rosser kernel -/
namespace SuperPolyChar2.Part55OrdinaryRIKernelSubstitution
open MeasureTheory Set
noncomputable section

theorem kernel_subst {s B : ℝ} (sp : 0<s) (Bp : 0<B) (f : ℝ → ℝ) :
    (∫ t in Ioc 0 B, f (s/t-1)/t^2) = (∫ x in Ioi (s/B-1), f x)/s := by
  let a := fun t : ℝ=>s/t-1
  let a' := fun t : ℝ=> -s/t^2
  have D : ∀ t ∈ Ioo (0:ℝ) B, HasDerivWithinAt a (a' t) (Ioo 0 B) t := by
    intro t ht
    have p : 0<t := ht.1
    have Z : HasDerivAt a (a' t) t := by
      simpa [a,a'] using (((hasDerivAt_const t s).div (hasDerivAt_id t) p.ne').sub_const 1)
    exact Z.hasDerivWithinAt
  have I : InjOn a (Ioo (0:ℝ) B) := by
    intro u hu v hv E
    have up : 0<u := hu.1
    have vp : 0<v := hv.1
    have e : s/u=s/v := by dsimp [a] at E; linarith only [E]
    exact (mul_left_cancel₀ sp.ne' ((div_eq_div_iff up.ne' vp.ne').mp e)).symm
  have image : a '' Ioo (0:ℝ) B = Ioi (s/B-1) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      apply mem_Ioi.mpr
      exact sub_lt_sub_right (div_lt_div_of_pos_left sp ht.1 ht.2) 1
    · intro hx
      have X : s/B-1<x := hx
      have xp : 0<x+1 := by linarith [div_pos sp Bp]
      let t := s/(x+1)
      have tp : 0<t := div_pos sp xp
      have tB : t<B := by
        apply (div_lt_iff₀ xp).mpr
        have h : s/B<x+1 := by linarith
        simpa only [mul_comm] using (div_lt_iff₀ Bp).mp h
      refine ⟨t,⟨tp,tB⟩,?_⟩
      dsimp [a,t]
      field_simp [sp.ne',xp.ne']
      ring
  have E := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo D I f
  rw [image] at E
  have E' : (∫ t in Ioo (0:ℝ) B, |a' t| • f (a t)) =
      ∫ t in Ioo (0:ℝ) B, s*(f (s/t-1)/t^2) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have tp : 0<t := ht.1
    dsimp [a,a',smul_eq_mul]
    rw [abs_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos sp) (pow_pos tp 2))]
    ring
  rw [E',integral_const_mul] at E
  rw [integral_Ioc_eq_integral_Ioo,E]
  field_simp [sp.ne']

theorem cutoff_kernel {s b : ℝ} (sp : 0<s) (hb : 0≤b) (f : ℝ → ℝ) :
    (∫ t in Ioc 0 (min 1 (s/(b+1))), f (s/t-1)/t^2) =
      (∫ x in Ioi (max b (s-1)), f x)/s := by
  have Bp : 0<b+1 := by linarith
  rw [kernel_subst sp (lt_min (by norm_num) (div_pos sp Bp))]
  have H : s/min 1 (s/(b+1))-1=max b (s-1) := by
    by_cases h : s/(b+1) ≤ 1
    · rw [min_eq_right h,max_eq_left (by linarith [(div_le_one Bp).mp h])]
      field_simp [sp.ne',Bp.ne']; ring
    · have hh : 1 ≤ s/(b+1) := le_of_not_ge h
      rw [min_eq_left hh,div_one,max_eq_right (by
        have h' := (le_div_iff₀ Bp).mp hh
        linarith)]
  rw [H]

end
end SuperPolyChar2.Part55OrdinaryRIKernelSubstitution

#print axioms SuperPolyChar2.Part55OrdinaryRIKernelSubstitution.cutoff_kernel
