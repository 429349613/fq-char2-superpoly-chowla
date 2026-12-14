import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import SuperPolyChar2.Part63S86CollarL2Core
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! The actual real compact kernels used in S86. We do not require
Gevrey estimates for Case 2; their Schwartz moments suffice. -/

namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46h1
open scoped Classical Topology ContDiff
noncomputable section

def collarPsi (s : ℝ) : ℝ := -s*(1-Real.smoothTransition (|s|-1))

theorem collarPsi_compact : HasCompactSupport collarPsi := by
  apply HasCompactSupport.intro (K:=Set.Icc (-2:ℝ) 2) isCompact_Icc
  intro t ht
  have ha : 2 ≤ |t| := by
    by_contra! bad
    have b := abs_lt.mp bad
    exact ht ⟨b.1.le,b.2.le⟩
  unfold collarPsi
  rw [Real.smoothTransition.one_of_one_le (by linarith only [ha]),sub_self,mul_zero]

theorem collarPsi_smooth : ContDiff ℝ ∞ collarPsi := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : t=0
  · subst t
    have linear : ContDiffAt ℝ ∞ (fun t : ℝ => -t) 0 := by fun_prop
    apply linear.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0<(1:ℝ) by norm_num)] with t ht
    have h : |t|<1 := by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht
    unfold collarPsi
    rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h]),sub_zero,mul_one]
  · unfold collarPsi
    have abs : ContDiffAt ℝ ∞ (fun s : ℝ => |s|) t := contDiffAt_abs ht
    have neg : ContDiffAt ℝ ∞ (fun s : ℝ => -s) t := by fun_prop
    have hsm : ContDiffAt ℝ ∞ (fun s : ℝ => Real.smoothTransition (|s|-1)) t :=
      Real.smoothTransition.contDiffAt.comp t (abs.sub contDiffAt_const)
    exact neg.mul (contDiffAt_const.sub hsm)

private theorem compact_realToComplex {f : ℝ→ℝ} (hc : HasCompactSupport f)
    (hs : ContDiff ℝ ∞ f) :
    ∃ g : SchwartzMap ℝ ℂ, (g : ℝ→ℂ) = fun t => (f t:ℂ) := by
  have hh : HasCompactSupport (fun t => (f t:ℂ)) := by
    unfold HasCompactSupport tsupport Function.support at hc ⊢
    simpa only [Complex.ofReal_ne_zero] using hc
  have hs' : ContDiff ℝ ∞ (fun t => (f t:ℂ)) := Complex.ofRealCLM.contDiff.comp hs
  exact ⟨hh.toSchwartzMap hs',rfl⟩

def collarSchwartz : SchwartzMap ℝ ℂ :=
  (compact_realToComplex collarPsi_compact collarPsi_smooth).choose

theorem collarSchwartz_apply (u : ℝ) : collarSchwartz u = (collarPsi u:ℂ) :=
  congrFun (compact_realToComplex collarPsi_compact collarPsi_smooth).choose_spec u

/-- The concrete fixed smooth upper splice. Its left extension to
negative arguments is explicit, so its reflected argument is Schwartz. -/
def splice (u : ℝ) : ℝ :=
  (1/2-u)*Real.smoothTransition (u+1)*
    Real.smoothTransition (((4993:ℝ)/10000-u)*5000)

theorem splice_smooth : ContDiff ℝ ∞ splice := by
  unfold splice
  have c : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact (show ContDiff ℝ ∞ (fun u : ℝ => 1/2-u) by fun_prop).mul
    (c.comp (show ContDiff ℝ ∞ (fun u : ℝ=>u+1) by fun_prop)) |>.mul
      (c.comp (show ContDiff ℝ ∞ (fun u : ℝ => (((4993:ℝ)/10000-u)*5000)) by fun_prop))

theorem splice_compact : HasCompactSupport splice := by
  apply HasCompactSupport.intro (K:=Set.Icc (-1:ℝ) ((4993:ℝ)/10000)) isCompact_Icc
  intro u hu
  unfold splice
  by_cases h : u≤-1
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h]),mul_zero,zero_mul]
  · have ht : (4993:ℝ)/10000 < u := by
      by_contra! H
      exact hu ⟨(lt_of_not_ge h).le,H⟩
    rw [Real.smoothTransition.zero_of_nonpos (x:=((4993:ℝ)/10000-u)*5000) (by linarith only [ht]),mul_zero]

theorem splice_left {u : ℝ} (u0 : 0≤u) (u1 : u≤(4991:ℝ)/10000) :
    splice u=1/2-u := by
  rw [splice,Real.smoothTransition.one_of_one_le (by linarith only [u0]),
    Real.smoothTransition.one_of_one_le (by linarith only [u1]),mul_one,mul_one]

theorem splice_right {u : ℝ} (u0 : (4993:ℝ)/10000≤u) :
    splice u=0 := by
  rw [splice,Real.smoothTransition.zero_of_nonpos (x:=((4993:ℝ)/10000-u)*5000) (by linarith only [u0]),mul_zero]

def spliceReverse (t : ℝ) : ℝ := splice (1-t)

theorem spliceReverse_compact : HasCompactSupport spliceReverse := by
  apply HasCompactSupport.intro (K:=Set.Icc (1-(4993:ℝ)/10000) 2) isCompact_Icc
  intro t ht
  unfold spliceReverse splice
  by_cases h : 2≤t
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h]),mul_zero,zero_mul]
  · have hS : t<1-(4993:ℝ)/10000 := by
      by_contra! H
      exact ht ⟨H,(lt_of_not_ge h).le⟩
    rw [Real.smoothTransition.zero_of_nonpos (x:=((4993:ℝ)/10000-(1-t))*5000) (by linarith only [hS]),mul_zero]

theorem spliceReverse_smooth : ContDiff ℝ ∞ spliceReverse :=
  splice_smooth.comp (show ContDiff ℝ ∞ (fun t : ℝ => 1-t) by fun_prop)

def spliceSchwartz : SchwartzMap ℝ ℂ :=
  (compact_realToComplex spliceReverse_compact spliceReverse_smooth).choose

theorem spliceSchwartz_apply (u : ℝ) : spliceSchwartz u = (splice (1-u):ℂ) :=
  congrFun (compact_realToComplex spliceReverse_compact spliceReverse_smooth).choose_spec u

/-- Exact finite normalization: S86.kernel(1/δ,n,d) = δψ((d−n/2)/(δn)). -/
theorem actual_kernel_eq {n d : ℕ} (hn : 0<n) (hdn : d≤n) {δ : ℝ} (hd : 0<δ) :
    S86.kernel (1/δ) n d = δ * collarPsi (((d:ℝ)-n/2)/(δ*n)) := by
  let s := ((d:ℝ)-n/2)/(δ*n)
  have nr : 0<(n:ℝ) := by exact_mod_cast hn
  have e1 : (1/2-(d:ℝ)/n)*(1/δ)-1 = -s-1 := by unfold s; field_simp; ring
  have e2 : (1/2-((n-d:ℕ):ℝ)/n)*(1/δ)-1 = s-1 := by
    rw [Nat.cast_sub hdn]; unfold s; field_simp; ring
  have w2 : halfWeight n (n-d) = max 0 ((d:ℝ)-n/2) := by
    unfold halfWeight
    rw [Nat.cast_sub hdn]
    congr 1
    ring
  change S86.kernel (1/δ) n d = δ*collarPsi s
  simp only [S86.kernel,S86.shoulder,s86SmoothDegreeWeight]
  rw [e1,e2,w2]
  unfold halfWeight collarPsi
  by_cases he : (d:ℝ)≤n/2
  · have hs : s≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [he]) (by positivity)
    rw [max_eq_right (by linarith only [he] : (0:ℝ)≤n/2-d),
      max_eq_left (sub_nonpos.mpr he),abs_of_nonpos hs]
    have hf : -(s:ℝ)*δ = ((n:ℝ)/2-d)/n := by unfold s; field_simp; ring
    rw [←mul_assoc δ (-s), mul_comm δ (-s), hf]
    ring
  · have hg : (n:ℝ)/2≤d := le_of_not_ge he
    have hs : 0≤s := div_nonneg (by linarith only [hg]) (by positivity)
    rw [max_eq_left (sub_nonpos.mpr hg),max_eq_right (sub_nonneg.mpr hg),abs_of_nonneg hs]
    have hf : -(s:ℝ)*δ = ((n:ℝ)/2-d)/n := by unfold s; field_simp; ring
    rw [←mul_assoc δ (-s), mul_comm δ (-s), hf]
    ring

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.collarPsi_smooth
#print axioms SuperPolyChar2.Part63.S86CaseTwo.spliceReverse_smooth
#print axioms SuperPolyChar2.Part63.S86CaseTwo.actual_kernel_eq
