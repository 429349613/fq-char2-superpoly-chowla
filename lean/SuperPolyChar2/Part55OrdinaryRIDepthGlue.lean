import SuperPolyChar2.Part55OrdinaryRIEnvelope
import SuperPolyChar2.Part55OrdinaryRIPhysicalLimit
import SuperPolyChar2.Part55OrdinaryRIContinuumDepth
import SuperPolyChar2.Part55OrdinaryRIFailureLimit

/-! # The exact profile limit from two independent geometric tails -/
namespace SuperPolyChar2.Part55OrdinaryRIDriverLimit

open Filter Polynomial Set
open Part55OrdinaryRIWalk Part55OrdinaryRIOneStep Part55OrdinaryRIPhysicalChild
open Part55OrdinaryRIPhysicalLimit Part55OrdinaryRIContinuumDepth
open Part55OrdinaryRIEnvelope Part55OrdinaryRIActualRecurrence Part55OrdinaryRIActualSource
open Part55OrdinaryRITransitions Part55OrdinaryRITruncationLimit
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

/-- Combine the two true depth limits with their analytic and discrete
geometric errors; the limiting profiles here are the actual Dickman–
Buchstab functions, not abstract f/F hypotheses. -/
theorem exact_depth {h : K[X]} (w : ℕ) (u v : ℕ→State h→ℝ)
    (DU : ∀ k,PathLimit true (u k) (Udepth k))
    (DV : ∀ k,PathLimit false (v k) (Vdepth k))
    {C B₁ B₂ : ℝ} (C0 : 0≤ C) (B10 : 0≤ B₁) (B20 : 0≤ B₂)
    (CU : ∀ s≥(1:ℝ), |Part55OrdinaryRIClassicalTail.U s|≤ C*Real.exp (-s))
    (CV : ∀ s≥(2:ℝ), |Part55OrdinaryRIClassicalTail.V s|≤ C*Real.exp (-s))
    (EU : ∀ k (i : State h),w≤ i.z →
      |upEval i.R i.P-u k i|≤(993/1000:ℝ)^k*B₁*radius i)
    (EV : ∀ k (i : State h),fitB false i → w≤ i.z →
      |lowEval i.R i.P-v k i|≤(993/1000:ℝ)^k*B₂*radius i) :
    PathLimit true (fun i : State h=>upEval i.R i.P) Part55OrdinaryRIClassicalTail.U ∧
    PathLimit false (fun i : State h=>lowEval i.R i.P) Part55OrdinaryRIClassicalTail.V := by
  have da : Tendsto (fun k : ℕ=>(993/1000:ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ca : Tendsto (fun k : ℕ=>(991/1000:ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have rad (i : State h) : radius i≤1 := by
    have q : 0≤ratio i := by unfold ratio; positivity
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr q)
  have E := geometric_error C0 CU CV
  constructor
  · intro I s fit zt st
    have s1 : (1:ℝ)≤ s := le_of_tendsto_of_tendsto tendsto_const_nhds st
      (Eventually.of_forall (fun n=>ratio_base (I n) true (fit n)))
    have c1 : Tendsto (fun k=>C*(991/1000:ℝ)^k) atTop (𝓝 0) :=
      by simpa only [mul_zero] using ca.const_mul C
    have d1 : Tendsto (fun k=>(993/1000:ℝ)^k*B₁) atTop (𝓝 0) :=
      by simpa only [zero_mul] using da.mul_const B₁
    apply tendsto_of_truncations (fun k=>DU k I s fit zt st) d1 c1
    · intro k
      filter_upwards [zt.eventually_ge_atTop w] with n wn
      rw [Real.dist_eq]
      exact (EU k (I n) wn).trans (mul_le_of_le_one_right (by positivity) (rad (I n)))
    · intro k
      rw [Real.dist_eq,abs_sub_comm]
      exact ((E k).1 s s1).trans
        (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith)))
  · intro I s fit zt st
    have s2 : (2:ℝ)≤ s := le_of_tendsto_of_tendsto tendsto_const_nhds st
      (Eventually.of_forall (fun n=>ratio_base (I n) false (fit n)))
    have c2 : Tendsto (fun k=>C*(991/1000:ℝ)^k*Real.exp 1) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_mul] using (ca.const_mul C).mul_const (Real.exp 1)
    have d2 : Tendsto (fun k=>(993/1000:ℝ)^k*B₂) atTop (𝓝 0) :=
      by simpa only [zero_mul] using da.mul_const B₂
    apply tendsto_of_truncations (fun k=>DV k I s fit zt st) d2 c2
    · intro k
      filter_upwards [zt.eventually_ge_atTop w] with n wn
      rw [Real.dist_eq]
      exact (EV k (I n) (fit n) wn).trans (mul_le_of_le_one_right (by positivity) (rad (I n)))
    · intro k
      rw [Real.dist_eq,abs_sub_comm]
      apply ((E k).2 s s2).trans
      apply (div_le_self (by positivity) (by linarith : 1≤ s)).trans
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))

end SuperPolyChar2.Part55OrdinaryRIDriverLimit

#print axioms SuperPolyChar2.Part55OrdinaryRIDriverLimit.exact_depth
