import SuperPolyChar2.Part55OrdinaryRIEnvelope
import SuperPolyChar2.Part55OrdinaryRIDepthGlue
import SuperPolyChar2.Part55OrdinaryRIPhysicalLimit
import SuperPolyChar2.Part55OrdinaryRIContinuumDepth
import SuperPolyChar2.Part55OrdinaryRIFailureLimit

/-! # Induction at each finite Rosser depth and analytic-to-Lean limit bridge -/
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

theorem zero_low_along {h : K[X]} (w : ℕ) (I : ℕ→State h) (b : Bool)
    (zt : Tendsto (fun n=>(I n).z) atTop atTop) :
    Tendsto (fun n=>lowSource b w (I n).R (I n).P) atTop (𝓝 0) := by
  let W := ∑ p∈Part55SwitchSieveAssembly.sievePlaces w h,p.natDegree
  apply tendsto_const_nhds.congr'
  filter_upwards [zt.eventually_ge_atTop (3*W+1)] with n hn
  exact (low_source_vanishes h w (I n).z (I n).R (I n).P (I n).distinct
    (I n).sorted (I n).window (show 3*W<(I n).R by have A:= (I n).domain; omega) b).symm

theorem forcing_along {h : K[X]} (hn : h≠0) (w : ℕ) :
    PathLimit true (forcing (h:=h) w) A := by
  intro I s fit zt st
  have hs : (1:ℝ)≤ s := le_of_tendsto_of_tendsto tendsto_const_nhds st
    (Eventually.of_forall fun n=>ratio_base (I n) true (fit n))
  exact Part55OrdinaryRIFailureLimit.force_tendsto h hn w
    (fun n=>(I n).R) (fun n=>(I n).z) (fun n=>(I n).P) hs zt st
    (Eventually.of_forall fun n=>⟨(I n).distinct,(I n).sorted,(I n).window⟩)

theorem path_add {h : K[X]} {b : Bool} {f g : State h→ℝ} {F G : ℝ→ℝ}
    (hf : PathLimit b f F) (hg : PathLimit b g G) :
    PathLimit b (fun i=>f i+g i) (fun s=>F s+G s) := by
  intro I s fit zt st
  exact (hf I s fit zt st).add (hg I s fit zt st)

theorem common_bound {C D : ℝ} (E : ℝ) (h : E≤ C) {s : ℝ} :
    E*Real.exp (-s)≤ max C D*Real.exp (-s) :=
  mul_le_mul_of_nonneg_right (h.trans (le_max_left _ _)) (Real.exp_pos _).le

/-- Exact finite-depth recursion and true one-step kernels give consecutive
discrete normalized limits, without replacing the labelled sieve. -/
theorem finite_depth {h : K[X]} (hn : h≠0) (w : ℕ) (w1 : 1≤ w) {D : ℝ} (D0 : 0≤ D)
    (coh : ∀ (i : State h) d, w≤ d → d≤ i.z → ∀ pick : K[X]→Prop,
      degreeCoefficient i.P d pick ≤ D*(i.z:ℝ)/(d:ℝ)^2)
    (U V : ℕ→State h→ℝ)
    (u0 : ∀ i,U 0 i=0)
    (vStep : ∀ k i, fitB false i →
      V k i=lowSource false w i.R i.P+row w false (U k) i)
    (uStep : ∀ k i,U (k+1) i=(lowSource true w i.R i.P+forcing w i)+row w true (V k) i)
    (EU : ∀ k,∃ C : ℝ,∀ i : State h, w≤ i.z → |U k i|≤ C*Real.exp (-ratio i))
    (EV : ∀ k,∃ C : ℝ,∀ i : State h, fitB false i → w≤ i.z → |V k i|≤ C*Real.exp (-ratio i)) :
    ∀ k,PathLimit true (U k) (Udepth k) ∧ PathLimit false (V k) (Vdepth k) := by
  have L0 (b : Bool) : PathLimit b (fun i : State h=>lowSource b w i.R i.P) (fun _=>0) := by
    intro I s fit zt st
    exact zero_low_along w I b zt
  have vd (k : ℕ) (main : PathLimit true (U k) (Udepth k)) :
      PathLimit false (V k) (Vdepth k) := by
    obtain ⟨r,R⟩ := EU k
    obtain ⟨ct,c,C⟩ := Udepth_regular k
    let E := max 0 (max r c)
    have E0 : 0≤ E := le_max_left .. 
    have hR : r≤ E := (le_max_left _ _).trans (le_max_right _ _)
    have hC : c≤ E := (le_max_right _ _).trans (le_max_right _ _)
    have tail := path_limit_op hn w w1 false (U k) (Udepth k) main D0 E0 coh
      (fun i _ wi=>(R i wi).trans (mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le))
      (fun s hs=>(C s hs).trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)) ct
    intro I s fit zt st
    have H := (L0 false I s fit zt st).add (tail I s fit zt st)
    simp only [zero_add] at H
    exact H.congr (fun n=>(vStep k (I n) (fit n)).symm)
  intro k
  induction k with
  | zero =>
    have Z : PathLimit true (U 0) (Udepth 0) := by
      intro I s fit zt st
      simpa only [Udepth,u0] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℝ)) atTop (𝓝 0))
    exact ⟨Z,vd 0 Z⟩
  | succ k ih =>
    obtain ⟨r,R⟩ := EV k
    obtain ⟨ct,c,C⟩ := Vdepth_regular k
    let E := max 0 (max r c)
    have E0 : 0≤ E := le_max_left ..
    have hR : r≤ E := (le_max_left _ _).trans (le_max_right _ _)
    have hC : c≤ E := (le_max_right _ _).trans (le_max_right _ _)
    have tail := path_limit_op hn w w1 true (V k) (Vdepth k) ih.2 D0 E0 coh
      (fun i fi wi=>(R i fi wi).trans (mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le))
      (fun s hs=>(C s hs).trans (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)) ct
    have Z : PathLimit true (U (k+1)) (Udepth (k+1)) := by
      intro I s fit zt st
      have H := ((L0 true I s fit zt st).add (forcing_along hn w I s fit zt st)).add (tail I s fit zt st)
      simp only [zero_add] at H
      exact H.congr (fun n=>(uStep k (I n)).symm)
    exact ⟨Z,vd (k+1) Z⟩


end SuperPolyChar2.Part55OrdinaryRIDriverLimit

#print axioms SuperPolyChar2.Part55OrdinaryRIDriverLimit.finite_depth
