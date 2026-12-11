import SuperPolyChar2.Part55OrdinaryRIDriverLimit
import SuperPolyChar2.Part55OrdinaryRISyncCut
import SuperPolyChar2.Part55OrdinaryRIApproxError
import SuperPolyChar2.Part55OrdinaryRILowerEnvelope
import SuperPolyChar2.Part55OrdinaryMainAssembly
import SuperPolyChar2.Part55OrdinaryCalibrationEnvelope
import SuperPolyChar2.Part55OrdinaryCalibrationClassical

/-! # Profiles of the exact, unpresieved ordinary tables -/
namespace SuperPolyChar2.Part55OrdinaryRIProfile

open Filter Polynomial
open Part55OrdinaryRIWalk Part55OrdinaryRIWindows Part55OrdinaryRIOneStep
open Part55OrdinaryRIPhysicalChild Part55OrdinaryRIDriverLimit Part55OrdinaryRIPhysicalLimit
open Part55OrdinaryRITransitions Part55OrdinaryRIActualRecurrence Part55OrdinaryRIActualSource
open Part55OrdinaryRIEnvelope Part55OrdinaryRISyncCut Part55OrdinaryRILowerEnvelope
open Part55OrdinaryRIClassicalTail Part55OrdinaryActualTables Part55OrdinaryMainAssembly
open scoped Topology Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000

theorem full_forcing (h : K[X]) (hn : h≠0) :
    ∀ w : ℕ, 1≤ w → ∃ A : ℝ, 0≤ A ∧ ∀ i : State h,
      Real.exp (ratio i)*forcing w i≤ A := by
  intro w _
  obtain ⟨A,A0,B⟩ := Part55OrdinaryRIFailureActual.force_weighted_bound h hn w
  exact ⟨A,A0,fun i=>B i.z i.R i.zpos i.domain i.P i.distinct i.sorted i.window⟩

private noncomputable def use_start (h : K[X]) (b : Bool) (R Z : ℕ) : State h := by
  let r := if b then 1 else 2
  by_cases H : 1≤ Z ∧ r*Z≤ R
  · have Q : Z≤ R := by cases b <;> simp [r] at H <;> omega
    exact ⟨Z,R,places Z h,H.1,Q,places_nodup _ _,places_sorted _ _,start_window _ _⟩
  · exact ⟨1,r,places 1 h,le_rfl,by cases b <;> decide,
      places_nodup _ _,places_sorted _ _,start_window _ _⟩

private theorem start_fit (h : K[X]) (b : Bool) (R Z : ℕ) : fitB b (use_start h b R Z) := by
  let r : ℕ := if b then 1 else 2
  by_cases H : 1≤ Z ∧ r*Z≤ R
  · dsimp only [use_start]
    rw [dite_eq_left H]
    exact H.2
  · dsimp only [use_start]
    rw [dite_eq_right H]
    change r*1≤ r
    simp

theorem profiles_from_paths (h : K[X])
    (u : PathLimit true (fun i : State h=>upEval i.R i.P) U)
    (v : PathLimit false (fun i : State h=>lowEval i.R i.P) V) :
    ProfileLimits h := by
  constructor
  · intro R Z s _ zt fit st
    let I (n : ℕ) := use_start h true (R n) (Z n)
    have E : ∀ᶠ n in atTop, (I n).z=Z n ∧ (I n).R=R n ∧ (I n).P=places (Z n) h := by
      filter_upwards [fit] with n H
      dsimp [I,use_start]
      rw [dite_eq_left (by simpa using H)]
      exact ⟨rfl,rfl,rfl⟩
    have Z' := zt.congr' (E.mono fun _ hh=>hh.1.symm)
    have s' : Tendsto (fun n=>ratio (I n)) atTop (𝓝 s) :=
      st.congr' (E.mono fun n hh=>by
        change ((R n:ℝ)/Z n) = (((I n).R:ℝ)/(I n).z)
        rw [hh.2.1,hh.1])
    apply (u I s (fun n=>start_fit _ _ _ _) Z' s').congr'
    exact E.mono (fun n hh=>by
      change upEval (I n).R (I n).P=upEval (R n) (places (Z n) h)
      rw [hh.2.1,hh.2.2])
  · intro R Z s _ zt fit st
    let I (n : ℕ) := use_start h false (R n) (Z n)
    have E : ∀ᶠ n in atTop, (I n).z=Z n ∧ (I n).R=R n ∧ (I n).P=places (Z n) h := by
      filter_upwards [fit] with n H
      dsimp [I,use_start]
      rw [dite_eq_left (by simpa using H)]
      exact ⟨rfl,rfl,rfl⟩
    have Z' := zt.congr' (E.mono fun _ hh=>hh.1.symm)
    have s' : Tendsto (fun n=>ratio (I n)) atTop (𝓝 s) :=
      st.congr' (E.mono fun n hh=>by
        change ((R n:ℝ)/Z n) = (((I n).R:ℝ)/(I n).z)
        rw [hh.2.1,hh.1])
    apply (v I s (fun n=>start_fit _ _ _ _) Z' s').congr'
    exact E.mono (fun n hh=>by
      change lowEval (I n).R (I n).P=lowEval (R n) (places (Z n) h)
      rw [hh.2.1,hh.2.2])

theorem profile_limits_of_classical (h : K[X]) (hn : h≠0) {C : ℝ} (C0 : 0≤ C)
    (CU : ∀ s≥(1:ℝ), |U s|≤ C*Real.exp (-s))
    (CV : ∀ s≥(2:ℝ), |V s|≤ C*Real.exp (-s)) :
    ProfileLimits h := by
  obtain ⟨minCut,_,env⟩ := actual_degree_envelope h hn
  obtain ⟨w,w1,wmin,B,B0,upperE⟩ := cutoff_geometry h hn (full_forcing h hn) minCut
  let A : ℝ := 10001/10000
  have A0 : 0≤ A := by dsimp [A]; norm_num
  have coh (i : State h) (d : ℕ) (dw : w≤ d) (dz : d≤ i.z) :=
    env d i.z (wmin.trans dw) dz i.P i.distinct i.sorted i.window
  let u := Part55OrdinaryRIApproxRecurrence.upperApprox (h:=h) w w1
  let v := Part55OrdinaryRIApproxRecurrence.lowerApprox (h:=h) w w1
  have eU (k : ℕ) (i : State h) (wi : w≤ i.z) :
      |upEval i.R i.P-u k i|≤(993/1000:ℝ)^k*B*radius i :=
    by
      change |upEval i.R i.P-(walk w w1 h).approximant k i|≤ _
      rw [abs_of_nonneg (upperE k i wi).1]
      exact (upperE k i wi).2
  have uB (k : ℕ) (i : State h) (wi : w≤ i.z) : |u k i|≤(2*B)*radius i := by
    have p := upperE 0 i wi
    simp only [Part55OrdinaryRILabelledTail.Walk.approximant,sub_zero,pow_zero,one_mul] at p
    have q := eU k i wi
    have D : (993/1000:ℝ)^k≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    have pp := mul_le_mul_of_nonneg_right D (show 0≤ B*radius i from mul_nonneg B0 (Real.exp_pos _).le)
    calc
      _ = |upEval i.R i.P-(upEval i.R i.P-u k i)| := by
        rw [show upEval i.R i.P-(upEval i.R i.P-u k i)=u k i by ring]
      _ ≤ |upEval i.R i.P|+|upEval i.R i.P-u k i| := abs_sub _ _
      _ ≤ B*radius i+(993/1000:ℝ)^k*B*radius i := add_le_add (by rw [abs_of_nonneg p.1]; exact p.2) q
      _ ≤ (2*B)*radius i := by nlinarith only [pp]
  obtain ⟨L,L0,LB⟩ := low_source_bounded h w
  have LB' (i : State h) : |lowSource false w i.R i.P|≤ L*radius i := by
    have X := LB i.z i.R i.zpos i.domain i.P i.distinct i.sorted i.window false
    have Y : |lowSource false w i.R i.P|≤ L/Real.exp ((i.R:ℝ)/i.z) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr (by rw [mul_comm]; exact X)
    simpa only [radius,Real.exp_neg,div_eq_mul_inv] using Y
  have vB (k : ℕ) (i : State h) (fit : fitB false i) (wi : w≤ i.z) :
      |v k i|≤(L+2*A*(2*B)*Real.exp 1)*radius i := by
    have S := lower_row_bound w w1 i wi fit (u k) A0 (by positivity : 0≤2*B) (coh i)
      (fun j _ wj=>uB k j wj)
    change |lowSource false w i.R i.P+row w false (u k) i|≤_
    exact (abs_add_le _ _).trans ((add_le_add (LB' i) S).trans_eq (by ring))
  have F := finite_depth hn w w1 A0 coh u v (fun _=>rfl) (fun _ _ _=>rfl)
    (Part55OrdinaryRIApproxRecurrence.upper_succ w w1)
    (fun k=>⟨2*B,fun i wi=>uB k i wi⟩)
    (fun k=>⟨L+2*A*(2*B)*Real.exp 1,fun i fit wi=>vB k i fit wi⟩)
  have eV (k : ℕ) (i : State h) (fit : fitB false i) (wi : w≤ i.z) :
      |lowEval i.R i.P-v k i|≤(993/1000:ℝ)^k*(2*A*B*Real.exp 1)*radius i := by
    have S := Part55OrdinaryRIApproxError.lower_error w w1 k i wi fit
      A0 (by positivity : 0≤(993/1000:ℝ)^k*B) (coh i) (fun j wj=>eU k j wj)
    exact S.trans_eq (by ring)
  have G := exact_depth w u v (fun k=>(F k).1) (fun k=>(F k).2) C0 B0
    (by positivity : 0≤2*A*B*Real.exp 1) CU CV eU eV
  exact profiles_from_paths h G.1 G.2

/-- The ordinary unpresieved tables have the genuine classical normalized
linear-sieve profiles on every moving compact ratio window. -/
theorem profile_limits (h : K[X]) (hn : h≠0) : ProfileLimits h := by
  obtain ⟨_,_,H⟩ := Part55OrdinaryCalibrationEnvelope.actual_envelopes (K:=K)
  obtain ⟨C,C0,U,V⟩ := Part55OrdinaryCalibrationClassical.classical_full_envelopes H
  exact profile_limits_of_classical h hn C0 U V

end SuperPolyChar2.Part55OrdinaryRIProfile

#print axioms SuperPolyChar2.Part55OrdinaryRIProfile.profile_limits_of_classical

#print axioms SuperPolyChar2.Part55OrdinaryRIProfile.profile_limits
