import SuperPolyChar2.Part55OrdinaryCalibrationUpper
import SuperPolyChar2.Part55OrdinaryCalibrationClassical

/-! # Lower one-step envelope and actual classical calibration closure -/
namespace SuperPolyChar2.Part55OrdinaryCalibrationEnvelope
open Finset Filter Polynomial
open Part55OrdinaryCalibrationWindow Part55OrdinaryCalibrationPair
open Part55OrdinaryCalibrationRecurrence Part55OrdinaryCalibrationWalk
open Part55OrdinaryCalibrationSource Part55OrdinaryCalibrationUpper
open Part55OrdinaryRITransitions Part55OrdinaryRIHighContract
open Part55SwitchProfile Part55OrdinaryRINormalized
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option maxHeartbeats 1300000

private theorem lower_exp_dom {w z : ℕ} (w2 : 2≤w) (R : ℝ)
    {P : List K[X]} (W : IsAllWindow z P)
    (sort : P.Pairwise (fun x y=>y.natDegree≤x.natDegree)) :
    highLowerExp₀ w z R P≤highLowerExp w z R (P.filter keep) := by
  have eq : P.toFinset.filter (fun p=>p.natDegree∈Icc w z) =
      (P.filter keep).toFinset.filter (fun p=>p.natDegree∈Icc w z) := by
    ext p
    simp only [mem_filter,List.mem_toFinset,List.mem_filter]
    constructor
    · rintro ⟨hp,hd⟩
      exact ⟨List.mem_filter.mp (high_child W sort hp (w2.trans (mem_Icc.mp hd).1)).1,hd⟩
    · rintro ⟨⟨hp,_⟩,hd⟩
      exact ⟨hp,hd⟩
  unfold highLowerExp₀ highLowerExp
  rw [←eq]
  refine sum_le_sum (fun p hp => ?_)
  exact mul_le_mul_of_nonneg_right (wt₀_le_shifted W sort
    (List.mem_toFinset.mp (mem_filter.mp hp).1) (w2.trans (mem_Icc.mp (mem_filter.mp hp).2).1))
    (Real.exp_pos _).le

theorem lower_uniform :
    ∃ C : ℝ, 0≤C ∧ ∃ w : ℕ, ∀ i : State K, w≤ i.z → 2*i.z≤ i.R →
      lowEval i.R i.P ≤ C*radius i := by
  obtain ⟨A,A0,AH⟩ := upper_uniform (K:=K)
  obtain ⟨w,w100,W⟩ := actual_degree_envelope (1:K[X]) one_ne_zero
  obtain ⟨B,B0,BH⟩ := low_source₀_bounded (K:=K) w
  have w2 : 2≤w := by omega
  let α : ℝ := 10001/10000
  have a0 : 0≤α := by norm_num [α]
  let C := B+A*(α*Real.exp 1*2)
  refine ⟨C,by dsimp [C]; positivity,w,?_⟩
  intro i iz iR
  have Zp : (0:ℝ)< i.z := by exact_mod_cast (show 0< i.z by have := i.zpos; omega)
  have Z1 : (1:ℝ)≤ i.z := by exact_mod_cast i.zpos
  have Q : 2≤(i.R:ℝ)/i.z := (le_div_iff₀ Zp).mpr (by exact_mod_cast iR)
  have q0 : 0<(i.R:ℝ)/i.z := by linarith
  have hrec := low_actual_recurrence w i.R i.P i.distinct i.sorted (fun p hp=>(g_bounds i hp).2)
  rw [hrec]
  have bL := BH i.z i.R i.zpos i.domain i.P i.distinct i.sorted i.window false
  have b0 := low_source₀_nonneg w i.z i.R i.P i.sorted i.window false
  change 0≤lowSource false w i.R i.P at b0
  change Real.exp ((i.R:ℝ)/i.z)*|lowSource false w i.R i.P| ≤ B at bL
  rw [abs_of_nonneg b0,mul_comm] at bL
  have low : lowSource false w i.R i.P≤B*radius i := by
    have t := (le_div_iff₀ (Real.exp_pos ((i.R:ℝ)/i.z))).mpr bL
    simpa only [radius,Real.exp_neg,div_eq_mul_inv] using t
  have high :
      (∑ p∈highs w i.P, wt₀ i.P p*upEval (i.R-p.natDegree) (after p i.P))≤
        A*highLowerExp₀ w i.z i.R i.P := by
    have eq : highs w i.P =
        i.P.toFinset.filter (fun p=>p.natDegree∈Icc w i.z) := by
      ext p
      simp only [highs,mem_filter,List.mem_toFinset,mem_Icc]
      constructor
      · rintro ⟨hp,hw⟩
        exact ⟨hp,hw,(suffix_data i hp).1⟩
      · rintro ⟨hp,hw,_⟩
        exact ⟨hp,hw⟩
    unfold highLowerExp₀
    rw [←eq,mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨mem,big⟩ := in_highs hp
    have data := suffix_data i mem
    have nz : 1≤p.natDegree := by omega
    have a : p.natDegree≤ i.R-p.natDegree := by have d:=data.1; omega
    let j : State K := ⟨p.natDegree,i.R-p.natDegree,after p i.P,nz,a,
      data.2.1,data.2.2.1,data.2.2.2.1⟩
    have U := AH j
    change upEval (i.R-p.natDegree) (after p i.P)≤
      A*Real.exp (-((↑(i.R-p.natDegree):ℝ)/(p.natDegree:ℝ))) at U
    rw [Nat.cast_sub (by have d:=data.1; omega),←neg_div] at U
    exact (mul_le_mul_of_nonneg_left U (wt₀_nonneg i.window mem)).trans_eq (by ring)
  have B1 := high_lower_envelope (h:=(1:K[X])) (show 1≤w by omega) iz
    (show 2*(i.z:ℝ)≤ i.R by exact_mod_cast iR) a0 (i.P.filter keep) (filter_window i.window)
      (fun d hw hz pick=> W d i.z hw hz _ (i.distinct.filter _)
        (i.sorted.sublist List.filter_sublist) (filter_window i.window) pick)
  have B2 : 1/((i.R:ℝ)/i.z)+1/(i.z:ℝ) ≤ 2 := by
    have e1 : 1/((i.R:ℝ)/i.z)≤1 := (div_le_one q0).mpr (by linarith)
    have e2 : 1/(i.z:ℝ)≤1 := (div_le_one Zp).mpr Z1
    linarith
  have B3 := (lower_exp_dom w2 (i.R:ℝ) i.window i.sorted).trans B1
  have high' : A*highLowerExp₀ w i.z i.R i.P≤ A*(α*Real.exp 1*2)*radius i := by
    have nr : 0≤α*Real.exp 1*Real.exp (-(i.R:ℝ)/i.z) :=
      mul_nonneg (mul_nonneg a0 (Real.exp_pos _).le) (Real.exp_pos _).le
    have V := B3.trans (mul_le_mul_of_nonneg_left B2 nr)
    refine (mul_le_mul_of_nonneg_left V A0).trans_eq ?_
    unfold radius
    rw [neg_div]
    ring
  exact (add_le_add low (high.trans high')).trans_eq (by dsimp [C]; ring)

/-- Actual unshifted two-sided local envelope, with a common constant on
all late cutoffs and all residual levels at least twice the cutoff. -/
theorem actual_envelopes :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ z : ℕ in atTop, ∀ D : ℕ, 2*z≤D →
      lower natDegree residueRecip D 0 (Part55OrdinaryCalibrationTables.places K z)≤
        C*Real.exp (-(D:ℝ)/(z:ℝ)) ∧
      upper natDegree residueRecip D 0 (Part55OrdinaryCalibrationTables.places K z)≤
        C*Real.exp (-(D:ℝ)/(z:ℝ)) := by
  obtain ⟨A,A0,U⟩ := upper_uniform (K:=K)
  obtain ⟨B,B0,w,L⟩ := lower_uniform (K:=K)
  refine ⟨A+B,add_nonneg A0 B0,?_⟩
  filter_upwards [eventually_ge_atTop (max 1 w)] with z hz D hD
  let P := Part55OrdinaryCalibrationTables.places K z
  let i : State K := ⟨z,D,P,(le_max_left _ _).trans hz,by omega,
    Part55OrdinaryCalibrationTables.places_nodup z,
    Part55OrdinaryCalibrationTables.places_sorted z,start_window z⟩
  constructor
  · have h := L i ((le_max_right _ _).trans hz) hD
    rw [neg_div]
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · have h := U i
    rw [neg_div]
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

end
end SuperPolyChar2.Part55OrdinaryCalibrationEnvelope
#print axioms SuperPolyChar2.Part55OrdinaryCalibrationEnvelope.actual_envelopes



