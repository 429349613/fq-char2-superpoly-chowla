import SuperPolyChar2.Part55OrdinaryCalibrationForcing
import SuperPolyChar2.Part55OrdinaryCalibrationSource

/-! # Full geometric upper calibration bound for the unshifted sieve -/
namespace SuperPolyChar2.Part55OrdinaryCalibrationUpper
open Finset Polynomial Filter
open Part55OrdinaryCalibrationWalk Part55OrdinaryCalibrationRecurrence
open Part55OrdinaryCalibrationPair Part55OrdinaryCalibrationWindow
open Part55OrdinaryCalibrationForcing Part55OrdinaryCalibrationSource
open Part55OrdinaryRITransitions Part55OrdinaryRINormalized Part55OrdinaryRosserMass
open Part55SwitchProfile Part55UniversalMertens Part55OrdinaryRILabelledTail
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option maxHeartbeats 1600000

private theorem all_mono {i j : ℕ} (ij : i≤j) : allPlaces K i⊆allPlaces K j := by
  intro q hq
  obtain ⟨m,r,d⟩ := mem_allPlaces.mp hq
  exact mem_allPlaces.mpr ⟨m,r,d.trans_le ij⟩

private theorem wts_bound (i : State K) (Z : ℕ) (iz : i.z+1≤ Z)
    (p : K[X]) (hp : p∈i.P) : wt₀ i.P p ≤ 1/universalMertensProduct K Z := by
  have S := suffix_data i hp
  have G (q : K[X]) (hq : q∈after p i.P) := g_bounds i (S.2.2.2.2.2 q hq)
  have Epos : 0≤euler residueRecip (after p i.P) :=
    (euler_pos_of_lt_one _ (fun q hq=>(G q hq).2)).le
  have Ev : euler residueRecip (after p i.P) ≤ 1 :=
    (Part55OrdinaryRIActualSource.prod_unit_bound _ _
      (fun q hq=>⟨sub_nonneg.mpr (G q hq).2.le,sub_le_self _ (G q hq).1⟩)).2
  have sub : i.P.toFinset⊆allPlaces K Z := fun q hq=>all_mono iz (i.window.2 hq)
  have den : universalMertensProduct K Z≤ euler residueRecip i.P := by
    unfold universalMertensProduct euler
    rw [←List.prod_toFinset _ i.distinct]
    refine prod_le_prod_of_subset_of_le_one₀ sub (fun q hq=>?_) (fun q _ _=>?_ )
    · have a := Part55OrdinaryCalibrationTables.places_mem.mpr (mem_allPlaces.mp hq)
      exact sub_nonneg.mpr (g₀_bounds (start_window Z) a).2.le
    · exact sub_le_self _ (by unfold residueRecip; positivity)
  unfold wt₀
  calc
    _ ≤ 1 * (1/euler residueRecip i.P) :=
      mul_le_mul (g_bounds i hp).2.le (div_le_div_of_nonneg_right Ev (euler_pos i).le)
        (div_nonneg Epos (euler_pos i).le) (by norm_num)
    _ ≤ _ := by rw [one_mul]; exact one_div_le_one_div_of_le (universal_positive Z) den

/-- The two low-degree source components have bounded normalized total
even without any estimate for a genuine high prime cohort. -/
theorem admitted_low_bound (w : ℕ) (w1 : 1≤ w) :
    ∃ B : ℝ, 0≤ B ∧ ∀ i : State K,
      0≤ (∑ p∈selectedHigh w i.R i.P, wt₀ i.P p * lowSource false w (i.R-p.natDegree) (after p i.P)) ∧
      Real.exp ((i.R:ℝ)/i.z) *
        (∑ p∈selectedHigh w i.R i.P, wt₀ i.P p * lowSource false w (i.R-p.natDegree) (after p i.P)) ≤ B := by
  obtain ⟨C,C0,CB⟩ := low_source₀_bounded (K:=K) w
  let W := ∑ p∈allPlaces K w,p.natDegree
  let Z := 5*W+1
  let B := Real.exp (5*(W:ℝ))*(((allPlaces K Z).card:ℝ) * (1/universalMertensProduct K Z*C))
  have B0 : 0≤ B := by
    dsimp [B]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (one_div_nonneg.mpr (universal_positive (K:=K) Z).le) C0))
  refine ⟨B,B0,?_⟩
  intro i
  have term_pos (p : K[X]) (hp : p∈selectedHigh w i.R i.P) :
      0≤ wt₀ i.P p * lowSource false w (i.R-p.natDegree) (after p i.P) := by
    let j := mid w w1 i p hp
    exact mul_nonneg (selection_nonneg i p (in_selected hp).1)
      (low_source₀_nonneg w j.z j.R j.P j.sorted j.window false)
  refine ⟨sum_nonneg term_pos,?_⟩
  by_cases large : 5*W< i.R
  · have E : (∑ p∈selectedHigh w i.R i.P, wt₀ i.P p *
          lowSource false w (i.R-p.natDegree) (after p i.P)) = 0 := by
      apply sum_eq_zero
      intro p hp
      let j := mid w w1 i p hp
      have H := (in_selected hp).2.2
      have A : 3*W< i.R-p.natDegree := by omega
      have vanish := low_source₀_vanishes w j.z (i.R-p.natDegree) j.P
        j.distinct j.sorted j.window A false
      change lowSource false w (i.R-p.natDegree) (after p i.P) = 0 at vanish
      rw [vanish,mul_zero]
    rw [E,mul_zero]
    exact B0
  · have iz : i.z+1≤ Z := by dsimp [Z]; have E := i.domain; omega
    have S : selectedHigh w i.R i.P⊆allPlaces K Z := fun p hp=>
      all_mono iz (i.window.2 (List.mem_toFinset.mpr (in_selected hp).1))
    have point (p : K[X]) (hp : p∈selectedHigh w i.R i.P) :
        wt₀ i.P p * lowSource false w (i.R-p.natDegree) (after p i.P) ≤
          1/universalMertensProduct K Z*C := by
      let j := mid w w1 i p hp
      have c := CB j.z j.R j.zpos j.domain j.P j.distinct j.sorted j.window false
      have hE : 1≤ Real.exp ((j.R:ℝ)/j.z) :=
        Real.one_le_exp_iff.mpr (by positivity)
      have L := (le_abs_self (lowSource false w j.R j.P)).trans
        ((le_mul_of_one_le_left (abs_nonneg _) hE).trans c)
      exact mul_le_mul (wts_bound i Z iz p (in_selected hp).1) L
        (low_source₀_nonneg w j.z j.R j.P j.sorted j.window false)
        (one_div_nonneg.mpr (universal_positive (K:=K) Z).le)
    have left : Real.exp ((i.R:ℝ)/i.z) ≤ Real.exp (5*(W:ℝ)) := by
      apply Real.exp_le_exp.mpr
      have Zp : (0:ℝ)< i.z := by exact_mod_cast (show 0< i.z by have := i.zpos; omega)
      have E : (i.R:ℝ)/i.z≤(i.R:ℝ) := (div_le_iff₀ Zp).mpr
        (by exact_mod_cast (show i.R≤ i.R*i.z from Nat.le_mul_of_pos_right _ (by have := i.zpos; omega)))
      have F : (i.R:ℝ)≤5*(W:ℝ) := by exact_mod_cast (show i.R≤5*W by omega)
      exact E.trans F
    apply mul_le_mul left _ (sum_nonneg term_pos) (Real.exp_pos _).le
    calc
      _ ≤ ∑ _p∈selectedHigh w i.R i.P,1/universalMertensProduct K Z*C := sum_le_sum point
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card S)
          (mul_nonneg (one_div_nonneg.mpr (universal_positive (K:=K) Z).le) C0)

/-- Actual g₀ upper defect is bounded by a common exponential envelope
at every positive cutoff, with no fixed-shift BV input. -/
theorem upper_uniform :
    ∃ C : ℝ, 0≤C ∧ ∀ i : State K, upEval i.R i.P ≤ C*radius i := by
  obtain ⟨w,wB,con⟩ := true_pair_contract₀ (K:=K)
  have w1 : 1≤ w := by omega
  obtain ⟨A,A0,AF⟩ := force₀_weighted_bound (K:=K) (show 2≤w by omega)
  obtain ⟨L,L0,LB⟩ := low_source₀_bounded (K:=K) w
  obtain ⟨D,D0,DB⟩ := admitted_low_bound (K:=K) w w1
  let T := walk w w1 K
  let B := A+L+D
  have B0 : 0≤B := by dsimp [B]; positivity
  have R0 (i : State K) : 0≤ radius i := (Real.exp_pos _).le
  have step (i : State K) : T.run T.radius i ≤ T.contract*T.radius i := by
    change T.run radius i ≤ (993/1000:ℝ)*radius i
    rw [walk_step]
    by_cases wz : w≤ i.z
    · have C := con i.z i.R wz i.domain i.P i.distinct i.sorted i.window
      have H : highPair₀ w i.z i.R i.P ≤ (993/1000:ℝ)/Real.exp ((i.R:ℝ)/i.z) :=
        (le_div_iff₀ (Real.exp_pos _)).mpr (by rw [mul_comm]; exact C.le)
      simpa only [radius,Real.exp_neg,div_eq_mul_inv] using H
    · have eq : (i.P.toFinset.filter (fun p=>p.natDegree∈Icc w (min i.z ((i.R-1)/3)))) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        have C := mem_Icc.mp (mem_filter.mp hp).2
        omega
      unfold highPair₀
      rw [eq,sum_empty]
      exact mul_nonneg (by norm_num) (R0 i)
  have src (i : State K) : 0≤ T.source i ∧ T.source i≤ B*T.radius i := by
    have F0 := force₀_nonneg w i
    have E := low_source₀_nonneg w i.z i.R i.P i.sorted i.window true
    have C := LB i.z i.R i.zpos i.domain i.P i.distinct i.sorted i.window true
    rw [abs_of_nonneg E] at C
    change Real.exp ((i.R:ℝ)/i.z)*lowSource true w i.R i.P≤L at C
    change 0≤ source w i ∧ source w i≤ B*radius i
    constructor
    · exact add_nonneg (add_nonneg E F0) (DB i).1
    · have H : Real.exp ((i.R:ℝ)/i.z)*source w i ≤ B := by
        have F := AF i
        unfold force₀ at F
        unfold source B
        rw [mul_add,mul_add]
        linarith only [C,F,(DB i).2]
      rw [mul_comm] at H
      have J := (le_div_iff₀ (Real.exp_pos ((i.R:ℝ)/i.z))).mpr H
      unfold radius
      simpa only [Real.exp_neg,div_eq_mul_inv] using J
  refine ⟨B/(1-(993/1000:ℝ)),by positivity,?_⟩
  intro i
  have E := T.exact_tail (fun j p=>child_rank w w1 j p)
    (fun j p=>walk_coeff_nonneg w w1 j p) R0 B0 (by norm_num [T,walk]) (by norm_num [T,walk])
    src step (walk_exact w w1) 0 i
  simpa [Part55OrdinaryRILabelledTail.Walk.approximant,T,walk] using E.2

end
end SuperPolyChar2.Part55OrdinaryCalibrationUpper
#print axioms SuperPolyChar2.Part55OrdinaryCalibrationUpper.upper_uniform

