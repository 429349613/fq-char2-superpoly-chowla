import SuperPolyChar2.Part55OrdinaryRIEnvelope

/-! # Synchronize the private analytic cutoff without changing the actual sieve coefficients -/
namespace SuperPolyChar2.Part55OrdinaryRISyncCut

open Finset Polynomial
open Part55OrdinaryRIWalk Part55OrdinaryRIEnvelope Part55OrdinaryRILabelledTail
open Part55OrdinaryRITransitions Part55OrdinaryRITruePair Part55OrdinaryRIHighContract Part55OrdinaryRIActualRecurrence
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

theorem highPair_antitone {h : K[X]} (i : State h) {u w : ℕ} (uw : u≤ w) :
    highPair w i.z i.R i.P≤ highPair u i.z i.R i.P := by
  have sub (m : ℕ) (P : List K[X]) : P.toFinset.filter (fun p=>p.natDegree∈Icc w m) ⊆
      P.toFinset.filter (fun p=>p.natDegree∈Icc u m) := by
    intro p hp
    have H := mem_filter.mp hp
    have C := mem_Icc.mp H.2
    exact mem_filter.mpr ⟨H.1,mem_Icc.mpr ⟨uw.trans C.1,C.2⟩⟩
  have lower (p : K[X]) (hp : p∈i.P) :
      0≤ highLowerExp u p.natDegree ((i.R:ℝ)-p.natDegree) (after p i.P) ∧
      highLowerExp w p.natDegree ((i.R:ℝ)-p.natDegree) (after p i.P) ≤
      highLowerExp u p.natDegree ((i.R:ℝ)-p.natDegree) (after p i.P) := by
    have S := suffix_data i hp
    have pp : 1≤ p.natDegree := by
      have v := i.window.2 (List.mem_toFinset.mpr hp)
      rw [Part55SwitchProfile.sievePlaces_filter] at v
      exact Nat.succ_le_of_lt (Irreducible.natDegree_pos
        ((Part55SwitchProfile.mem_allPlaces.mp (mem_filter.mp v).1).2.1))
    let j : State h := ⟨p.natDegree,p.natDegree,after p i.P,pp,le_rfl,S.2.1,S.2.2.1,S.2.2.2.1⟩
    unfold highLowerExp
    have pos (q : K[X]) (qP : q∈(after p i.P).toFinset) :
        0≤ wt (after p i.P) q*Real.exp (-((i.R:ℝ)-p.natDegree-(q.natDegree:ℝ))/q.natDegree) :=
      mul_nonneg (selection_nonneg j q (List.mem_toFinset.mp qP)) (Real.exp_pos _).le
    constructor
    · exact sum_nonneg fun q hq=>pos q (mem_filter.mp hq).1
    · exact sum_le_sum_of_subset_of_nonneg (sub _ _) (fun q hq _=>pos q (mem_filter.mp hq).1)
  unfold highPair
  apply (sum_le_sum fun p hp=>mul_le_mul_of_nonneg_left
    (lower p (List.mem_toFinset.mp (mem_filter.mp hp).1)).2
    (selection_nonneg i p (List.mem_toFinset.mp (mem_filter.mp hp).1))).trans
  exact sum_le_sum_of_subset_of_nonneg (sub _ _) (fun p hp _=>by
    have pP := List.mem_toFinset.mp (mem_filter.mp hp).1
    exact mul_nonneg (selection_nonneg i p pP) (lower p pP).1)

theorem cutoff_geometry (h : K[X]) (hn : h≠0)
    (force : ∀ w : ℕ, 1≤ w → ∃ A : ℝ, 0≤ A ∧ ∀ i : State h,
      Real.exp ((i.R:ℝ)/i.z)*forcing w i≤ A)
    (minCut : ℕ) :
    ∃ w : ℕ, ∃ w1 : 1≤ w, minCut≤ w ∧ ∃ B : ℝ, 0≤ B ∧
      (∀ k (i : State h), w≤ i.z →
        0≤ upEval i.R i.P-(walk w w1 h).approximant k i ∧
        upEval i.R i.P-(walk w w1 h).approximant k i≤(993/1000:ℝ)^k*B*radius i) := by
  obtain ⟨v,v1,B,B0,G⟩ := geometric_actual h hn force
  obtain ⟨u,uBig,C⟩ := true_pair_contract h hn
  let w := max (max u v) minCut
  have uw : u≤ w := (le_max_left _ _).trans (le_max_left _ _)
  have vw : v≤ w := (le_max_right _ _).trans (le_max_left _ _)
  have w1 := v1.trans vw
  let T := walk w w1 h
  refine ⟨w,w1,le_max_right _ _,B,B0,?_⟩
  intro k
  induction k with
  | zero =>
    intro i wi
    simpa only [Walk.approximant] using G 0 i (vw.trans wi)
  | succ k ih =>
    intro i wi
    have bound : T.run radius i≤(993/1000:ℝ)*radius i := by
      rw [walk_step]
      have H := C i.z i.R (uw.trans wi) i.domain i.P i.distinct i.sorted i.window
      have Y : highPair u i.z i.R i.P ≤ (993/1000:ℝ)/Real.exp ((i.R:ℝ)/i.z) :=
        (le_div_iff₀ (Real.exp_pos _)).mpr (by rw [mul_comm]; exact H.le)
      exact (highPair_antitone i uw).trans (by simpa only [radius,Real.exp_neg,div_eq_mul_inv] using Y)
    have e (pq : PairLabel K) (hpq : pq∈T.next i) : w≤(T.child i pq).z := by
      change pq∈choices w i at hpq
      change w≤(child w w1 i pq).z
      rw [child,dite_eq_left hpq]
      exact (in_highs (mem_sigma.mp hpq).2).2
    have ind (pq : PairLabel K) (hpq : pq∈T.next i) := ih (T.child i pq) (e pq hpq)
    have diff : upEval i.R i.P-T.approximant (k+1) i =
        ∑ pq∈T.next i,T.coeff i pq*(upEval (T.child i pq).R (T.child i pq).P-
          T.approximant k (T.child i pq)) := by
      have E := walk_exact w w1 i
      change upEval i.R i.P=T.source i+T.run (fun j=>upEval j.R j.P) i at E
      rw [E,Walk.approximant,add_sub_add_left_eq_sub,Walk.run,Walk.run,←sum_sub_distrib]
      exact sum_congr rfl (fun _ _=>by ring)
    rw [diff]
    constructor
    · exact sum_nonneg (fun pq hpq=>mul_nonneg (walk_coeff_nonneg w w1 i pq hpq) (ind pq hpq).1)
    · calc
        _ ≤ ((993/1000:ℝ)^k*B)*T.run radius i := by
          unfold Walk.run
          rw [mul_sum]
          apply sum_le_sum
          intro pq hpq
          calc
            _ ≤ T.coeff i pq*((993/1000:ℝ)^k*B*radius (T.child i pq)) :=
              mul_le_mul_of_nonneg_left (ind pq hpq).2 (walk_coeff_nonneg w w1 i pq hpq)
            _ = _ := by ring
        _ ≤ ((993/1000:ℝ)^k*B)*((993/1000:ℝ)*radius i) :=
          mul_le_mul_of_nonneg_left bound (by positivity)
        _ = _ := by rw [pow_succ]; ring

end SuperPolyChar2.Part55OrdinaryRISyncCut

#print axioms SuperPolyChar2.Part55OrdinaryRISyncCut.highPair_antitone
#print axioms SuperPolyChar2.Part55OrdinaryRISyncCut.cutoff_geometry
