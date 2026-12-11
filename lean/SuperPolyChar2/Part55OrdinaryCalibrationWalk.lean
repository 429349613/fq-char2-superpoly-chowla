import SuperPolyChar2.Part55OrdinaryCalibrationRecurrence
import SuperPolyChar2.Part55OrdinaryRILabelledTail

/-! # Actual unshifted two-choice state and its acyclic calibration walk -/
namespace SuperPolyChar2.Part55OrdinaryCalibrationWalk

open Finset Polynomial Part47e
open Part55OrdinaryCalibrationWindow Part55OrdinaryCalibrationRecurrence
open Part55OrdinaryRITransitions Part55OrdinaryCalibrationPair
open Part55OrdinaryRosserMass Part55OrdinaryRINormalized Part55SwitchProfile
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

structure State (K : Type*) [Field K] [Fintype K] where
  z : ℕ
  R : ℕ
  P : List K[X]
  zpos : 1≤ z
  domain : z≤ R
  distinct : P.Nodup
  sorted : P.Pairwise (fun x y=>y.natDegree≤ x.natDegree)
  window : IsAllWindow z P

abbrev PairLabel (K : Type*) [Field K] := (_p : K[X]) × K[X]



noncomputable def choices (w : ℕ) (i : State K) : Finset (PairLabel K) :=
   (selectedHigh w i.R i.P).sigma (fun p => highs w (after p i.P))

theorem g_bounds (i : State K) {p : K[X]} (hp : p ∈ i.P) :
    0≤ residueRecip p ∧ residueRecip p<1 := by
  exact g₀_bounds i.window hp

theorem euler_pos (i : State K) : 0< euler residueRecip i.P :=
  euler_pos_of_lt_one _ (fun _p hp=>(g_bounds i hp).2)

theorem in_selected {w R : ℕ} {P : List K[X]} {p : K[X]}
    (hp : p∈selectedHigh w R P) : p∈P ∧ w≤ p.natDegree ∧ 3*p.natDegree< R := by
  unfold selectedHigh highs at hp
  have H := mem_filter.mp hp
  have E := mem_filter.mp H.1
  exact ⟨List.mem_toFinset.mp E.1,E.2,H.2⟩

theorem in_highs {w : ℕ} {P : List K[X]} {p : K[X]}
    (hp : p∈highs w P) : p∈P ∧ w≤ p.natDegree := by
  unfold highs at hp
  exact ⟨List.mem_toFinset.mp (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

theorem suffix_data (i : State K) {p : K[X]} (hp : p∈i.P) :
    p.natDegree≤ i.z ∧ (after p i.P).Nodup ∧
      (after p i.P).Pairwise (fun x y=>y.natDegree≤ x.natDegree) ∧
      IsAllWindow p.natDegree (after p i.P) ∧
      (after p i.P).length< i.P.length ∧
      (∀ q ∈ after p i.P, q∈i.P) := by
  obtain ⟨H,eq⟩ := after_exists hp
  obtain ⟨d,W⟩ := tail_window (eq ▸ i.window) (eq ▸ i.sorted)
  refine ⟨d,(List.nodup_cons.mp (List.nodup_append.mp (eq ▸ i.distinct)).2.1).2,
    (List.pairwise_cons.mp (List.pairwise_append.mp (eq ▸ i.sorted)).2.1).2,W,?_,?_⟩
  · conv_rhs => rw [eq,List.length_append,List.length_cons]
    omega
  · intro q hq
    rw [eq]
    exact List.mem_append_right H (List.mem_cons_of_mem _ hq)

noncomputable def mid (w : ℕ) (w1 : 1≤ w) (i : State K) (p : K[X])
    (hp : p∈selectedHigh w i.R i.P) : State K := by
  have H := in_selected hp
  have S := suffix_data i H.1
  exact ⟨p.natDegree,i.R-p.natDegree,after p i.P,w1.trans H.2.1,by have e:=H.2.2; omega,S.2.1,S.2.2.1,S.2.2.2.1⟩

private noncomputable def childValid (w : ℕ) (w1 : 1≤ w) (i : State K) (pq : PairLabel K)
    (mem : pq∈choices w i) : State K := by
  have H := mem_sigma.mp mem
  let j := mid w w1 i pq.1 H.1
  have G := in_highs H.2
  have S := suffix_data j (show pq.2∈j.P from G.1)
  have pR := (in_selected H.1).2.2
  refine ⟨pq.2.natDegree,i.R-pq.1.natDegree-pq.2.natDegree,
    after pq.2 (after pq.1 i.P),w1.trans G.2,?_,S.2.1,S.2.2.1,S.2.2.2.1⟩
  have qz : pq.2.natDegree ≤ pq.1.natDegree := S.1
  omega

noncomputable def child (w : ℕ) (w1 : 1≤ w) (i : State K) (pq : PairLabel K) : State K :=
  if mem : pq∈choices w i then childValid w w1 i pq mem else i

theorem child_rank (w : ℕ) (w1 : 1≤ w) (i : State K) (pq : PairLabel K)
    (mem : pq∈choices w i) : (child w w1 i pq).P.length< i.P.length := by
  obtain ⟨hp,hq⟩ := mem_sigma.mp mem
  have pL := (suffix_data i (in_selected hp).1).2.2.2.2.1
  let j := mid w w1 i pq.1 hp
  have qL := (suffix_data j (in_highs hq).1).2.2.2.2.1
  rw [child,dite_eq_left mem]
  exact qL.trans pL

noncomputable def stepWeight (i : State K) (pq : PairLabel K) : ℝ :=
  wt₀ i.P pq.1 * wt₀ (after pq.1 i.P) pq.2

theorem selection_nonneg (i : State K) (p : K[X]) (hp : p∈i.P) : 0≤wt₀ i.P p := by
  have P := suffix_data i hp
  have E : 0<euler residueRecip (after p i.P) :=
    euler_pos_of_lt_one _ (fun _q hq=>(g_bounds i (P.2.2.2.2.2 _ hq)).2)
  exact mul_nonneg (g_bounds i hp).1 (div_nonneg E.le (euler_pos i).le)

noncomputable def source (w : ℕ) (i : State K) : ℝ :=
  lowSource true w i.R i.P +
    (∑ p∈(highs w i.P).filter (fun p=>¬3*p.natDegree< i.R),wt₀ i.P p) +
    (∑ p∈selectedHigh w i.R i.P,wt₀ i.P p*
      lowSource false w (i.R-p.natDegree) (after p i.P))

noncomputable def radius (i : State K) : ℝ :=
  Real.exp (-((i.R:ℝ)/i.z))

noncomputable def walk (w : ℕ) (w1 : 1≤ w) (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    Part55OrdinaryRILabelledTail.Walk (State K) (PairLabel K) where
  next := choices w
  child := child w w1
  rank := fun i=>i.P.length
  coeff := stepWeight
  source := source w
  radius := radius
  contract := 993/1000

theorem walk_exact (w : ℕ) (w1 : 1≤ w) (i : State K) :
    upEval i.R i.P = source w i + (walk w w1 K).run (fun j=>upEval j.R j.P) i := by
  have V := upper_actual_recurrence w i.R i.P i.distinct i.sorted (fun _p hp=>(g_bounds i hp).2)
  unfold source Part55OrdinaryRILabelledTail.Walk.run
  simp only [walk]
  rw [V]
  unfold choices
  rw [sum_sigma]
  rw [add_assoc (lowSource true w i.R i.P + _), ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro p hp
  let j := mid w w1 i p hp
  have H := low_actual_recurrence w j.R j.P j.distinct j.sorted (fun q hq=>(g_bounds j hq).2)
  change lowEval (i.R-p.natDegree) (after p i.P) = _ at H
  rw [H,mul_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro q hq
  have P : (⟨p,q⟩:PairLabel K)∈choices w i := mem_sigma.mpr ⟨hp,hq⟩
  rw [child,dite_eq_left P]
  change wt₀ i.P p * (wt₀ (after p i.P) q *
      upEval (i.R-p.natDegree-q.natDegree) (after q (after p i.P))) =
    (wt₀ i.P p*wt₀ (after p i.P) q)*upEval (i.R-p.natDegree-q.natDegree) (after q (after p i.P))
  ring

theorem walk_step (w : ℕ) (w1 : 1≤ w) (i : State K) :
    (walk w w1 K).run radius i = highPair₀ w i.z i.R i.P := by
  simp only [Part55OrdinaryRILabelledTail.Walk.run,walk,choices,highPair₀]
  rw [sum_sigma]
  have eq : selectedHigh w i.R i.P =
      i.P.toFinset.filter (fun p=>p.natDegree∈Icc w (min i.z ((i.R-1)/3))) := by
    ext p
    unfold selectedHigh highs
    simp only [mem_filter,List.mem_toFinset,mem_Icc,le_min_iff]
    constructor
    · rintro ⟨⟨hp,w0⟩,R0⟩
      exact ⟨hp,w0,(suffix_data i hp).1,by omega⟩
    · rintro ⟨hp,w0,z0,R0⟩
      exact ⟨⟨hp,w0⟩,by have a := i.zpos; have b := i.domain; omega⟩
  apply sum_congr eq
  intro p hp0
  have hp := eq.symm ▸ hp0
  unfold highLowerExp₀
  rw [mul_sum]
  let j := mid w w1 i p hp
  have eq' : highs w (after p i.P) =
      (after p i.P).toFinset.filter (fun q=>q.natDegree∈Icc w p.natDegree) := by
    ext q
    unfold highs
    simp only [mem_filter,List.mem_toFinset,mem_Icc]
    constructor
    · rintro ⟨qP,qw⟩
      exact ⟨qP,qw,(suffix_data j qP).1⟩
    · rintro ⟨qP,qw,_⟩
      exact ⟨qP,qw⟩
  apply sum_congr eq'
  intro q hq0
  have hq := eq'.symm ▸ hq0
  have P : (⟨p,q⟩:PairLabel K)∈choices w i := mem_sigma.mpr ⟨hp,hq⟩
  rw [child,dite_eq_left P]
  have e : ((i.R-p.natDegree-q.natDegree:ℕ):ℝ) = (i.R:ℝ)-p.natDegree-q.natDegree := by
    have pR := (in_selected hp).2.2
    have dq := (suffix_data j (in_highs hq).1).1
    change q.natDegree≤ p.natDegree at dq
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  unfold stepWeight radius
  change (wt₀ i.P p * wt₀ (after p i.P) q)*Real.exp (-(((i.R-p.natDegree-q.natDegree:ℕ):ℝ)/(q.natDegree:ℝ))) = _
  rw [e,←neg_div]
  ring

theorem walk_coeff_nonneg (w : ℕ) (w1 : 1≤ w) (i : State K) (pq : PairLabel K)
    (mem : pq∈choices w i) : 0≤ stepWeight i pq := by
  obtain ⟨hp,hq⟩ := mem_sigma.mp mem
  let j := mid w w1 i pq.1 hp
  let k := childValid w w1 i pq mem
  have K0 : 0 ≤ euler residueRecip (after pq.2 (after pq.1 i.P)) := (euler_pos k).le
  unfold stepWeight wt₀
  exact mul_nonneg (mul_nonneg (g_bounds i (in_selected hp).1).1
    (div_nonneg (euler_pos j).le (euler_pos i).le))
    (mul_nonneg (g_bounds j (in_highs hq).1).1 (div_nonneg K0 (euler_pos j).le))

end SuperPolyChar2.Part55OrdinaryCalibrationWalk

#print axioms SuperPolyChar2.Part55OrdinaryCalibrationWalk.child_rank
#print axioms SuperPolyChar2.Part55OrdinaryCalibrationWalk.walk_exact
#print axioms SuperPolyChar2.Part55OrdinaryCalibrationWalk.walk_step

