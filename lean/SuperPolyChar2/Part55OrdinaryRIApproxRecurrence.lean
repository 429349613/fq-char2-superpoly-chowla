import SuperPolyChar2.Part55OrdinaryRIOneStep
import SuperPolyChar2.Part55OrdinaryRIEnvelope

/-! # Exact iteration equations for the actual finite-depth approximants -/
namespace SuperPolyChar2.Part55OrdinaryRIApproxRecurrence

open Polynomial Finset
open Part55OrdinaryRIWalk Part55OrdinaryRIOneStep Part55OrdinaryRITransitions
open Part55OrdinaryRIHighContract Part55OrdinaryRIActualRecurrence
open Part55OrdinaryRIEnvelope Part55OrdinaryRILabelledTail
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {h : K[X]}
set_option maxHeartbeats 1200000

def row (w : ℕ) (b : Bool) (f : State h → ℝ) (i : State h) : ℝ :=
  ∑ p ∈ rowSet w b i, wt i.P p * f (safeChild i p)

def upperApprox (w : ℕ) (w1 : 1 ≤ w) (k : ℕ) (i : State h) : ℝ :=
  (walk w w1 h).approximant k i

def lowerApprox (w : ℕ) (w1 : 1 ≤ w) (k : ℕ) (i : State h) : ℝ :=
  lowSource false w i.R i.P + row w false (upperApprox w w1 k) i

theorem mid_safe (w : ℕ) (w1 : 1 ≤ w) (i : State h) (p : K[X])
    (hp : p ∈ selectedHigh w i.R i.P) : mid w w1 i p hp = safeChild i p := by
  obtain ⟨pP,wp,rp⟩ := in_selected hp
  have H : p∈i.P ∧ 1 ≤ p.natDegree ∧ 2*p.natDegree ≤ i.R :=
    ⟨pP,w1.trans wp,by omega⟩
  rw [safeChild,dite_eq_left H]
  rfl

theorem mid_fit (w : ℕ) (w1 : 1 ≤ w) (i : State h) (p : K[X])
    (hp : p ∈ selectedHigh w i.R i.P) : 2*(mid w w1 i p hp).z ≤ (mid w w1 i p hp).R := by
  have hp' := (in_selected hp).2.2
  change 2*p.natDegree ≤ i.R-p.natDegree
  omega

theorem pair_child_eq (w : ℕ) (w1 : 1 ≤ w) (i : State h) (p q : K[X])
    (hp : p∈selectedHigh w i.R i.P) (hq : q∈highs w (after p i.P)) :
    child w w1 i (⟨p,q⟩:PairLabel K) = safeChild (mid w w1 i p hp) q := by
  have P : (⟨p,q⟩:PairLabel K)∈choices w i := mem_sigma.mpr ⟨hp,hq⟩
  let j := mid w w1 i p hp
  have HQ : q∈rowSet w false j := hq
  have qdata := row_mem w1 false j (mid_fit w w1 i p hp) HQ
  have qR : 2*q.natDegree ≤ j.R := qdata.2.2.2
  have Q : q∈j.P ∧ 1 ≤ q.natDegree ∧ 2*q.natDegree ≤ j.R :=
    ⟨qdata.1,w1.trans qdata.2.1,qR⟩
  change child w w1 i (⟨p,q⟩:PairLabel K) = safeChild j q
  rw [child,dite_eq_left P,safeChild,dite_eq_left Q]
  rfl

theorem lowEval_row (w : ℕ) (w1 : 1 ≤ w) (i : State h) (fit : 2*i.z ≤ i.R) :
    lowEval i.R i.P = lowSource false w i.R i.P +
      row w false (fun j=>upEval j.R j.P) i := by
  rw [low_actual_recurrence w i.R i.P i.distinct i.sorted (fun p hp=>(g_bounds i hp).2)]
  congr 1
  unfold row
  change (∑ p∈highs w i.P,wt i.P p*upEval (i.R-p.natDegree) (after p i.P)) =
    ∑ p∈highs w i.P,wt i.P p*upEval (safeChild i p).R (safeChild i p).P
  apply sum_congr rfl
  intro p hp
  have S := row_safe w1 false i fit (show p∈rowSet w false i from hp)
  rw [S.2.1,S.2.2.1]

theorem upper_succ (w : ℕ) (w1 : 1 ≤ w) (k : ℕ) (i : State h) :
    upperApprox w w1 (k+1) i = lowSource true w i.R i.P + forcing w i +
      row w true (lowerApprox w w1 k) i := by
  unfold upperApprox
  rw [Walk.approximant]
  simp only [Walk.run,walk,source,forcing]
  unfold choices row
  rw [sum_sigma,add_assoc (lowSource true w i.R i.P + _),←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro p hp
  rw [←mid_safe w w1 i p hp]
  let j := mid w w1 i p hp
  change wt i.P p*lowSource false w j.R j.P +
      (∑ q∈highs w j.P,stepWeight i (⟨p,q⟩:PairLabel K) *
        (walk w w1 h).approximant k (child w w1 i (⟨p,q⟩:PairLabel K))) =
    wt i.P p*lowerApprox w w1 k j
  unfold lowerApprox Part55OrdinaryRIApproxRecurrence.row
  change _ = wt i.P p*(lowSource false w j.R j.P+
    ∑ q∈highs w j.P,wt j.P q*(walk w w1 h).approximant k (safeChild j q))
  rw [mul_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro q hq
  rw [pair_child_eq w w1 i p q hp (show q∈highs w (after p i.P) from hq)]
  unfold stepWeight
  change (wt i.P p*wt j.P q)*(walk w w1 h).approximant k (safeChild j q) =
    wt i.P p*(wt j.P q*(walk w w1 h).approximant k (safeChild j q))
  ring

end
end SuperPolyChar2.Part55OrdinaryRIApproxRecurrence

#print axioms SuperPolyChar2.Part55OrdinaryRIApproxRecurrence.lowEval_row
#print axioms SuperPolyChar2.Part55OrdinaryRIApproxRecurrence.upper_succ
