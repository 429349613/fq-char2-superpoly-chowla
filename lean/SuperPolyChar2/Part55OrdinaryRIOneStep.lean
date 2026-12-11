import SuperPolyChar2.Part55OrdinaryRICompactRow
import SuperPolyChar2.Part55OrdinaryRIActualSource
import SuperPolyChar2.Part55OrdinaryRISmallRow
import SuperPolyChar2.Part55OrdinaryRICutoffs

/-! # The actual one-step operators and their threshold split -/
namespace SuperPolyChar2.Part55OrdinaryRIOneStep

open Finset Polynomial
open Part55OrdinaryRIWalk Part55OrdinaryRIWindows Part55OrdinaryRITransitions
open Part55OrdinaryRIActualRecurrence Part55OrdinaryRIHighContract
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

def childMin (upper : Bool) : ℕ := if upper then 2 else 1

noncomputable def rowSet {h : K[X]} (w : ℕ) (upper : Bool) (i : State h) : Finset K[X] :=
  if upper then selectedHigh w i.R i.P else highs w i.P

noncomputable def safeChild {h : K[X]} (i : State h) (p : K[X]) : State h :=
  if H : p∈i.P ∧ 1≤ p.natDegree ∧ 2*p.natDegree≤ i.R then
    ⟨p.natDegree,i.R-p.natDegree,after p i.P,H.2.1,by have e:=H.2.2; omega,
      (suffix_data i H.1).2.1,(suffix_data i H.1).2.2.1,(suffix_data i H.1).2.2.2.1⟩
  else i

theorem row_mem {h : K[X]} {w : ℕ} (_w1 : 1≤ w) (b : Bool) (i : State h)
    (fit : (if b then 1 else 2)*i.z≤ i.R) {p : K[X]} (hp : p∈rowSet w b i) :
    p∈i.P ∧ w≤ p.natDegree ∧ p.natDegree≤ i.z ∧
      (childMin b + 1)*p.natDegree≤ i.R := by
  cases b
  · simp only [rowSet,Bool.false_eq_true,↓reduceIte] at hp fit
    have H := in_highs hp
    have d := (suffix_data i H.1).1
    exact ⟨H.1,H.2,d,by simp only [childMin,Bool.false_eq_true,↓reduceIte]; omega⟩
  · simp only [rowSet,↓reduceIte] at hp
    have H := in_selected hp
    exact ⟨H.1,H.2.1,(suffix_data i H.1).1,by simp only [childMin,↓reduceIte]; have f:=H.2.2; omega⟩

theorem safeChild_data {h : K[X]} (i : State h) (p : K[X])
    (H : p∈i.P ∧ 1≤ p.natDegree ∧ 2*p.natDegree≤ i.R) :
    (safeChild i p).z=p.natDegree ∧ (safeChild i p).R=i.R-p.natDegree ∧
      (safeChild i p).P=after p i.P := by
  rw [safeChild,dite_eq_left H]
  exact ⟨rfl,rfl,rfl⟩

theorem row_safe {h : K[X]} {w : ℕ} (w1 : 1≤ w) (b : Bool) (i : State h)
    (fit : (if b then 1 else 2)*i.z≤ i.R) {p : K[X]} (hp : p∈rowSet w b i) :
    (safeChild i p).z=p.natDegree ∧ (safeChild i p).R=i.R-p.natDegree ∧
      (safeChild i p).P=after p i.P ∧ childMin b*(safeChild i p).z≤(safeChild i p).R := by
  have H := row_mem w1 b i fit hp
  have P : 2*p.natDegree≤ i.R := by
    have Q := H.2.2.2
    cases b
    · simpa [childMin] using Q
    · simp only [childMin,↓reduceIte] at Q
      omega
  obtain ⟨z,R,Ps⟩ := safeChild_data i p ⟨H.1,w1.trans H.2.1,P⟩
  refine ⟨z,R,Ps,?_⟩
  rw [z,R]
  cases b <;> simp_all [childMin] <;> omega

def rowUpper {h : K[X]} (b : Bool) (i : State h) : ℕ :=
  if b then min i.z ((i.R-1)/3+1) else i.z

theorem cap_le_z {h : K[X]} (b : Bool) (i : State h) : rowUpper b i≤ i.z := by
  cases b <;> simp [rowUpper]

/-- The right cohort is omitted exactly when its degree is z. -/
theorem split_row {h : K[X]} (i : State h) (b : Bool) (w l : ℕ) (wl : w≤ l) (l1 : 1≤l)
    (lu : l≤ rowUpper b i) :
    rowSet w b i =
      (i.P.toFinset.filter (fun p=>p.natDegree∈Icc w (l-1) ∧
        (if b then 3*p.natDegree< i.R else True))) ∪
      (i.P.toFinset.filter (fun p=>p.natDegree∈Ico l (rowUpper b i))) ∪
      ((rowSet w b i).filter (fun p=>p.natDegree=i.z)) := by
  ext p
  have pp : p∈i.P → p.natDegree≤ i.z := fun hP=>(suffix_data i hP).1
  have R1 : 1≤ i.R := i.zpos.trans i.domain
  cases b <;> simp only [rowSet,rowUpper,highs,selectedHigh,mem_union,mem_filter,List.mem_toFinset,
    Bool.false_eq_true,↓reduceIte,mem_Icc,mem_Ico,and_true]
  · by_cases pP : p∈i.P
    · have z := pp pP
      simp only [pP,true_and]
      omega
    · simp [pP]
  · by_cases pP : p∈i.P
    · have z := pp pP
      simp only [pP,true_and,lt_min_iff]
      omega
    · simp [pP]

end SuperPolyChar2.Part55OrdinaryRIOneStep

#print axioms SuperPolyChar2.Part55OrdinaryRIOneStep.row_safe
#print axioms SuperPolyChar2.Part55OrdinaryRIOneStep.split_row
