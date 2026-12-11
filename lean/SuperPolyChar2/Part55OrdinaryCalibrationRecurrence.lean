import SuperPolyChar2.Part55OrdinaryRIActualSplit
import SuperPolyChar2.Part55OrdinaryCalibrationPair

/-! # Exact high path plus finite source for the unshifted calibration -/
namespace SuperPolyChar2.Part55OrdinaryCalibrationRecurrence

open Finset Polynomial Part55OrdinaryRIActualSplit Part55OrdinaryRILowSource
open Part55OrdinaryRINormalized Part55OrdinaryRosser Part55OrdinaryRosserMass
open Part55OrdinaryRITransitions Part55OrdinaryRIHighContract Part55OrdinaryRIWindows
open Part55SwitchProfile Part55OrdinaryCalibrationPair
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

noncomputable def upEval (R : ℕ) (P : List K[X]) : ℝ :=
  upper natDegree residueRecip R 0 P
noncomputable def lowEval (R : ℕ) (P : List K[X]) : ℝ :=
  lower natDegree residueRecip R 0 P

noncomputable def lowSource (b : Bool) (w R : ℕ) (P : List K[X]) : ℝ :=
  euler residueRecip (lowSuffix w P)/euler residueRecip P*
    (if b then upEval R (lowSuffix w P) else lowEval R (lowSuffix w P))

noncomputable def highs (w : ℕ) (P : List K[X]) : Finset K[X] :=
  P.toFinset.filter (fun p=>w≤p.natDegree)
noncomputable def selectedHigh (w R : ℕ) (P : List K[X]) : Finset K[X] :=
  (highs w P).filter (fun p=>3*p.natDegree<R)

private theorem high_set_eq (de : DecidableEq K[X]) {w : ℕ} {P : List K[X]}
    (sort : P.Pairwise (fun p q=>q.natDegree≤p.natDegree)) :
    @List.toFinset _ de (highPrefix w P) = highs w P := by
  ext p
  simp only [highs,mem_filter,List.mem_toFinset,high_mem sort]

private theorem apply_upper_residual (R a : ℕ) (L : List K[X]) :
    upper natDegree residueRecip R a L = upEval (R-a) L := by
  unfold upEval upper
  have H := defect_residual natDegree residueRecip R a 0 true L
  simpa only [Nat.add_zero] using congrArg (fun x : ℝ=>x/euler residueRecip L) H

private theorem apply_lower_residual (R a : ℕ) (L : List K[X]) :
    lower natDegree residueRecip R a L = lowEval (R-a) L := by
  unfold lowEval lower
  have H := defect_residual natDegree residueRecip R a 0 false L
  simpa only [Nat.add_zero] using congrArg (fun x : ℝ=>-x/euler residueRecip L) H

theorem low_actual_recurrence (w R : ℕ) (P : List K[X]) (nd : P.Nodup)
    (sort : P.Pairwise (fun x y=>y.natDegree≤x.natDegree))
    (g : ∀ p ∈ P, residueRecip p<1) :
    lowEval R P = lowSource false w R P +
      ∑ p∈highs w P, wt₀ P p*upEval (R-p.natDegree) (after p P) := by
  let H := highPrefix w P
  let L := lowSuffix w P
  have eq : H++L=P := prefix_append_suffix w P
  have nd' : (H++L).Nodup := eq.symm ▸ nd
  have g' : ∀ p∈H++L, residueRecip p<1 := eq.symm ▸ g
  have M := lower_prefix_source natDegree residueRecip R 0 H L g'
  rw [prefix_toFinset H L nd',eq] at M
  dsimp only [H] at M
  simp only [high_set_eq _ (w:=w) sort] at M
  unfold lowSource lowEval
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [M,add_comm,sum_div]
  congr 1
  apply sum_congr rfl
  intro p hp
  rw [zero_add,apply_upper_residual]
  unfold wt₀ upEval
  ring

theorem upper_actual_recurrence (w R : ℕ) (P : List K[X]) (nd : P.Nodup)
    (sort : P.Pairwise (fun x y=>y.natDegree≤x.natDegree))
    (g : ∀ p ∈ P, residueRecip p<1) :
    upEval R P = lowSource true w R P +
      (∑ p∈(highs w P).filter (fun p=>¬3*p.natDegree<R),wt₀ P p) +
      ∑ p∈selectedHigh w R P, wt₀ P p*lowEval (R-p.natDegree) (after p P) := by
  let H := highPrefix w P
  let L := lowSuffix w P
  have eq : H++L=P := prefix_append_suffix w P
  have nd' : (H++L).Nodup := eq.symm ▸ nd
  have g' : ∀ p∈H++L, residueRecip p<1 := eq.symm ▸ g
  have M := upper_prefix_source natDegree residueRecip R 0 H L g'
  rw [prefix_toFinset H L nd',eq] at M
  dsimp only [H] at M
  simp only [high_set_eq _ (w:=w) sort] at M
  unfold lowSource upEval selectedHigh
  rw [M,sum_div,sum_filter,sum_filter]
  simp only [↓reduceIte]
  rw [add_assoc,add_comm (euler residueRecip L / euler residueRecip P * upper natDegree residueRecip R 0 L),
    ←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro p hp
  simp only [admitted,true_implies,zero_add,apply_lower_residual]
  by_cases H : 3*p.natDegree<R <;> simp only [H,↓reduceIte,not_true_eq_false,not_false_eq_true,zero_add,add_zero,wt₀] <;> ring

end SuperPolyChar2.Part55OrdinaryCalibrationRecurrence

#print axioms SuperPolyChar2.Part55OrdinaryCalibrationRecurrence.low_actual_recurrence
#print axioms SuperPolyChar2.Part55OrdinaryCalibrationRecurrence.upper_actual_recurrence

