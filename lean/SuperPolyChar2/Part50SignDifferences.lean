import SuperPolyChar2.Part50
import Char2Chowla.Part27a3ALocalPhaseAnd3StepFq

/-! # Signed multiplicative differences from Boolean degree -/

namespace SuperPolyChar2.Part50SignDifferences

open Char2Chowla.Part27a3A

section SignDifferences

variable {V : Type*} [AddCommGroup V]

private theorem deltaOne_signZ2 (h : V) (f : V → ZMod 2) :
    deltaOne h (fun x => Char2Chowla.Part1.signZ2 (f x)) =
      fun x => Char2Chowla.Part1.signZ2 (Part50.shiftDiff h f x) := by
  funext x
  simp only [deltaOne,Part50.shiftDiff,← Char2Chowla.Part1.signZ2_add]
  congr 1
  have hz : f x+f x=0 := CharTwo.add_self_eq_zero _
  linear_combination hz

private theorem deltaList_constant_one (ds : List V) (x : V) :
    deltaList ds (fun _ : V => (1:ℤ)) x = 1 := by
  induction ds with
  | nil => rfl
  | cons h ds ih =>
    rw [deltaList_cons,show deltaOne h (fun _ : V => (1:ℤ)) = (fun _ => 1) by
      funext x; exact one_mul 1]
    exact ih

/-- More multiplicative differencing steps than the Boolean degree
annihilate the signed phase, for an arbitrary list of shifts. -/
theorem deltaList_signZ2_eq_one_of_diffDegree (ds : List V) (f : V → ZMod 2)
    {n : ℕ} (hd : Part50.DiffDegree f n) (hlen : n < ds.length) (x : V) :
    deltaList ds (fun w => Char2Chowla.Part1.signZ2 (f w)) x = 1 := by
  induction ds generalizing f n with
  | nil => simp at hlen
  | cons h ds ih =>
    rw [deltaList_cons,deltaOne_signZ2]
    cases n with
    | zero =>
      have hz : Part50.shiftDiff h f = (fun _ => 0) := by
        funext y
        change f (y+h)-f y = 0
        rw [hd (y+h) y,sub_self]
      rw [hz]
      simpa [Char2Chowla.Part1.signZ2] using deltaList_constant_one ds x
    | succ n =>
      exact ih _ (hd h) (by simp only [List.length_cons] at hlen; omega)

end SignDifferences

end SuperPolyChar2.Part50SignDifferences
