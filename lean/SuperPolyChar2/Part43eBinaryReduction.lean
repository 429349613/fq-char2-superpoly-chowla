import SuperPolyChar2.Part40fChangeVariable
import Mathlib.RingTheory.PowerSeries.Basic

/-! # Direct reduction of the binary two-point correlation modulo two -/

namespace SuperPolyChar2.Part43e

open Polynomial Char2Chowla.Part27a1
attribute [local instance] fintypeMonicDegK
abbrev F := (ZMod 2)[X]

/-- Unnormalized correlation on the full monic degree layer. -/
noncomputable def correlationSum (n : ℕ) : ℤ :=
  ∑ x : MonicDegK (ZMod 2) n, muK x.1 * muK (x.1+1)

private noncomputable def translateOne {n : ℕ} (hn : 0<n) (x : MonicDegK (ZMod 2) n) :
    MonicDegK (ZMod 2) n := by
  have hd : (1:F).natDegree < x.1.natDegree := by simpa [x.2.2] using hn
  exact ⟨x.1+1, x.2.1.add_of_left (by rw [degree_eq_natDegree one_ne_zero, degree_eq_natDegree x.2.1.ne_zero]; exact_mod_cast hd),
    (natDegree_add_eq_left_of_natDegree_lt hd).trans x.2.2⟩

theorem correlationSum_mod_two {n : ℕ} (hn : 0<n) : (correlationSum n : ZMod 2) = 0 := by
  classical
  unfold correlationSum
  push_cast
  apply Finset.sum_ninvolution (translateOne hn)
  · intro x
    simp only [translateOne,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    rw [mul_comm (muK (x.1+1) : ZMod 2)]
    exact CharTwo.add_self_eq_zero _
  · intro x _ h
    have eq : x.1+1=x.1 := congrArg Subtype.val h
    simp at eq
  · simp
  · intro x
    apply Subtype.ext
    simp [translateOne,add_assoc,CharTwo.add_self_eq_zero]

/-- Direct reduction of the positive-degree tail to the binary coefficient
field gives the zero power series. The fourth-bit series requires division
in the integers before reduction. -/
theorem direct_binary_tail_zero :
    PowerSeries.mk (fun n : ℕ => (correlationSum (n+1) : ZMod 2)) = 0 := by
  ext n
  simp [correlationSum_mod_two]

end SuperPolyChar2.Part43e
