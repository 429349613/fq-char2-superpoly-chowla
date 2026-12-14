import Char2Chowla.Part27a1FrobSplitAndMobiusFq
import Mathlib.Tactic.LinearCombination

/-! Exact symmetry on the actual monic layer for arbitrary moving degree
< n, including the unit gate. No squarefree assumption on h is needed. -/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

omit [Fintype K] [CharP K 2] in
theorem shift_unit_self {h F : K[X]} :
    IsCoprime h (F+h) ↔ IsCoprime h F := by
  constructor
  · rintro ⟨a,b,hb⟩
    exact ⟨a+b,b,by linear_combination hb⟩
  · rintro ⟨a,b,hb⟩
    exact ⟨a-b,b,by linear_combination hb⟩

def monicMovingShift {n : ℕ} {h : K[X]} (hd : h.degree < n) :
    MonicDegK K n ≃ MonicDegK K n := by
  let f : MonicDegK K n → MonicDegK K n := fun F => ⟨F.val+h, by
    have hlt : h.degree < F.val.degree := by
      rw [degree_eq_natDegree F.property.1.ne_zero,F.property.2]
      exact hd
    exact ⟨F.property.1.add_of_left hlt,
      (natDegree_add_eq_left_of_degree_lt hlt).trans F.property.2⟩⟩
  have hInv : Function.Involutive f := fun F => Subtype.ext (by
    change (F.val+h)+h = F.val
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero])
  exact ⟨f,f,hInv,hInv⟩

theorem gated_moving_bracket_comm {n : ℕ} {h : K[X]} (hd : h.degree < n)
    (A B : K[X] → ℝ) :
    (∑ F : MonicDegK K n, if IsCoprime h F.val then A F.val * B (F.val+h) else 0) =
      ∑ F : MonicDegK K n, if IsCoprime h F.val then B F.val * A (F.val+h) else 0 := by
  classical
  apply Fintype.sum_equiv (monicMovingShift hd)
  intro F
  change (if IsCoprime h F.val then A F.val * B (F.val+h) else 0) =
    if IsCoprime h (F.val+h) then B (F.val+h) * A ((F.val+h)+h) else 0
  rw [shift_unit_self, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  simp [mul_comm]

end
end SuperPolyChar2.Part63
