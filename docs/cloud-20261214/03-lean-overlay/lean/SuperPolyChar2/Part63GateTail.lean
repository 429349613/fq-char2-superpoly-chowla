import Char2Chowla.Part27b2ABinPackAndRankinFq
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Uniform counting for high-degree divisor gates on an actual monic box.
No assertion that the h-dependent gate has constant degree is required. -/
namespace SuperPolyChar2.Part63
open Polynomial Finset
open scoped Classical
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A

variable {K : Type*} [Field K] [Fintype K]

theorem high_divisor_gate_card (n L : ℕ) (S : Finset K[X])
    (hm : ∀ D ∈ S, D.Monic) (hL : ∀ D ∈ S, L ≤ D.natDegree) :
    ((S.biUnion fun D => dvdFinsetK K n D)).card ≤ S.card * qK K ^ (n-L) := by
  classical
  apply card_biUnion_le_card_mul
  intro D hD
  rw [card_monicDegK_dvd n (hm D hD)]
  split
  · exact Nat.pow_le_pow_right (by have := Fintype.card_pos (α := K); exact this)
      (Nat.sub_le_sub_left (hL D hD) n)
  · exact Nat.zero_le _

end SuperPolyChar2.Part63
