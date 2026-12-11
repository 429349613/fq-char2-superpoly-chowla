import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination

/-! # Reindexing criterion for conductor selection on a finite group -/
namespace SuperPolyChar2.Part53ConductorFilter
open Finset
open scoped Classical

theorem translation_vanish {G : Type*} [Group G] [Fintype G]
    (f : G→ℂ) (g : G) (z : ℂ) (hn : z≠1)
    (e : ∀ x, f (x*g)=z*f x) :
    ∑ x, f x = 0 := by
  have h : (∑ x, f x) = z*(∑ x, f x) := by
    rw [mul_sum]
    simp_rw [←e]
    exact (Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)).symm
  have h' : (z-1)*(∑ x, f x)=0 := by
    rw [sub_mul,one_mul,←h,sub_self]
  exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hn)

end SuperPolyChar2.Part53ConductorFilter
#print axioms SuperPolyChar2.Part53ConductorFilter.translation_vanish

