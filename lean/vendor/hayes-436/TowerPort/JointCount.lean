/-
Part63 compatibility, arbitrary indexing set for the actual geometric count.
Uses Ruiyi Zhang's Apache-2.0 HayesCharacters tower (see PORT-NOTICE.md).
-/
import TowerPort.JointBridge

open Finset SuperPolyChar2.Part63

namespace TowerPort

noncomputable section
open Classical
universe u v

variable {F E : Type u} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] [CharP F 2] [CharP E 2]

/-- An exact reindexing of the good points, leaving both the native coefficient
Frobenius and the split Lang summand unchanged. The constants D and J are fixed
before E, and do not depend on its extension degree, twist or ordering. -/
theorem joint_count_le {n : ℕ} (γ : Fin n → E) (hγ : Function.Injective γ)
    (m : Fin n → ℕ) (k : ℕ) [Fintype (SplitFiberBox E m k)]
    {A : Type v} [Fintype A]
    (equi : A ≃ {x : E // ∀ i : Fin n, x ≠ γ i}) (a : A → SplitFiberBox E m k)
    (ha : ∀ x, a x = jointLabel γ m k (equi x))
    (S : ℕ) (hE : Fintype.card E = S ^ 2) (hS : ∃ e, S = 2 ^ e)
    (hD : D (Fintype.card F) k m ^ 2 + 6 * D (Fintype.card F) k m + 5 ≤ S) (z : A) :
    ((∑ x : A, (univ.filter fun y => splitFiberSolution F (a x) (a z) y).card : ℕ) : ℝ) ≤
      Fintype.card E + ((2 * (D (Fintype.card F) k m : ℝ) + 4) * S + 2 * J (Fintype.card F) k m) := by
  obtain ⟨f, _, hF⟩ := FiniteField.card F 2
  have hD' := hD
  rw [hF] at hD'
  let g := splitBoxNormBase F E m k (a z)
  have hb := native_joint_fiber_card_le 2 (f : ℕ) hF γ hγ m k g S hE hS hD'
  rw [← hF, splitFiberBox_card, ← hE, Nat.add_assoc] at hb
  have hc :
      (univ.filter fun x => splitBoxNormBase F E m k (a x) = g).card =
      (univ.filter fun x => splitBoxNormBase F E m k (jointLabel γ m k x) = g).card := by
    refine Finset.card_bij (fun x _ => equi x) ?_ (fun _ _ _ _ h => equi.injective h) ?_
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, by rw [← ha]; exact (mem_filter.mp hx).2⟩
    · intro x hx
      refine ⟨equi.symm x, mem_filter.mpr ⟨mem_univ _, ?_⟩, equi.apply_symm_apply x⟩
      rw [ha, equi.apply_symm_apply]
      exact (mem_filter.mp hx).2
  rw [← hc] at hb
  change _ * (univ.filter fun x => splitBoxNormBase F E m k (a x) =
    splitBoxNormBase F E m k (a z)).card ≤ _ at hb
  rw [splitBoxNormBase_count F univ a (a z)] at hb
  have hcast := Nat.cast_le (α := ℝ) |>.mpr hb
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
  exact hcast

/-- A direct level-independent labelled-fibre interface for characteristic two. -/
theorem joint_labelled_le {n : ℕ} (γ : Fin n → E) (hγ : Function.Injective γ)
    (m : Fin n → ℕ) (k : ℕ) [Fintype (SplitFiberBox F m k)]
    (S : ℕ) (hE : Fintype.card E = S ^ 2) (hS : ∃ e, S = 2 ^ e)
    (hD : D (Fintype.card F) k m ^ 2 + 6 * D (Fintype.card F) k m + 5 ≤ S)
    (g : SplitFiberBox F m k) :
    labelledFiberCard univ (fun x => splitBoxNormBase F E m k (jointLabel γ m k x)) g ≤
      ((S : ℝ) ^ 2 + (2 * (D (Fintype.card F) k m : ℝ) + 4) * S + 2 * J (Fintype.card F) k m) /
        (Fintype.card (SplitFiberBox F m k) : ℝ) := by
  obtain ⟨f, _, hF⟩ := FiniteField.card F 2
  rw [hF] at hD ⊢
  exact native_joint_labelled_le 2 (f : ℕ) hF γ hγ m k g S hE hS hD

end
end TowerPort

#print axioms TowerPort.joint_count_le
#print axioms TowerPort.joint_labelled_le
