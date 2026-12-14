/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source attribution: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu).
Modified: only finite-place equations. Local finite-type constructors are
adapted from FullBoxMomentsClosure; no characteristic-three theorem is used.
-/
module

public import TowerPort.SplitBound

@[expose] public section

open Polynomial HayesCharacters HayesCharacters.TowerPoints HayesCharacters.MomentBounds
  HayesCharacters.LangFiberCorrespondence

namespace TowerPort

noncomputable section
open Classical
universe u

@[instance_reducible] private def truncatedFinite (K : Type u) [Field K] [Fintype K] (m : ℕ) :
    Fintype (Truncated K m) :=
  Fintype.ofEquiv (Fin ((X : K[X]) ^ (m + 1)).natDegree → K)
    (AdjoinRoot.powerBasisAux' (monic_X_pow (R := K) (m + 1))).equivFun.toEquiv.symm

@[instance_reducible] private def unitFinite (K : Type u) [Field K] [Fintype K] (m : ℕ) :
    Fintype (Truncated K m)ˣ := by
  letI := truncatedFinite K m
  exact Fintype.ofFinite _

theorem top_zero_subsingleton (E : Type u) [Field E] [Fintype E] :
    Subsingleton (Top E 0) :=
  (Nat.card_eq_one_iff_unique.mp (by rw [top_card, pow_zero])).1

/-- No equation at infinity. Only distinct finite centers with arbitrary positive
multiplicities (local truncation indices mᵢ count multiplicity minus one). -/
def finiteSolvable {E : Type u} [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] {n : ℕ} (γ : Fin n → E) (m : Fin n → ℕ)
    (c : ∀ i : Fin n, (Truncated E (m i))ˣ)
    (x : {x : E // ∀ i : Fin n, x ≠ γ i}) : Prop :=
  ∃ Y : ∀ i : Fin n, (Truncated E (m i))ˣ, ∀ i : Fin n,
    frobTruncUnits E p f (m i) (Y i) * (Y i)⁻¹ = truncLinUnit (m i) (x.property i) * (c i)⁻¹

/-- A nonempty purely finite Lang fibre supplies J distinct points to the
split-Lang count; the zeroth top group contributes a single fixed coordinate. -/
theorem J_le_of_finiteSolvable {F E : Type u} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (ι : F →+* E) (hF : Fintype.card F = p ^ f)
    {n : ℕ} (γ : Fin n → E) (m : Fin n → ℕ) (c : ∀ i : Fin n, (Truncated E (m i))ˣ)
    [∀ i : Fin n, Fintype (Truncated E (m i))ˣ] [Fintype (Top E 0)]
    (x : {x : E // ∀ i : Fin n, x ≠ γ i}) (h : finiteSolvable p f γ m c x) :
    J (p ^ f) 0 m ≤ splitLangCount p f γ m 0 (c, 1) x.val x.property := by
  obtain ⟨Y, hY⟩ := h
  have : Subsingleton (Top E 0) := top_zero_subsingleton E
  have hfix : ∀ a : F, (ι a) ^ (p ^ f) = ι a := fun a => by
    rw [← map_pow, ← hF, FiniteField.pow_card]
  let e (i : Fin n) :=
    (langFibreEquivFixed (frobTruncUnits E p f (m i))
      (truncLinUnit (m i) (x.property i) * (c i)⁻¹) (Y i) (hY i)).trans
        (frobTruncUnitsFixedEquiv p f ι hF hfix (m i))
  let embed : (∀ i : Fin n, Fˣ × (Fin (m i) → F)) →
      (∀ i : Fin n, (Truncated E (m i))ˣ) × Top E 0 :=
    fun z => (fun i => ((e i).symm (z i)).val, 1)
  have hinj : Function.Injective embed := by
    intro z z' he
    funext i
    apply (e i).symm.injective
    exact Subtype.ext (congrFun (congrArg Prod.fst he) i)
  have hcard : (Finset.univ : Finset (∀ i : Fin n, Fˣ × (Fin (m i) → F))).card =
      J (p ^ f) 0 m := by
    rw [Finset.card_univ, Fintype.card_pi]
    simp only [J, pow_zero, one_mul, Fintype.card_prod, Fintype.card_units,
      Fintype.card_fun, Fintype.card_fin, hF]
  rw [← hcard]
  unfold splitLangCount
  refine Finset.card_le_card_of_injOn embed ?_ hinj.injOn
  intro z _
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun i => ((e i).symm (z i)).property, Subsingleton.elim _ _⟩

/-- Finite-only upper bound for arbitrary twists, no top group, no geometric or
analytic hypothesis: the input is a fixed injection of distinct finite centers.
All constants are independent of the twist and the extension field. -/
theorem finiteSolvable_card_le {F E : Type u} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (ι : F →+* E) (hF : Fintype.card F = p ^ f)
    {n : ℕ} (γ : Fin n → E) (hγ : Function.Injective γ)
    (m : Fin n → ℕ) (c : ∀ i : Fin n, (Truncated E (m i))ˣ)
    (S : ℕ) (hE : Fintype.card E = S ^ 2) (hS : ∃ e, S = p ^ e)
    (hD : D (p ^ f) 0 m ^ 2 + 6 * D (p ^ f) 0 m + 5 ≤ S) :
    J (p ^ f) 0 m * (Finset.univ.filter (finiteSolvable p f γ m c)).card ≤
      S ^ 2 + (2 * D (p ^ f) 0 m + 4) * S + 2 * J (p ^ f) 0 m := by
  let : ∀ i : Fin n, Fintype (Truncated E (m i))ˣ := fun i => unitFinite E (m i)
  have : Subsingleton (Top E 0) := top_zero_subsingleton E
  let : Fintype (Top E 0) := Fintype.ofSubsingleton (1 : Top E 0)
  let A := Finset.univ.filter (finiteSolvable p f γ m c)
  let w (x : {x : E // ∀ i : Fin n, x ≠ γ i}) := splitLangCount p f γ m 0 (c, 1) x.val x.property
  calc
    _ = ∑ _x ∈ A, J (p ^ f) 0 m := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ x ∈ A, w x := Finset.sum_le_sum fun x hx =>
      J_le_of_finiteSolvable p f ι hF γ m c x (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x, w x := Finset.sum_le_sum_of_subset (Finset.subset_univ A)
    _ ≤ _ := sum_splitLang_le p f ι hF γ hγ m 0 (c, 1) S hE hS hD

end
end TowerPort

#print axioms TowerPort.top_zero_subsingleton
#print axioms TowerPort.J_le_of_finiteSolvable
#print axioms TowerPort.finiteSolvable_card_le
