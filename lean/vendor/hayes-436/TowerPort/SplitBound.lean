/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author of source material: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
Modified for Part63 compatibility: no characteristic-three moment import. The proof
combines the generic closure with a depth-only estimate and specializes to p = 2.
-/
module

public import TowerPort.Closure

@[expose] public section

open Polynomial HayesCharacters HayesCharacters.TowerPoints HayesCharacters.MomentBounds
  HayesCharacters.MovedPointBound HayesCharacters.TowerDomainDescent
  HayesCharacters.LangFiberCorrespondence

namespace TowerPort

noncomputable section
open Classical

universe u

/-- Cardinality of the split ray target at the base-field size Q. Depth mᵢ
corresponds to the local modulus (X - γᵢ)^(mᵢ+1). -/
def J (Q ell : ℕ) {n : ℕ} (m : Fin n → ℕ) : ℕ :=
  Q ^ ell * ∏ i : Fin n, (Q - 1) * Q ^ m i

/-- Pole budget, independent of the extension-field twist. -/
def D (Q ell : ℕ) {n : ℕ} (m : Fin n → ℕ) : ℕ :=
  J Q ell m * ((n + 1) * (Q * ell * ell + ∑ i : Fin n, (Q + Q * m i * m i))) + 1

theorem degree_eq_J {E : Type u} [Field E] [Fintype E] {n : ℕ}
    (Q ell : ℕ) (γ : Fin n → E) (m : Fin n → ℕ)
    (cFin : ∀ i : Fin n, (Truncated E (m i))ˣ) :
    affineTowerDeg Q ell (placeSpecOfTwists γ m cFin) n = J Q ell m := by
  unfold affineTowerDeg J
  refine congrArg (Q ^ ell * ·) (Finset.prod_congr rfl fun i _ => ?_)
  have hd : (placeSpecOfTwists γ m cFin i.val).depth = m i := by
    dsimp only [placeSpecOfTwists]; rw [dite_eq_left i.isLt]
  rw [hd]

theorem pole_eq_D {E : Type u} [Field E] [Fintype E] {n : ℕ}
    (Q ell : ℕ) (γ : Fin n → E) (m : Fin n → ℕ)
    (cFin : ∀ i : Fin n, (Truncated E (m i))ˣ) :
    uniformPointBound_D Q ell (placeSpecOfTwists γ m cFin) n = D Q ell m := by
  unfold uniformPointBound_D uniformClearMax D
  have hs :
      (∑ i : Fin n, (Q + Q * (placeSpecOfTwists γ m cFin i.val).depth *
        (placeSpecOfTwists γ m cFin i.val).depth)) =
        ∑ i : Fin n, (Q + Q * m i * m i) :=
    Finset.sum_congr rfl fun i _ => by
      have hd : (placeSpecOfTwists γ m cFin i.val).depth = m i := by
        dsimp only [placeSpecOfTwists]; rw [dite_eq_left i.isLt]
      rw [hd]
  rw [degree_eq_J, hs]

/-- The field- and depth-uniform split-Lang upper estimate, with domain, fixed
field and distinct-place obligations discharged, for every prime characteristic. -/
theorem sum_splitLang_le {F E : Type u} [Field F] [Fintype F] [Field E] [Fintype E]
    (p f : ℕ) [Fact p.Prime] [CharP E p] (ι : F →+* E)
    (hF : Fintype.card F = p ^ f) {n : ℕ} (γ : Fin n → E) (hγ : Function.Injective γ)
    (m : Fin n → ℕ) (ell : ℕ)
    (c : (∀ i : Fin n, (Truncated E (m i))ˣ) × Top E ell)
    [∀ i : Fin n, Fintype (Truncated E (m i))ˣ] [Fintype (Top E ell)]
    (S : ℕ) (hE : Fintype.card E = S ^ 2) (hS : ∃ e, S = p ^ e)
    (hD : D (p ^ f) ell m ^ 2 + 6 * D (p ^ f) ell m + 5 ≤ S) :
    (∑ x : {x : E // ∀ i : Fin n, x ≠ γ i},
       splitLangCount p f γ m ell c x.val x.property) ≤
      S ^ 2 + (2 * D (p ^ f) ell m + 4) * S + 2 * J (p ^ f) ell m := by
  have hp : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hq : 2 ≤ p ^ f := by
    rw [← hF]
    exact Fintype.one_lt_card
  have hf : 1 ≤ f := by
    by_contra! h
    rw [show f = 0 by omega, pow_zero] at hq
    omega
  have hfix : ∀ a : F, (ι a) ^ (p ^ f) = ι a := fun a => by
    rw [← map_pow, ← hF, FiniteField.pow_card]
  have hS' : ∃ e, S = ringChar E ^ e := by
    rw [show ringChar E = p from ringChar.eq_iff.mpr (inferInstance : CharP E p)]
    exact hS
  let places := placeSpecOfTwists γ m c.1
  have hc : ∀ i : Fin n, (places i.val).center = γ i := fun i => by
    dsimp only [places, placeSpecOfTwists]; rw [dite_eq_left i.isLt]
  have hd : ∀ i j : Fin n, (places i.val).center = (places j.val).center → i = j :=
    fun i j h => hγ ((hc i).symm.trans (h.trans (hc j)))
  have hSD : uniformPointBound_D (p ^ f) ell places n ^ 2 +
      6 * uniformPointBound_D (p ^ f) ell places n + 5 ≤ S := by
    unfold places
    rw [pole_eq_D]
    exact hD
  have hdom :
      let a : ℕ → E := fun k => truncCoeff ell c.2⁻¹.val.val k
      let b : ℕ → E := fun k => truncCoeff ell c.2⁻¹.val.val (k + 1)
      IsDomain (genericClosureStage E (p ^ f) hq ell a b places n).Ring :=
    genericClosureDomainHyp_proved E p f hp hf hq ell _ _ places n hd
  have h := sum_splitLang_le_of_closureGeneric p f hq ι hF hfix γ m ell c S hE hS' hSD hdom
  change _ ≤ S ^ 2 + (2 * uniformPointBound_D (p ^ f) ell (placeSpecOfTwists γ m c.1) n + 4) * S +
    2 * affineTowerDeg (p ^ f) ell (placeSpecOfTwists γ m c.1) n at h
  rw [pole_eq_D, degree_eq_J] at h
  exact h

/-- Characteristic two, including one-element depth-zero factors and an empty finite part. -/
theorem sum_splitLang_le_charTwo {F E : Type u} [Field F] [Fintype F] [Field E] [Fintype E]
    [CharP E 2] (f : ℕ) (ι : F →+* E) (hF : Fintype.card F = 2 ^ f)
    {n : ℕ} (γ : Fin n → E) (hγ : Function.Injective γ)
    (m : Fin n → ℕ) (ell : ℕ)
    (c : (∀ i : Fin n, (Truncated E (m i))ˣ) × Top E ell)
    [∀ i : Fin n, Fintype (Truncated E (m i))ˣ] [Fintype (Top E ell)]
    (e : ℕ) (hE : Fintype.card E = 2 ^ (e * 2))
    (hD : D (2 ^ f) ell m ^ 2 + 6 * D (2 ^ f) ell m + 5 ≤ 2 ^ e) :
    (∑ x : {x : E // ∀ i : Fin n, x ≠ γ i},
       splitLangCount 2 f γ m ell c x.val x.property) ≤
      (2 ^ e) ^ 2 + (2 * D (2 ^ f) ell m + 4) * 2 ^ e + 2 * J (2 ^ f) ell m :=
  sum_splitLang_le 2 f ι hF γ hγ m ell c (2 ^ e)
    (hE.trans (pow_mul (2 : ℕ) e 2)) ⟨e, rfl⟩ hD

end
end TowerPort

#print axioms TowerPort.degree_eq_J
#print axioms TowerPort.pole_eq_D
#print axioms TowerPort.sum_splitLang_le
#print axioms TowerPort.sum_splitLang_le_charTwo
