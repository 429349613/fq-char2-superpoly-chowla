import SuperPolyChar2.Part46fSignedReduction

/-! # Grouping three rough prime factors into an asymmetric two-box cover -/
namespace SuperPolyChar2.Part54CTransitionCover

open Finset Polynomial UniqueFactorizationMonoid Part46a
open scoped Classical BigOperators

variable {K : Type*} [Field K]

theorem rough_three_can_group {F : K[X]} {z : ℕ} (hF : F.Monic)
    (hr : Rough z F) (hc : (normalizedFactors F).card = 3) :
    ∃ P V : K[X], F = P*V ∧ P.Monic ∧ Irreducible P ∧ V.Monic ∧
      z ≤ P.natDegree ∧ 3*P.natDegree ≤ F.natDegree ∧
      V.natDegree = F.natDegree-P.natDegree ∧ Rough z V := by
  have hp : ∃ P ∈ normalizedFactors F, 3*P.natDegree ≤ F.natDegree := by
    by_contra! h
    have hh : ∀ a ∈ (normalizedFactors F).map natDegree, F.natDegree/3+1 ≤ a := by
      intro a ha
      obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp ha
      have := h p hp
      omega
    have H := Multiset.card_nsmul_le_sum hh
    simp only [Multiset.card_map, nsmul_eq_mul, Nat.cast_id, sum_natDegree_normalizedFactors,hc] at H
    omega
  obtain ⟨P,hm,hdegree⟩ := hp
  obtain ⟨hi,hP,hPV⟩ := (Polynomial.mem_normalizedFactors_iff hF.ne_zero).mp hm
  obtain ⟨V,hV⟩ := hPV
  have hVmon : V.Monic := hP.of_mul_monic_left (hV ▸ hF)
  have hsum := natDegree_mul hP.ne_zero hVmon.ne_zero
  refine ⟨P,V,hV,hP,hi,hVmon,hr P hm,hdegree,?_,?_⟩
  · rw [hV, hsum]
    omega
  · intro R hR
    apply hr
    rw [hV, normalizedFactors_mul hP.ne_zero hVmon.ne_zero, Multiset.mem_add]
    exact Or.inr hR

/-- A nonnegative product cover needs no unique rule for choosing the factor. -/
theorem sum_over_cover {α β : Type*} (S : Finset α) (T : Finset β)
    (product : β → α) (H : α → ℝ) (hH : ∀ x, 0 ≤ H x)
    (cover : ∀ x ∈ S, ∃ b ∈ T, product b = x) :
    ∑ x ∈ S, H x ≤ ∑ b ∈ T, H (product b) := by
  by_cases he : S = ∅
  · rw [he, sum_empty]; exact sum_nonneg (fun b _ => hH (product b))
  have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨x0,hx0⟩ := hS
  obtain ⟨b0,_,_⟩ := cover x0 hx0
  let f (x : α) := if hx : x ∈ S then Classical.choose (cover x hx) else b0
  have hf (x : α) (hx : x ∈ S) : f x ∈ T ∧ product (f x) = x := by
    simpa only [f, dite_eq_left hx] using (Classical.choose_spec (cover x hx))
  have hi : Set.InjOn f (↑S : Set α) := by
    intro x hx y hy hxy
    exact ((hf x hx).2.symm.trans (congrArg product hxy)).trans (hf y hy).2
  have hsub : S.image f ⊆ T := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact (hf x hx).1
  exact Finset.sum_le_sum_of_injOn f hi hsub
    (fun x hx => le_of_eq (congrArg H (hf x hx).2.symm)) (fun b _ _ => hH (product b))

end SuperPolyChar2.Part54CTransitionCover

#print axioms SuperPolyChar2.Part54CTransitionCover.rough_three_can_group
#print axioms SuperPolyChar2.Part54CTransitionCover.sum_over_cover
