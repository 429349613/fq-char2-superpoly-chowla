import SuperPolyChar2.Part40fChangeVariable

/-! # The exceptional orbits of translation on binary polynomials -/

namespace SuperPolyChar2.Part43a

open Polynomial Char2Chowla.Part27a1
open scoped Classical

local notation "A" => Polynomial (ZMod 2)

/-- The quotient coordinate for the translation of order two. -/
noncomputable def asCoordinate : A := X^2 + X

noncomputable def translating (F : A) : A := F.comp (X+1)

theorem translate_asCoordinate : translating asCoordinate = asCoordinate := by
  simp only [translating, asCoordinate, add_comp, pow_comp, X_comp, add_sq,
    show (2:A) = 0 from CharP.cast_eq_zero A 2]
  ring_nf
  rw [show (2:A) = 0 from CharP.cast_eq_zero A 2]
  simp

theorem translate_comp_asCoordinate (G : A) : translating (G.comp asCoordinate) =
    G.comp asCoordinate := by
  change (G.comp asCoordinate).comp (X+1) = _
  rw [comp_assoc, show asCoordinate.comp (X+1) = asCoordinate from translate_asCoordinate]

private theorem exists_as_coordinates (F : A) :
    ∃ G H : A, F = G.comp asCoordinate + X * H.comp asCoordinate := by
  induction F using Polynomial.induction_on with
  | C a => exact ⟨C a, 0, by simp⟩
  | add a b ha hb =>
    obtain ⟨G,H,h⟩ := ha
    obtain ⟨U,V,h'⟩ := hb
    exact ⟨G+U,H+V,by rw [h,h',add_comp,add_comp]; ring⟩
  | monomial n a h =>
    obtain ⟨G,H,h⟩ := h
    refine ⟨X*H,G+H,?_⟩
    rw [pow_succ, ← mul_assoc, h, mul_comp, X_comp, add_comp, asCoordinate]
    linear_combination -(H.comp (X^2 + X)) * X * (CharTwo.add_self_eq_zero (1:A))

private theorem translation_difference (G H : A) :
    translating (G.comp asCoordinate + X * H.comp asCoordinate) =
      G.comp asCoordinate + X * H.comp asCoordinate + H.comp asCoordinate := by
  unfold translating
  rw [add_comp, mul_comp, X_comp, comp_assoc, comp_assoc,
    show asCoordinate.comp (X+1) = asCoordinate from translate_asCoordinate]
  ring

theorem translation_fixed_iff (F : A) :
    translating F = F ↔ ∃ G : A, F = G.comp asCoordinate := by
  constructor
  · obtain ⟨G,H,h⟩ := exists_as_coordinates F
    rw [h, translation_difference]
    intro he
    have hH : H.comp asCoordinate = 0 := by linear_combination he
    exact ⟨G, by rw [hH]; simp⟩
  · rintro ⟨G,rfl⟩
    exact translate_comp_asCoordinate G

theorem translation_swapped_iff (F : A) :
    translating F = F+1 ↔ ∃ G : A, F = X+G.comp asCoordinate := by
  constructor
  · obtain ⟨G,H,h⟩ := exists_as_coordinates F
    rw [h, translation_difference]
    intro he
    have hH : H.comp asCoordinate = 1 := add_left_cancel he
    exact ⟨G, by rw [hH]; ring⟩
  · rintro ⟨G,rfl⟩
    change (X+G.comp asCoordinate).comp (X+1) = _
    rw [add_comp, X_comp, show (G.comp asCoordinate).comp (X+1) = G.comp asCoordinate
      from translate_comp_asCoordinate G]
    ring

theorem mu_translate (F : A) : muK (translating F) = muK F := by
  have h := SuperPolyChar2.Part40f.mu_ringEquiv (Polynomial.taylorEquiv (1:ZMod 2)).toRingEquiv F
  change muK (Polynomial.taylor 1 F) = muK F at h
  simpa only [Polynomial.taylor_apply, C_1, translating] using h

/-- A swapped orbit contributes its squarefree indicator to the signed correlation. -/
theorem swapped_orbit_weight {F : A} (h : translating F = F+1) :
    muK F * muK (F+1) = if Squarefree F then 1 else 0 := by
  rw [← h, mu_translate, ← sq]
  by_cases hs : Squarefree F
  · simp [muK, hs]
    exact neg_one_pow_eq_or ..
  · simp [muK, hs]

/-- Substitution by the Artin–Schreier coordinate preserves and reflects squarefreeness. -/
theorem squarefree_comp_asCoordinate (G : A) : Squarefree (G.comp asCoordinate) ↔ Squarefree G := by
  have hd : asCoordinate.natDegree = 2 := by
    unfold asCoordinate
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_pow, natDegree_X]
  constructor
  · intro hs Q hQ
    have hu : IsUnit (Q.comp asCoordinate) := hs _ (by
      simpa only [map_mul, Polynomial.coe_compRingHom_apply] using
        (map_dvd (compRingHom asCoordinate) hQ))
    have hn := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_comp, hd] at hn
    have hne : Q ≠ 0 := by
      rintro rfl
      simp at hu
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hne]
    exact_mod_cast (by omega : Q.natDegree = 0)
  · intro hs
    have hsep := PerfectField.separable_iff_squarefree.mpr hs
    apply PerfectField.separable_iff_squarefree.mp
    change IsCoprime _ _
    rw [derivative_comp]
    have he : derivative asCoordinate = 1 := by
      simp [asCoordinate, derivative_pow]
      exact CharP.cast_eq_zero _ 2
    rw [he, one_mul]
    exact IsCoprime.map hsep (compRingHom asCoordinate)

end SuperPolyChar2.Part43a
