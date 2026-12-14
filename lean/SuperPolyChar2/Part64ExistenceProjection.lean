import SuperPolyChar2.Part64Definitions

/-! Projection from the normalized count limit to existence. This file
does not assert the analytic limit: the final module supplies that proof. -/
namespace SuperPolyChar2.Part64
open Polynomial Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology

theorem eventually_witnesses_of_uniformLimit {K : Type*}
    [Field K] [Fintype K] [CharP K 2] (u : UniformLimit K) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ H : K[X], Admissible n H →
      ∃ P Q : K[X], P.Monic ∧ Q.Monic ∧ Irreducible P ∧ Irreducible Q ∧
        P.natDegree = n ∧ Q.natDegree = n - 1 ∧ H = P + Q := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (u 1 (by norm_num))
  refine ⟨max N 2, le_max_right _ _, fun n hn H ha => ?_⟩
  refine witnesses_of_count_pos (Nat.pos_of_ne_zero ?_)
  intro hz
  have h := hN n ((le_max_left _ _).trans hn) H ha
  simp [hz, Real.dist_eq] at h

private theorem zmod_two_monic_of_ne_zero {F : Polynomial (ZMod 2)}
    (hF : F ≠ 0) : F.Monic := by
  show F.leadingCoeff = 1
  have h := leadingCoeff_ne_zero.mpr hF
  revert h
  generalize F.leadingCoeff = a
  fin_cases a
  · intro ha
    exact (ha rfl).elim
  · intro _
    rfl

/-- With the asymptotic in hand this has exactly the board's quantifiers
and conclusion. The final unconditional statement is in a later file. -/
theorem strong_goldbach_f2t_of_uniformLimit (u : UniformLimit (ZMod 2)) :
    ∃ N₀ : ℕ, ∀ F : Polynomial (ZMod 2), N₀ ≤ F.natDegree →
      (Polynomial.X ^ 2 + Polynomial.X) ∣ F →
      ∃ P Q : Polynomial (ZMod 2), Irreducible P ∧ Irreducible Q ∧
        P.natDegree = F.natDegree ∧ Q.natDegree < F.natDegree ∧ F = P + Q := by
  obtain ⟨N, hN, ht⟩ := eventually_witnesses_of_uniformLimit u
  refine ⟨N, fun F hF hdiv => ?_⟩
  have hdeg : 2 ≤ F.natDegree := hN.trans hF
  have h0 : F ≠ 0 := by
    intro h
    simp [h] at hdeg
  have ha : Admissible F.natDegree F := ⟨zmod_two_monic_of_ne_zero h0, rfl, fun _ => by
    simpa only [mul_add, mul_one, pow_two] using hdiv⟩
  obtain ⟨P, Q, _, _, hP, hQ, hdP, hdQ, hs⟩ := ht _ hF F ha
  exact ⟨P, Q, hP, hQ, hdP, by omega, hs⟩

end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.eventually_witnesses_of_uniformLimit
#print axioms SuperPolyChar2.Part64.strong_goldbach_f2t_of_uniformLimit

