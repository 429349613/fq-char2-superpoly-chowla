import SuperPolyChar2.Part60Defs

/-!
# The complementary-factor rows for marked divisors

The marked factors are C and D. Fixing Q and B leaves one free monic
parameter of degree j + d - n. The two estimates use this same change
of variables, with the profile hypothesis needed only for the second.
-/

namespace SuperPolyChar2.Part60

open Finset Polynomial Part46f Part46h1 Part59 Char2Chowla.Part27a1
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- A nonzero term forces both fixed factors to be units modulo the shift
and coprime to each other. -/
theorem dualRow_zero {h Q B : K[X]} {j d : ℕ} (ha : ¬admissible h Q B) :
    dualRow h j d Q B = 0 := by
  apply sum_eq_zero
  intro C _
  apply sum_eq_zero
  intro D _
  split
  · rename_i he
    split
    · rename_i hb
      unfold monicSign
      apply ite_eq_right
      intro hc
      have hu := IsCoprime.add_mul_left_left_iff (x := Q * D) (y := h) (z := (1 : K[X]))
      rw [mul_one, ← he] at hu
      exact ha (admissible_of_unit he (hu.mp (IsCoprime.mul_left_iff.mpr ⟨hb, hc⟩)))
    · rfl
  · rfl

/-- The reduced origin and the exact double sign sum for a deep row. -/
theorem dualRow_origin {h Q B : K[X]} {n j d : ℕ} (m : MarkedDegrees n j d)
    (deep : 14*j < 15*d) (hh : h.natDegree ≤ 2)
    (hQ : Q ∈ monics K (n-d)) (hB : B ∈ monics K (n-j)) (ha : admissible h Q B) :
    ∃ C₀ Z₀ : K[X], C₀.degree < Q.degree ∧
      Z₀.natDegree ≤ max (B.natDegree - 1) (2 - Q.natDegree) ∧
      B * C₀ = Q * Z₀ + h ∧
      dualRow h j d Q B = signSum h Q B C₀ Z₀ (j+d-n) true := by
  obtain ⟨qm, qd⟩ := mem_monic_layer.mp hQ
  obtain ⟨bm, bd⟩ := mem_monic_layer.mp hB
  obtain ⟨C₀, Z₀, hc, hz, he⟩ := fixedOrigin_exists bm qm ha.1 hh
  refine ⟨C₀, Z₀, hc, hz, he, ?_⟩
  rcases m with ⟨_, _, _, _, _⟩
  have hL : 3 ≤ j+d-n := by omega
  have hC : Q.natDegree + (j+d-n) = j := by omega
  have hD : B.natDegree + (j+d-n) = d := by omega
  have hs := sum_fixedPairs_ite bm qm ha.1 hc hz he hL (fun C D => monicSign h C D true)
  rw [hC, hD] at hs
  simpa only [dualRow, ite_eq_left ha.2.1, signSum] using hs

/-- The full row bound counts the free parameter without using a profile. -/
theorem dualRow_trivial {h Q B : K[X]} {n j d : ℕ} (m : MarkedDegrees n j d)
    (deep : 14*j < 15*d) (hh : h.natDegree ≤ 2)
    (hQ : Q ∈ monics K (n-d)) (hB : B ∈ monics K (n-j)) :
    |dualRow h j d Q B| ≤ (qK K:ℝ)^(j+d-n) := by
  by_cases ha : admissible h Q B
  · obtain ⟨C₀, Z₀, _, _, _, heq⟩ := dualRow_origin m deep hh hQ hB ha
    rw [heq]
    exact signSum_trivial ..
  · rw [dualRow_zero ha, abs_zero]
    positivity

/-- On rows with small repeated-factor degree, the double sign profile
bounds the actual row by the finite trace budget. -/
theorem dualRow_profile {h Q B : K[X]} {n j d : ℕ} (m : MarkedDegrees n j d)
    (deep : 14*j < 15*d) (hh : h.natDegree ≤ 2) (hg : DeepProfiles h)
    (hQ : Q ∈ monics K (n-d)) (hB : B ∈ monics K (n-j))
    (hr : 1000 * (rho Q + rho B) ≤ n) :
    |dualRow h j d Q B| ≤ traceBudget (qK K) 4 (j+d) (j+d-n) (rho Q + rho B) := by
  by_cases ha : admissible h Q B
  · obtain ⟨C₀, Z₀, hc, hz, he, heq⟩ := dualRow_origin m deep hh hQ hB ha
    obtain ⟨b, hb, hs⟩ := hg m deep hQ hB ha hr hc hz he
    rw [heq]
    exact hs.trans hb.weighted_le
  · rw [dualRow_zero ha, abs_zero]
    exact traceBudget_nonneg ..

end
end SuperPolyChar2.Part60
