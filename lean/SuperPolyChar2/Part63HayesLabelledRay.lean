import SuperPolyChar2.Part63HayesFiberWeight

/-! Exact conversion from counted finite points labelled by the actual
joint ray to the moment input. The pointwise label, the geometric fibre
bound, and the trace comparison are kept visible. -/

namespace SuperPolyChar2.Part63

open Finset Polynomial Char2Chowla.Part27a1
open Part53RaySeries Part53RayPolynomial Part53RayEuler Part53HayesUnits
open scoped Classical
noncomputable section

variable {K A : Type*} [Field K] [Fintype K]

omit [Fintype K] in
theorem rayCharacterUnits_nonprincipal {M : K[X]} {k : ℕ} (χ : Ray M k →* ℂ)
    (hnp : ∃ g, χ g ≠ 1) : χ.toHomUnits ≠ 1 := by
  obtain ⟨g,hg⟩ := hnp
  intro ht
  exact hg (congrArg (fun ψ : Ray M k →* ℂˣ => (ψ g : ℂ)) ht)

theorem splitFiberData_of_actual_ray_labels {M : K[X]} (hm : M.Monic) {k : ℕ}
    (χ : Ray M k →* ℂ) (hnp : ∃ g, χ g ≠ 1) (j : ℕ)
    (S : Finset A) (label : A → Ray M k) (N E D : ℝ)
    (hcount : ∀ g, labelledFiberCard S label g ≤ (N+E)/(Nat.card (Ray M k):ℝ))
    (htotal : N-D ≤ (S.card:ℝ))
    (htrace : ((rayWeight M k χ).trace j).re = ∑ x ∈ S, (χ (label x)).re) :
    Nonempty (SplitFiberData (-((rayWeight M k χ).trace j).re) N E D) := by
  let : Fintype (AdjoinRoot M) := Part46l4.residueFintype hm
  let : Fintype (Trunc K k) := Part46l4.residueFintype ((monic_X (R:=K)).pow _)
  let : Fintype (Ray M k) := Fintype.ofFinite _
  rw [htrace]
  exact splitFiberData_of_labelled_points S label χ.toHomUnits
    (rayCharacterUnits_nonprincipal χ hnp) N E D
    (fun g => by simpa only [Nat.card_eq_fintype_card] using hcount g) htotal

/-- Count fibres in the split ray group G before transferring the phase
to the original ray. No surjectivity and no nonprincipal pullback on G are
needed. In particular, the denominator is the size of the split group. -/
theorem splitFiberData_of_split_ray_pullback {G : Type*} [CommGroup G] [Fintype G]
    {M : K[X]} {k : ℕ} (χ : Ray M k →* ℂ) (j : ℕ) (pull : G →* Ray M k)
    (S : Finset A) (label : A → G) (N E D : ℝ)
    (hcount : ∀ g, labelledFiberCard S label g ≤ (N+E)/(Fintype.card G:ℝ))
    (htotal : N-D ≤ (S.card:ℝ))
    (htrace : ((rayWeight M k χ).trace j).re = ∑ x ∈ S, (χ (pull (label x))).re) :
    Nonempty (SplitFiberData (-((rayWeight M k χ).trace j).re) N E D) := by
  rw [htrace]
  exact splitFiberData_of_labelled_points_allow_principal S label
    (χ.comp pull).toHomUnits N E D hcount htotal

end
end SuperPolyChar2.Part63