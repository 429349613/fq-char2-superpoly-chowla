/-
Copyright (c) 2026 Changlong Du. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Depends on upstream `Char2Chowla` (`CappuChira/fq-char2-full-chowla-collapse`, MIT license).
-/
import SuperPolyChar2.Part34a1SquareDivisorReduction

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Frontier 5A-1 — Part 34a: Dilated Axis Frobenius Algebra, 3x3 Reduction & Zero-Loss AP Tails
-/

namespace SuperPolyChar2.Part34

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2D
open SuperPolyChar2.Part32a
open SuperPolyChar2.Part32b
open SuperPolyChar2.Part32c
open SuperPolyChar2.Part32d
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (degreeLT F n) := fintypeDegreeLTK F n

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n
/-! ## Section 2: Dilated `π`-Axis Frobenius Algebra & Exact `3×3` Determinant Reduction (Lemmas 1.1 & 1.2) -/

theorem axisE_mul_sq (π c G : K[X]) : axisE π (c ^ 2 * G) = c * axisE π G := by
  have h : π * (c ^ 2 * G) = (c * axisE π G) ^ 2 + Polynomial.X * (c * axisD π G) ^ 2 := by
    have hid := axis_frob_identity π G
    calc π * (c ^ 2 * G) = c ^ 2 * (π * G) := by ring
      _ = c ^ 2 * ((axisE π G) ^ 2 + Polynomial.X * (axisD π G) ^ 2) := by rw [hid]
      _ = _ := by ring
  change split0K (π * (c ^ 2 * G)) = c * axisE π G
  rw [h, split0K_frob]

theorem axisD_mul_sq (π c G : K[X]) : axisD π (c ^ 2 * G) = c * axisD π G := by
  have h : π * (c ^ 2 * G) = (c * axisE π G) ^ 2 + Polynomial.X * (c * axisD π G) ^ 2 := by
    have hid := axis_frob_identity π G
    calc π * (c ^ 2 * G) = c ^ 2 * (π * G) := by ring
      _ = c ^ 2 * ((axisE π G) ^ 2 + Polynomial.X * (axisD π G) ^ 2) := by rw [hid]
      _ = _ := by ring
  change split1K (π * (c ^ 2 * G)) = c * axisD π G
  rw [h, split1K_frob]

theorem axisE_dil (π c G a : K[X]) : axisE π (c ^ 2 * G + a) = c * axisE π G + axisE π a := by
  rw [axisE_add, axisE_mul_sq]

theorem axisD_dil (π c G a : K[X]) : axisD π (c ^ 2 * G + a) = c * axisD π G + axisD π a := by
  rw [axisD_add, axisD_mul_sq]

theorem axisD_dil_shift (π c G a W : K[X]) :
    axisD π (c ^ 2 * (G + π * W ^ 2) + a) = axisD π (c ^ 2 * G + a) := by
  rw [show c ^ 2 * (G + π * W ^ 2) + a = (c ^ 2 * G + a) + π * (c * W) ^ 2 by ring]
  exact axisD_add_pi_mul_sq π (c ^ 2 * G + a) (c * W)

theorem axisE_dil_shift (π c G a W : K[X]) :
    axisE π (c ^ 2 * (G + π * W ^ 2) + a) = axisE π (c ^ 2 * G + a) + π * c * W := by
  rw [show c ^ 2 * (G + π * W ^ 2) + a = (c ^ 2 * G + a) + π * (c * W) ^ 2 by ring,
    axisE_add_pi_mul_sq, mul_assoc]

theorem axisD_dil_other_shift (π π' c G a W : K[X]) :
    axisD π (c ^ 2 * (G + π' * W ^ 2) + a) = axisD π (c ^ 2 * G + a) + c * axisDet π π' * W := by
  rw [show c ^ 2 * (G + π' * W ^ 2) + a = (c ^ 2 * G + a) + π' * (c * W) ^ 2 by ring,
    axisD_add_other_pi_mul_sq]
  ring

omit [Fintype K] [CharP K 2] in
theorem dil_monic_and_deg {n' : ℕ} {c G a : K[X]}
    (hcm : c.Monic) (hGm : G.Monic) (hGd : G.natDegree = n') (ha : a.natDegree < n') :
    (c ^ 2 * G + a).Monic ∧ (c ^ 2 * G + a).natDegree = n' + 2 * c.natDegree := by
  have hc2G_m : (c ^ 2 * G).Monic := (hcm.pow 2).mul hGm
  have hc2G_d : (c ^ 2 * G).natDegree = n' + 2 * c.natDegree := by
    rw [Polynomial.natDegree_mul (hcm.pow 2).ne_zero hGm.ne_zero, hcm.natDegree_pow 2, hGd]; omega
  have hlt : a.degree < (c ^ 2 * G).degree := by
    rw [Polynomial.degree_eq_natDegree hc2G_m.ne_zero, hc2G_d]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_of_lt_of_le ha (Nat.le_add_right n' _)))
  exact ⟨hc2G_m.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hc2G_d]⟩

theorem dil_axisD_monic_and_deg {n' r₀ dD : ℕ} {π c G a : K[X]}
    (hπm : π.Monic) (hπd : π.natDegree = r₀) (hodd : n' + r₀ = 2 * dD + 1)
    (hcm : c.Monic) (hGm : G.Monic) (hGd : G.natDegree = n') (ha : a.natDegree < n') :
    (axisD π (c ^ 2 * G + a)).Monic ∧
    (axisD π (c ^ 2 * G + a)).natDegree = dD + c.natDegree ∧
    (axisE π (c ^ 2 * G + a)).natDegree ≤ dD + c.natDegree := by
  obtain ⟨hm, hd⟩ := dil_monic_and_deg hcm hGm hGd ha
  have hmul : (π * (c ^ 2 * G + a)).natDegree = 2 * (dD + c.natDegree) + 1 := by
    rw [Polynomial.natDegree_mul hπm.ne_zero hm.ne_zero, hπd, hd]; omega
  exact axisD_monic_and_deg_of_odd_prod hπm hm hmul

theorem muK_dil_axis_case1 {π c G a : K[X]} (hπ : Irreducible π)
    (hnd : ¬ (π ∣ axisD π (c ^ 2 * G + a))) (W : K[X]) :
    muK (c ^ 2 * (G + π * W ^ 2) + a) =
      -muK ((axisE π (c ^ 2 * G + a) + (π * c) * W) ^ 2 + Polynomial.X * (axisD π (c ^ 2 * G + a)) ^ 2) := by
  rw [show c ^ 2 * (G + π * W ^ 2) + a = (c ^ 2 * G + a) + π * (c * W) ^ 2 by ring,
    muK_axis_case1 hπ hnd (c * W), mul_assoc]

theorem muK_dil_axis_case2 {π c G a : K[X]} (hπm : π.Monic) (hπ : Irreducible π)
    (hd : π ∣ axisD π (c ^ 2 * G + a)) (W : K[X]) :
    muK (c ^ 2 * (G + π * W ^ 2) + a) =
      -case2IndicatorK π (axisE π (c ^ 2 * G + a) /ₘ π) (axisD π (c ^ 2 * G + a) /ₘ π) (c * W) *
        muK ((axisE π (c ^ 2 * G + a) /ₘ π + c * W) ^ 2 +
          Polynomial.X * (axisD π (c ^ 2 * G + a) /ₘ π) ^ 2) := by
  rw [show c ^ 2 * (G + π * W ^ 2) + a = (c ^ 2 * G + a) + π * (c * W) ^ 2 by ring]
  exact muK_axis_case2 hπm hπ hd (c * W)

theorem dil_case1_frobNorm_eq (π c F : K[X]) (y : K[X] × K[X]) :
    axisE π F + (π * c) * frobNormMapK y =
      frobNormMapK (genLamAffineK (π * c) (splitPairK (axisE π F)) y) := by
  rw [frobNormMapK_genLamAffineK, frobNormMapK_splitPairK, add_comm]

theorem dil_case2_frobNorm_eq (π c F : K[X]) (y : K[X] × K[X]) :
    axisE π F /ₘ π + c * frobNormMapK y =
      frobNormMapK (genLamAffineK c (splitPairK (axisE π F /ₘ π)) y) := by
  rw [frobNormMapK_genLamAffineK, frobNormMapK_splitPairK, add_comm]

/-- Dilated 2-variable affine form `L^{dil}(G₀, G₁) = (c split₁ π) G₀ + (c split₀ π) G₁ + axisD π a`. -/
noncomputable def dilForm2K (π c a : K[X]) : AffineForm2K K where
  α₁ := c * split1K π
  α₀ := c * split0K π
  c := axisD π a

theorem dilForm2K_evalPoly (π c a G : K[X]) :
    (dilForm2K π c a).evalPoly G = axisD π (c ^ 2 * G + a) := by
  unfold AffineForm2K.evalPoly AffineForm2K.evalPair dilForm2K
  rw [axisD_dil, axisD_eq π G]; ring

theorem dilForm2K_det2 (π₁ π₂ c₁ c₂ a₁ a₂ : K[X]) :
    (dilForm2K π₁ c₁ a₁).det2 (dilForm2K π₂ c₂ a₂) = c₁ * c₂ * axisDet π₁ π₂ := by
  unfold AffineForm2K.det2 dilForm2K axisDet; ring

/-- Dilated `3×3` determinant `Δ_{3×3}^{dil}`. -/
noncomputable def dil3x3Det (π₁ π₂ π₃ c₁ c₂ c₃ a₁ a₂ a₃ : K[X]) : K[X] :=
  c₂ * c₃ * axisDet π₂ π₃ * axisD π₁ a₁ +
  c₁ * c₃ * axisDet π₁ π₃ * axisD π₂ a₂ +
  c₁ * c₂ * axisDet π₁ π₂ * axisD π₃ a₃

/-- Linear combination identity for `dil3x3Det`: valid for ALL `G : K[X]`. -/
theorem dil3x3Det_eq_linear_comb (π₁ π₂ π₃ c₁ c₂ c₃ a₁ a₂ a₃ G : K[X]) :
    dil3x3Det π₁ π₂ π₃ c₁ c₂ c₃ a₁ a₂ a₃ =
      c₂ * c₃ * axisDet π₂ π₃ * axisD π₁ (c₁ ^ 2 * G + a₁) +
      c₁ * c₃ * axisDet π₁ π₃ * axisD π₂ (c₂ ^ 2 * G + a₂) +
      c₁ * c₂ * axisDet π₁ π₂ * axisD π₃ (c₃ ^ 2 * G + a₃) := by
  have hp := axisPlucker_zero π₁ π₂ π₃ G
  simp only [axisD_dil]; unfold dil3x3Det
  linear_combination -(c₁ * c₂ * c₃) * hp

/-- **Lemma 1.2 (Exact Dilated `3×3` Determinant Reduction)**:
`d₁ d₂ d₃ * Δ_{3×3}^{dil} = D^2 * axis3x3Det(π₁, π₂, π₃, h₁, h₂, h₃)` identically! -/
theorem mul_dil3x3Det_eq_sq_mul_axis3x3Det
    {π₁ π₂ π₃ D r₀ d₁ d₂ d₃ c₁ c₂ c₃ a₁ a₂ a₃ h₁ h₂ h₃ : K[X]}
    (hdc1 : d₁ * c₁ = D) (hdc2 : d₂ * c₂ = D) (hdc3 : d₃ * c₃ = D)
    (hda1 : d₁ ^ 2 * a₁ = r₀ + h₁) (hda2 : d₂ ^ 2 * a₂ = r₀ + h₂) (hda3 : d₃ ^ 2 * a₃ = r₀ + h₃) :
    d₁ * d₂ * d₃ * dil3x3Det π₁ π₂ π₃ c₁ c₂ c₃ a₁ a₂ a₃ =
      D ^ 2 * axis3x3Det π₁ π₂ π₃ h₁ h₂ h₃ := by
  have h1 : d₁ * axisD π₁ a₁ = axisD π₁ (r₀ + h₁) := by rw [← axisD_mul_sq, hda1]
  have h2 : d₂ * axisD π₂ a₂ = axisD π₂ (r₀ + h₂) := by rw [← axisD_mul_sq, hda2]
  have h3 : d₃ * axisD π₃ a₃ = axisD π₃ (r₀ + h₃) := by rw [← axisD_mul_sq, hda3]
  rw [axis3x3Det_eq_linear_comb π₁ π₂ π₃ r₀ h₁ h₂ h₃, ← h1, ← h2, ← h3]
  unfold dil3x3Det
  calc d₁ * d₂ * d₃ *
        (c₂ * c₃ * axisDet π₂ π₃ * axisD π₁ a₁ +
         c₁ * c₃ * axisDet π₁ π₃ * axisD π₂ a₂ +
         c₁ * c₂ * axisDet π₁ π₂ * axisD π₃ a₃)
      = (d₂ * c₂) * (d₃ * c₃) * axisDet π₂ π₃ * (d₁ * axisD π₁ a₁) +
        (d₁ * c₁) * (d₃ * c₃) * axisDet π₁ π₃ * (d₂ * axisD π₂ a₂) +
        (d₁ * c₁) * (d₂ * c₂) * axisDet π₁ π₂ * (d₃ * axisD π₃ a₃) := by ring
    _ = _ := by rw [hdc1, hdc2, hdc3]; ring

/-- **Dilated Case A Cross-Collision Identity**:
`d₁ d₂ (c₂ D₁(G) + c₁ D₂(G)) = D * axisD π (h₁ + h₂)`. -/
theorem dil_caseA_cross_identity {π D r₀ d₁ d₂ c₁ c₂ a₁ a₂ h₁ h₂ G : K[X]}
    (hdc1 : d₁ * c₁ = D) (hdc2 : d₂ * c₂ = D)
    (hda1 : d₁ ^ 2 * a₁ = r₀ + h₁) (hda2 : d₂ ^ 2 * a₂ = r₀ + h₂) :
    d₁ * d₂ * (c₂ * axisD π (c₁ ^ 2 * G + a₁) + c₁ * axisD π (c₂ ^ 2 * G + a₂)) =
      D * axisD π (h₁ + h₂) := by
  have h1 : d₁ * axisD π a₁ = axisD π (r₀ + h₁) := by rw [← axisD_mul_sq, hda1]
  have h2 : d₂ * axisD π a₂ = axisD π (r₀ + h₂) := by rw [← axisD_mul_sq, hda2]
  have hsum : axisD π (r₀ + h₁) + axisD π (r₀ + h₂) = axisD π (h₁ + h₂) := by
    rw [← axisD_add, show r₀ + h₁ + (r₀ + h₂) = (r₀ + r₀) + (h₁ + h₂) by ring, add_self_polyK, zero_add]
  have htwo : (2 : K[X]) = 0 := two_eq_zero_polyK
  simp only [axisD_dil]
  calc d₁ * d₂ * (c₂ * (c₁ * axisD π G + axisD π a₁) + c₁ * (c₂ * axisD π G + axisD π a₂))
      = (2 : K[X]) * (d₁ * d₂ * c₁ * c₂ * axisD π G) +
        (d₂ * c₂) * (d₁ * axisD π a₁) + (d₁ * c₁) * (d₂ * axisD π a₂) := by ring
    _ = D * (axisD π (r₀ + h₁) + axisD π (r₀ + h₂)) := by rw [htwo, zero_mul, zero_add, hdc1, hdc2, h1, h2]; ring
    _ = D * axisD π (h₁ + h₂) := by rw [hsum]

/-! ## Section 3: Lemma 1.3 (Factor Absorption), Zero-Loss AP Tails & `detMertensSum` Product Bound -/

omit [Fintype K] [CharP K 2] in
theorem j0SmoothSqfK_monic (j₀ : ℕ) (M : K[X]) : (j0SmoothSqfK j₀ M).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)

omit [Fintype K] [CharP K 2] in
/-- **Lemma 1.3(1) (Prime-by-Prime Squarefull Factor Absorption)**:
For any nonzero `g, M : K[X]`, `deg(sqfullPartK (g * M)) ≤ 2 * deg g + deg(sqfullPartK M)`. -/
theorem sqfullPartK_natDegree_mul_le {g M : K[X]} (hg : g ≠ 0) (hM : M ≠ 0) :
    (sqfullPartK (g * M)).natDegree ≤ 2 * g.natDegree + (sqfullPartK M).natDegree := by
  have hsq_deg : ∀ f : K[X], (sqfullPartK f).natDegree =
      ∑ P ∈ (irredSuppK f).filter (fun P => 2 ≤ multK f P), multK f P * P.natDegree := fun f => by
    unfold sqfullPartK
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => (monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1).pow _)]
    exact Finset.sum_congr rfl (fun P hP => (monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1).natDegree_pow _)
  set S := irredSuppK (g * M)
  have hS_mon : ∀ P ∈ S, P.Monic := fun _ hP => monic_of_mem_irredSuppK hP
  have hS_pr : ∀ P ∈ S, Prime P := fun _ hP => prime_of_mem_irredSuppK hP
  have hgm_ge : ∀ P ∈ S, (if 2 ≤ multK (g * M) P then multK (g * M) P else 0) ≤
      2 * multK g P + (if 2 ≤ multK M P then multK M P else 0) := fun P _ => by
    rw [multK_mul hg hM]; split_ifs <;> omega
  have hsum_gm : (sqfullPartK (g * M)).natDegree =
      ∑ P ∈ S, (if 2 ≤ multK (g * M) P then multK (g * M) P else 0) * P.natDegree := by
    rw [hsq_deg, Finset.sum_filter]
    exact Finset.sum_congr rfl (fun P _ => by split_ifs <;> simp)
  have hsum_g : (∑ P ∈ S, multK g P * P.natDegree) ≤ g.natDegree := by
    have hdvd : (∏ P ∈ S, P ^ multK g P) ∣ g := by
      refine Finset.prod_dvd_of_coprime ?_ (fun P hP =>
        (pow_dvd_iff_multK_le (hS_mon P hP) (hS_pr P hP) hg _).mpr le_rfl)
      intro P hP Q hQ hne
      exact (((hS_pr P hP).irreducible.coprime_iff_not_dvd.mpr (fun hd =>
        hne (monic_prime_dvd_prime_eq (hS_mon P hP) (hS_mon Q hQ) (hS_pr P hP) (hS_pr Q hQ) hd))).pow_left).pow_right
    have hle := Polynomial.natDegree_le_of_dvd hdvd hg
    rw [Polynomial.natDegree_prod_of_monic S _ (fun P hP => (hS_mon P hP).pow _)] at hle
    exact (Finset.sum_congr rfl (fun P hP => ((hS_mon P hP).natDegree_pow _).symm)).trans_le hle
  have hsum_M : (∑ P ∈ S, (if 2 ≤ multK M P then multK M P else 0) * P.natDegree) ≤ (sqfullPartK M).natDegree := by
    rw [hsq_deg]
    have hrew : (∑ P ∈ S, (if 2 ≤ multK M P then multK M P else 0) * P.natDegree) =
        ∑ P ∈ S.filter (fun P => 2 ≤ multK M P), multK M P * P.natDegree := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl (fun P _ => by split_ifs <;> simp)
    rw [hrew]
    have hsub : S.filter (fun P => 2 ≤ multK M P) ⊆ (irredSuppK M).filter (fun P => 2 ≤ multK M P) := fun P hP => by
      have hm := Finset.mem_filter.mp hP
      refine Finset.mem_filter.mpr ⟨(mem_irredSuppK_iff hM).mpr ⟨hS_mon P hm.1, (hS_pr P hm.1).irreducible,
        (dvd_iff_multK_pos (hS_mon P hm.1) (hS_pr P hm.1) hM).mpr (by omega)⟩, hm.2⟩
    exact Finset.sum_le_sum_of_subset hsub
  rw [hsum_gm]
  calc ∑ P ∈ S, (if 2 ≤ multK (g * M) P then multK (g * M) P else 0) * P.natDegree
      ≤ ∑ P ∈ S, (2 * multK g P + (if 2 ≤ multK M P then multK M P else 0)) * P.natDegree :=
        Finset.sum_le_sum (fun P hP => Nat.mul_le_mul_right _ (hgm_ge P hP))
    _ = 2 * (∑ P ∈ S, multK g P * P.natDegree) +
          ∑ P ∈ S, (if 2 ≤ multK M P then multK M P else 0) * P.natDegree := by
        simp_rw [add_mul, mul_assoc]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * g.natDegree + (sqfullPartK M).natDegree :=
        Nat.add_le_add (Nat.mul_le_mul_left 2 hsum_g) hsum_M

omit [Fintype K] [CharP K 2] in
/-- **Lemma 1.3(2) (Prime-by-Prime `j₀`-Smooth Factor Absorption)**:
For any nonzero `g, M : K[X]`, `deg(j0SmoothSqfK j₀ (g * M)) ≤ deg g + deg(j0SmoothSqfK j₀ M)`. -/
theorem j0SmoothSqfK_natDegree_mul_le {j₀ : ℕ} {g M : K[X]} (hg : g ≠ 0) (hM : M ≠ 0) :
    (j0SmoothSqfK j₀ (g * M)).natDegree ≤ g.natDegree + (j0SmoothSqfK j₀ M).natDegree := by
  set S := (irredSuppK (sqfreePartK (g * M))).filter (fun P => P.natDegree ≤ j₀)
  set S_g := S.filter (fun P => P ∣ g)
  set S_M := S.filter (fun P => ¬ (P ∣ g))
  have hS_mon : ∀ P ∈ S, P.Monic := fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
  have hS_pr : ∀ P ∈ S, Prime P := fun _ hP => prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
  have hdeg_S : (j0SmoothSqfK j₀ (g * M)).natDegree = ∑ P ∈ S, P.natDegree :=
    Polynomial.natDegree_prod_of_monic S _ hS_mon
  have hdeg_g : (∑ P ∈ S_g, P.natDegree) ≤ g.natDegree := by
    have hdvd : (∏ P ∈ S_g, P) ∣ g := by
      refine Finset.prod_dvd_of_coprime ?_ (fun P hP => (Finset.mem_filter.mp hP).2)
      intro P hP Q hQ hne
      exact (hS_pr P (Finset.mem_filter.mp hP).1).irreducible.coprime_iff_not_dvd.mpr (fun hd =>
        hne (monic_prime_dvd_prime_eq (hS_mon P (Finset.mem_filter.mp hP).1)
          (hS_mon Q (Finset.mem_filter.mp hQ).1) (hS_pr P (Finset.mem_filter.mp hP).1)
          (hS_pr Q (Finset.mem_filter.mp hQ).1) hd))
    have hle := Polynomial.natDegree_le_of_dvd hdvd hg
    rwa [Polynomial.natDegree_prod_of_monic S_g _ (fun P hP => hS_mon P (Finset.mem_filter.mp hP).1)] at hle
  have hdeg_M : (∑ P ∈ S_M, P.natDegree) ≤ (j0SmoothSqfK j₀ M).natDegree := by
    have hsub : S_M ⊆ (irredSuppK (sqfreePartK M)).filter (fun P => P.natDegree ≤ j₀) := fun P hP => by
      have hm1 := Finset.mem_filter.mp hP
      have hm2 := Finset.mem_filter.mp hm1.1
      have hsq := mem_irredSuppK_sqfreePartK.mp hm2.1
      have hPm := hS_mon P hm1.1; have hPr := hS_pr P hm1.1
      have hmg0 : multK g P = 0 := by
        by_contra hne0
        exact hm1.2 ((dvd_iff_multK_pos hPm hPr hg).mpr (Nat.pos_of_ne_zero hne0))
      have hmM1 : multK M P = 1 := by have h := hsq.2; rw [multK_mul hg hM, hmg0, zero_add] at h; exact h
      have hPM : P ∈ irredSuppK M := (mem_irredSuppK_iff hM).mpr
        ⟨hPm, hPr.irreducible, (dvd_iff_multK_pos hPm hPr hM).mpr (by omega)⟩
      exact Finset.mem_filter.mpr ⟨mem_irredSuppK_sqfreePartK.mpr ⟨hPM, hmM1⟩, hm2.2⟩
    have hle := Finset.sum_le_sum_of_subset (f := Polynomial.natDegree) hsub
    rwa [← Polynomial.natDegree_prod_of_monic _ _ (fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)] at hle
  rw [hdeg_S, ← Finset.sum_filter_add_sum_filter_not S (fun P => P ∣ g)]
  exact Nat.add_le_add hdeg_g hdeg_M

omit [CharP K 2] in
theorem card_monicDegK_ap_dvd_eq {d : ℕ} {c' w' Q : K[X]}
    (hQm : Q.Monic) (hQcop : IsCoprime Q c') (hQd : Q.natDegree ≤ d) :
    ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => Q ∣ c' * M.1 + w')).card =
      qK K ^ (d - Q.natDegree) := by
  obtain ⟨v, u, hbez⟩ := hQcop
  set r0 := (-(u * w') - Polynomial.X ^ d) %ₘ Q
  have hr0_lt : r0 ∈ Polynomial.degreeLT K Q.natDegree := modByMonic_mem_degreeLTK hQm _
  have hr0_deg_lt : r0.degree < (d : WithBot ℕ) :=
    lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hr0_lt) (WithBot.coe_le_coe.mpr hQd)
  have hiff : ∀ M : MonicDegK K d,
      (Q ∣ c' * M.1 + w') ↔ Q ∣ (M.1 - Polynomial.X ^ d) - r0 := fun M => by
    have huc : Q ∣ u * c' - 1 := ⟨-v, by linear_combination hbez⟩
    have hr0_sub : Q ∣ (-(u * w') - Polynomial.X ^ d) - r0 := dvd_sub_modByMonic_K _ Q
    constructor
    · intro hd
      have h1 : Q ∣ M.1 + u * w' := by
        rw [show M.1 + u * w' = u * (c' * M.1 + w') - (u * c' - 1) * M.1 by ring]
        exact dvd_sub (dvd_mul_of_dvd_right hd u) (dvd_mul_of_dvd_left huc _)
      rw [show (M.1 - Polynomial.X ^ d) - r0 = (M.1 + u * w') + ((-(u * w') - Polynomial.X ^ d) - r0) by ring]
      exact dvd_add h1 hr0_sub
    · intro hd
      have h1 : Q ∣ M.1 + u * w' := by
        rw [show M.1 + u * w' = ((M.1 - Polynomial.X ^ d) - r0) - ((-(u * w') - Polynomial.X ^ d) - r0) by ring]
        exact dvd_sub hd hr0_sub
      rw [show c' * M.1 + w' = c' * (M.1 + u * w') - (u * c' - 1) * w' by ring]
      exact dvd_sub (dvd_mul_of_dvd_right h1 c') (dvd_mul_of_dvd_left huc _)
  have hQS_lt_fn : ∀ S : degreeLT K (d - Q.natDegree), (r0 + Q * S.1).degree < (Polynomial.X ^ d : K[X]).degree := fun S => by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hr0_deg_lt ?_)
    by_cases hS0 : S.1 = 0
    · rw [hS0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
    · rw [Polynomial.degree_eq_natDegree (mul_ne_zero hQm.ne_zero hS0), Polynomial.natDegree_mul hQm.ne_zero hS0]
      have hltS := natDegree_lt_of_mem_degreeLTK S.2 hS0; exact_mod_cast (by omega : Q.natDegree + S.1.natDegree < d)
  rw [← card_degreeLTK (K := K) (d - Q.natDegree), ← Finset.card_univ]
  symm
  refine Finset.card_bij
    (fun S _ => ⟨Polynomial.X ^ d + r0 + Q * S.1,
      by rw [add_assoc]; exact (Polynomial.monic_X_pow d).add_of_left (hQS_lt_fn S),
      by rw [add_assoc, Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_add_eq_left_of_degree_lt (hQS_lt_fn S)), Polynomial.natDegree_X_pow]⟩)
    (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr (by
      change Q ∣ (Polynomial.X ^ d + r0 + Q * S.1 - Polynomial.X ^ d) - r0
      rw [show Polynomial.X ^ d + r0 + Q * S.1 - Polynomial.X ^ d - r0 = Q * S.1 by ring]
      exact dvd_mul_right Q S.1)⟩)
    (fun S₁ _ S₂ _ heq => Subtype.ext (mul_left_cancel₀ hQm.ne_zero (add_left_cancel (congrArg Subtype.val heq))))
    (fun M hM => by
      obtain ⟨S, hS⟩ := (hiff M).mp (Finset.mem_filter.mp hM).2
      have hM_sub_lt : (M.1 - Polynomial.X ^ d).degree < (d : WithBot ℕ) := by
        have hMd : M.1.degree = (d : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree M.2.1.ne_zero, M.2.2]
        have hlt := Polynomial.degree_sub_lt_left (p := M.1) (q := Polynomial.X ^ d)
          (by rw [hMd, Polynomial.degree_X_pow]) M.2.1.ne_zero (by rw [M.2.1.leadingCoeff, (Polynomial.monic_X_pow d).leadingCoeff])
        rwa [hMd] at hlt
      have hQS_lt : (Q * S).degree < (d : WithBot ℕ) := by
        rw [← hS]; exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hM_sub_lt hr0_deg_lt)
      have hSm : S ∈ Polynomial.degreeLT K (d - Q.natDegree) := by
        by_cases hS0 : S = 0
        · rw [hS0]; exact Polynomial.mem_degreeLT.mpr (by simp)
        · have hlt : (Q * S).natDegree < d := by
            rw [Polynomial.degree_eq_natDegree (mul_ne_zero hQm.ne_zero hS0)] at hQS_lt; exact WithBot.coe_lt_coe.mp hQS_lt
          rw [Polynomial.natDegree_mul hQm.ne_zero hS0] at hlt
          exact mem_degreeLTK_of_natDegree_lt (by omega)
      refine ⟨⟨S, hSm⟩, Finset.mem_univ _, Subtype.ext ?_⟩; dsimp only; linear_combination -hS)

omit [CharP K 2] in
theorem card_monicDegK_ap_dvd_le_one {d : ℕ} {c' w' Q : K[X]}
    (hQm : Q.Monic) (hQcop : IsCoprime Q c') (hQd : d < Q.natDegree) :
    ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => Q ∣ c' * M.1 + w')).card ≤ 1 := by
  refine Finset.card_le_one.mpr (fun M₁ hM₁ M₂ hM₂ => ?_)
  have hQdiff : Q ∣ c' * (M₁.1 - M₂.1) := by
    rw [show c' * (M₁.1 - M₂.1) = (c' * M₁.1 + w') - (c' * M₂.1 + w') by ring]
    exact dvd_sub (Finset.mem_filter.mp hM₁).2 (Finset.mem_filter.mp hM₂).2
  have hQM : Q ∣ M₁.1 - M₂.1 := hQcop.dvd_of_dvd_mul_left hQdiff
  have hdeg_lt : (M₁.1 - M₂.1).degree < (Q.natDegree : WithBot ℕ) := by
    have hM1d : M₁.1.degree = (d : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree M₁.2.1.ne_zero, M₁.2.2]
    have hM2d : M₂.1.degree = (d : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree M₂.2.1.ne_zero, M₂.2.2]
    have hlt := Polynomial.degree_sub_lt_left (p := M₁.1) (q := M₂.1) (by rw [hM1d, hM2d])
      M₁.2.1.ne_zero (by rw [M₁.2.1.leadingCoeff, M₂.2.1.leadingCoeff])
    rw [hM1d] at hlt; exact lt_trans hlt (WithBot.coe_lt_coe.mpr hQd)
  exact Subtype.ext (sub_eq_zero.mp (eq_zero_of_dvd_of_mem_degreeLTK hQm (Polynomial.mem_degreeLT.mpr hdeg_lt) hQM))

omit [Fintype K] [CharP K 2] in
private theorem sqfullPartK_eq_sq_mul_cube (M : K[X]) :
    ∃ A B : K[X], A.Monic ∧ B.Monic ∧ sqfullPartK M = A ^ 2 * B ^ 3 := by
  set S := (irredSuppK M).filter (fun P => 2 ≤ multK M P)
  set B := ∏ P ∈ S.filter (fun P => Odd (multK M P)), P
  set A := ∏ P ∈ S, P ^ ((if Odd (multK M P) then multK M P - 3 else multK M P) / 2)
  have hSmon : ∀ P ∈ S, P.Monic := fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
  refine ⟨A, B, Polynomial.monic_prod_of_monic _ _ (fun P hP => (hSmon P hP).pow _),
    Polynomial.monic_prod_of_monic _ _ (fun P hP => hSmon P (Finset.mem_filter.mp hP).1), ?_⟩
  unfold sqfullPartK
  have hB3 : B ^ 3 = ∏ P ∈ S, P ^ (if Odd (multK M P) then 3 else 0) := by
    dsimp only [B]; rw [← Finset.prod_pow, ← Finset.prod_filter_mul_prod_filter_not S (fun P => Odd (multK M P))]
    have h1 : (∏ P ∈ S.filter (fun P => Odd (multK M P)), P ^ (if Odd (multK M P) then 3 else 0)) =
        ∏ P ∈ S.filter (fun P => Odd (multK M P)), P ^ 3 :=
      Finset.prod_congr rfl (fun P hP => by rw [ite_eq_left (Finset.mem_filter.mp hP).2])
    have h2 : (∏ P ∈ S.filter (fun P => ¬ Odd (multK M P)), P ^ (if Odd (multK M P) then 3 else 0)) = 1 :=
      Finset.prod_eq_one (fun P hP => by rw [ite_eq_right (Finset.mem_filter.mp hP).2, pow_zero])
    rw [h1, h2, mul_one]
  rw [hB3]; dsimp only [A]; rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun P hP => ?_)
  have hge2 : 2 ≤ multK M P := (Finset.mem_filter.mp hP).2
  rw [← pow_mul, ← pow_add]; congr 1
  by_cases hodd : Odd (multK M P)
  · rw [ite_eq_left hodd, ite_eq_left hodd]; rcases hodd with ⟨t, ht⟩; omega
  · rw [ite_eq_right hodd, ite_eq_right hodd]; rcases Nat.not_odd_iff_even.mp hodd with ⟨t, ht⟩; omega

/-- **Zero-`q^δ`-Loss Dilated AP Squarefull Tail** over `MonicDegK K d`. -/
theorem card_monicDegK_ap_sqfull_tail_le {d k hstar : ℕ} {c' w' : K[X]}
    (hc'm : c'.Monic) (hc'k : c'.natDegree ≤ k) (hcop : IsCoprime c' w')
    (hw' : w'.natDegree < c'.natDegree + d) (hkd : k ≤ d) :
    let Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
    (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => hstar < (sqfullPartK (c' * M.1 + w')).natDegree)).card : ℝ) / (qK K : ℝ) ^ d ≤
      Csqf * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) + Csqf * (k : ℝ) * (qK K : ℝ) ^ (-((d - k : ℕ) : ℝ) / 2) := by
  intro Csqf
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K))
  set r : ℝ := (qK K : ℝ) ^ (-(1 / 2 : ℝ))
  have hrpos : 0 < r := Real.rpow_pos_of_pos hqpos _
  have hrlt1 : r < 1 := by
    dsimp only [r]; rw [Real.rpow_neg hqpos.le]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hqgt1 (by norm_num))
  set C : ℝ := (1 - r)⁻¹
  have hC1 : 1 ≤ C := by dsimp only [C]; exact (one_le_inv₀ (by linarith)).mpr (by linarith)
  have hCsq : Csqf = C ^ 2 := rfl
  have hsqf_cnt_deg : ∀ h : ℕ,
      let Sqh : Finset K[X] := ((Finset.range (h / 3 + 1)).filter (fun b => 2 ∣ h - 3 * b)).biUnion (fun b =>
        ((Finset.univ : Finset (MonicDegK K ((h - 3 * b) / 2))) ×ˢ (Finset.univ : Finset (MonicDegK K b))).image
          (fun p => p.1.1 ^ 2 * p.2.1 ^ 3))
      (Sqh.card : ℝ) ≤ C * (qK K : ℝ) ^ ((h : ℝ) / 2) := fun h => by
    intro Sqh
    set T := (Finset.range (h / 3 + 1)).filter (fun b => 2 ∣ h - 3 * b)
    have hnat : Sqh.card ≤ ∑ b ∈ T, qK K ^ ((h - 3 * b) / 2) * qK K ^ b :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun b _ =>
        Finset.card_image_le.trans (by simp only [Finset.card_product, Finset.card_univ, card_monicDegK]; exact le_rfl)))
    have hR : (Sqh.card : ℝ) ≤ ∑ b ∈ T, (qK K : ℝ) ^ ((h : ℝ) / 2) * r ^ b := by
      have h1 : (Sqh.card : ℝ) ≤ ∑ b ∈ T, (qK K : ℝ) ^ ((h - 3 * b) / 2) * (qK K : ℝ) ^ b := by exact_mod_cast hnat
      refine h1.trans_eq (Finset.sum_congr rfl (fun b hb => ?_))
      have h2d := (Finset.mem_filter.mp hb).2
      have hb3 : 3 * b ≤ h := by have := Finset.mem_range.mp (Finset.mem_filter.mp hb).1; omega
      dsimp only [r]
      rw [← Real.rpow_natCast (qK K : ℝ) ((h - 3 * b) / 2), ← Real.rpow_natCast (qK K : ℝ) b,
        ← Real.rpow_natCast ((qK K : ℝ) ^ _) b, ← Real.rpow_mul hqpos.le, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
      congr 1; rcases h2d with ⟨a, ha⟩
      have haR : ((h - 3 * b) / 2 : ℕ) = a := by omega
      have hsumR : (2 : ℝ) * (a : ℝ) + 3 * (b : ℝ) = (h : ℝ) := by exact_mod_cast (by omega : 2 * a + 3 * b = h)
      rw [haR]; linarith
    have hsum_b : (∑ b ∈ T, r ^ b) ≤ C := by
      calc ∑ b ∈ T, r ^ b ≤ ∑ b ∈ Finset.range (h / 3 + 1), r ^ b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ = (1 - r ^ (h / 3 + 1)) / (1 - r) := by rw [geom_sum_eq hrlt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hrpos.le (h / 3 + 1)]) (by linarith)
        _ = C := one_div _
    calc (Sqh.card : ℝ) ≤ (qK K : ℝ) ^ ((h : ℝ) / 2) * ∑ b ∈ T, r ^ b := by rw [Finset.mul_sum]; exact hR
      _ ≤ (qK K : ℝ) ^ ((h : ℝ) / 2) * C := mul_le_mul_of_nonneg_left hsum_b (by positivity)
      _ = C * (qK K : ℝ) ^ ((h : ℝ) / 2) := mul_comm _ _
  have hFM_props : ∀ M : MonicDegK K d, (c' * M.1 + w').Monic ∧ (c' * M.1 + w').natDegree = c'.natDegree + d := fun M => by
    have hcm := hc'm.mul M.2.1
    have hcd : (c' * M.1).natDegree = c'.natDegree + d := by rw [Polynomial.natDegree_mul hc'm.ne_zero M.2.1.ne_zero, M.2.2]
    have hlt : w'.degree < (c' * M.1).degree := by
      rw [Polynomial.degree_eq_natDegree hcm.ne_zero, hcd]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hw')
    exact ⟨hcm.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hcd]; exact hw'), hcd]⟩
  have hslice_h : ∀ h : ℕ,
      (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => (sqfullPartK (c' * M.1 + w')).natDegree = h)).card : ℝ) ≤
        if h ≤ d then C * (qK K : ℝ) ^ d * r ^ h else C * (qK K : ℝ) ^ ((h : ℝ) / 2) := fun h => by
    set Fh := (Finset.univ : Finset (MonicDegK K d)).filter (fun M => (sqfullPartK (c' * M.1 + w')).natDegree = h)
    set Sqh : Finset K[X] := ((Finset.range (h / 3 + 1)).filter (fun b => 2 ∣ h - 3 * b)).biUnion (fun b =>
      ((Finset.univ : Finset (MonicDegK K ((h - 3 * b) / 2))) ×ˢ (Finset.univ : Finset (MonicDegK K b))).image
        (fun p => p.1.1 ^ 2 * p.2.1 ^ 3))
    set Sqh_cop := Sqh.filter (fun H => H.Monic ∧ H.natDegree = h ∧ IsCoprime H c')
    have hcov : Fh ⊆ Sqh_cop.biUnion (fun H => (Finset.univ : Finset (MonicDegK K d)).filter (fun M => H ∣ c' * M.1 + w')) := by
      intro M hM
      have hdeg_sf := (Finset.mem_filter.mp hM).2
      have hFm := hFM_props M
      set H := sqfullPartK (c' * M.1 + w')
      obtain ⟨A, B, hAm, hBm, hAB⟩ := sqfullPartK_eq_sq_mul_cube (c' * M.1 + w')
      have hdeg_AB : 2 * A.natDegree + 3 * B.natDegree = h := by
        change (sqfullPartK (c' * M.1 + w')).natDegree = h at hdeg_sf
        rw [← hdeg_sf, hAB, Polynomial.natDegree_mul (hAm.pow 2).ne_zero (hBm.pow 3).ne_zero, hAm.natDegree_pow 2, hBm.natDegree_pow 3]
      have hH_sq : H ∈ Sqh :=
        Finset.mem_biUnion.mpr ⟨B.natDegree, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨A.natDegree, by omega⟩⟩,
          Finset.mem_image.mpr ⟨(⟨A, hAm, by omega⟩, ⟨B, hBm, rfl⟩), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hAB.symm⟩⟩
      have hHdvd : H ∣ c' * M.1 + w' :=
        ⟨sqfreePartK (c' * M.1 + w'), by rw [mul_comm (sqfullPartK _), ← monic_eq_sqfreePartK_mul_sqfullPartK hFm.1]⟩
      have hHcop : IsCoprime H c' := by
        have h1 : IsCoprime (c' * M.1 + w') c' := by rw [add_comm]; exact hcop.symm.add_mul_left_left M.1
        rcases hHdvd with ⟨Q, hQ⟩; rw [hQ] at h1; exact h1.of_mul_left_left
      exact Finset.mem_biUnion.mpr ⟨H, Finset.mem_filter.mpr ⟨hH_sq, sqfullPartK_monic _, hdeg_sf, hHcop⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ M, hHdvd⟩⟩
    have h1 : (Fh.card : ℝ) ≤ ∑ H ∈ Sqh_cop,
        (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => H ∣ c' * M.1 + w')).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hSq_card : (Sqh_cop.card : ℝ) ≤ C * (qK K : ℝ) ^ ((h : ℝ) / 2) :=
      (show (Sqh_cop.card : ℝ) ≤ (Sqh.card : ℝ) by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)).trans (hsqf_cnt_deg h)
    split_ifs with hhd
    · refine h1.trans ?_
      calc _ ≤ ∑ _H ∈ Sqh_cop, (qK K : ℝ) ^ (d - h) := Finset.sum_le_sum (fun H hH => by
              obtain ⟨_, hHm, hHd, hHcop⟩ := Finset.mem_filter.mp hH
              rw [card_monicDegK_ap_dvd_eq hHm hHcop (hHd.symm ▸ hhd), hHd]; push_cast; exact le_rfl)
        _ = (Sqh_cop.card : ℝ) * (qK K : ℝ) ^ (d - h) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C * (qK K : ℝ) ^ ((h : ℝ) / 2)) * (qK K : ℝ) ^ (d - h) := mul_le_mul_of_nonneg_right hSq_card (by positivity)
        _ = C * (qK K : ℝ) ^ d * r ^ h := by
            dsimp only [r]; rw [← Real.rpow_natCast (qK K : ℝ) (d - h), ← Real.rpow_natCast (qK K : ℝ) d,
              ← Real.rpow_natCast ((qK K : ℝ) ^ _) h, ← Real.rpow_mul hqpos.le, mul_assoc, ← Real.rpow_add hqpos,
              mul_assoc, ← Real.rpow_add hqpos]
            congr 2; rw [Nat.cast_sub hhd]; ring
    · refine h1.trans ?_
      calc _ ≤ ∑ _H ∈ Sqh_cop, (1 : ℝ) := Finset.sum_le_sum (fun H hH => by
              obtain ⟨_, hHm, hHd, hHcop⟩ := Finset.mem_filter.mp hH
              exact_mod_cast card_monicDegK_ap_dvd_le_one hHm hHcop (by omega))
        _ = (Sqh_cop.card : ℝ) := by simp
        _ ≤ C * (qK K : ℝ) ^ ((h : ℝ) / 2) := hSq_card
  set S := (Finset.univ : Finset (MonicDegK K d)).filter (fun M => hstar < (sqfullPartK (c' * M.1 + w')).natDegree)
  have hS_part : S.card = ∑ h ∈ Finset.Icc (hstar + 1) (d + k),
      ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => (sqfullPartK (c' * M.1 + w')).natDegree = h)).card := by
    have hmap : ∀ M ∈ S, (sqfullPartK (c' * M.1 + w')).natDegree ∈ Finset.Icc (hstar + 1) (d + k) := fun M hM => by
      have hgt := (Finset.mem_filter.mp hM).2
      have hFm := hFM_props M
      have hle := Polynomial.natDegree_le_of_dvd
        ⟨sqfreePartK (c' * M.1 + w'), by rw [mul_comm (sqfullPartK _), ← monic_eq_sqfreePartK_mul_sqfullPartK hFm.1]⟩ hFm.1.ne_zero
      rw [hFm.2] at hle; exact Finset.mem_Icc.mpr ⟨hgt, by omega⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl (fun h hh => ?_)
    congr 1; ext M; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hh1 := (Finset.mem_Icc.mp hh).1; exact ⟨fun ⟨_, heq⟩ => heq, fun heq => ⟨by omega, heq⟩⟩
  have hsplit_sum : (S.card : ℝ) ≤
      (∑ h ∈ Finset.Icc (hstar + 1) d, C * (qK K : ℝ) ^ d * r ^ h) +
      (∑ h ∈ Finset.Icc (d + 1) (d + k), C * (qK K : ℝ) ^ ((h : ℝ) / 2)) := by
    have hsub : Finset.Icc (hstar + 1) (d + k) ⊆ Finset.Icc (hstar + 1) d ∪ Finset.Icc (d + 1) (d + k) := fun h hh => by
      have hm := Finset.mem_Icc.mp hh
      by_cases hhd : h ≤ d
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hm.1, hhd⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hm.2⟩)
    rw [hS_part, Nat.cast_sum]
    calc _ ≤ ∑ h ∈ Finset.Icc (hstar + 1) d ∪ Finset.Icc (d + 1) (d + k),
              (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => (sqfullPartK (c' * M.1 + w')).natDegree = h)).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ (∑ h ∈ Finset.Icc (hstar + 1) d,
              (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => (sqfullPartK (c' * M.1 + w')).natDegree = h)).card : ℝ)) +
          (∑ h ∈ Finset.Icc (d + 1) (d + k),
              (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => (sqfullPartK (c' * M.1 + w')).natDegree = h)).card : ℝ)) := by
          rw [Finset.sum_union]; rw [Finset.disjoint_left]; intro h h1 h2
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
      _ ≤ _ := add_le_add
          (Finset.sum_le_sum (fun h hh => by have h1 := hslice_h h; rw [ite_eq_left (Finset.mem_Icc.mp hh).2] at h1; exact h1))
          (Finset.sum_le_sum (fun h hh => by have h1 := hslice_h h; rw [ite_eq_right (by have := (Finset.mem_Icc.mp hh).1; omega)] at h1; exact h1))
  have hpart1 : (∑ h ∈ Finset.Icc (hstar + 1) d, C * (qK K : ℝ) ^ d * r ^ h) ≤
      Csqf * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) * (qK K : ℝ) ^ d := by
    rw [← Finset.mul_sum]
    have hgeom : (∑ h ∈ Finset.Icc (hstar + 1) d, r ^ h) ≤ C * r ^ hstar := by
      by_cases hle : hstar + 1 ≤ d
      · have hshift : (∑ h ∈ Finset.Icc (hstar + 1) d, r ^ h) = r ^ (hstar + 1) * ∑ j ∈ Finset.range (d - hstar), r ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun h _ => h - (hstar + 1))
            (fun h hh => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hh; omega))
            (fun h₁ h1 h₂ h2 heq => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
            (fun j hj => ⟨j + (hstar + 1), Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
            (fun h hh => by rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hh).1])
        rw [hshift, geom_sum_eq hrlt1.ne]
        have hsub1 : (r ^ (d - hstar) - 1) / (r - 1) ≤ C := by
          rw [show (r ^ (d - hstar) - 1) / (r - 1) = (1 - r ^ (d - hstar)) / (1 - r) by rw [← neg_div_neg_eq, neg_sub, neg_sub],
            show C = 1 / (1 - r) from (one_div _).symm]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hrpos.le (d - hstar)]) (by linarith)
        calc r ^ (hstar + 1) * ((r ^ (d - hstar) - 1) / (r - 1)) ≤ r ^ (hstar + 1) * C := mul_le_mul_of_nonneg_left hsub1 (by positivity)
          _ ≤ r ^ hstar * C := mul_le_mul_of_nonneg_right (by rw [pow_succ]; nlinarith [pow_nonneg hrpos.le hstar]) (by linarith)
          _ = C * r ^ hstar := mul_comm _ _
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    have hrh : r ^ hstar = (qK K : ℝ) ^ (-(hstar : ℝ) / 2) := by
      dsimp only [r]; rw [← Real.rpow_natCast ((qK K : ℝ) ^ _) hstar, ← Real.rpow_mul hqpos.le]; congr 1; ring
    calc C * (qK K : ℝ) ^ d * ∑ h ∈ Finset.Icc (hstar + 1) d, r ^ h
        ≤ C * (qK K : ℝ) ^ d * (C * r ^ hstar) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = Csqf * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) * (qK K : ℝ) ^ d := by rw [hCsq, hrh]; ring
  have hpart2 : (∑ h ∈ Finset.Icc (d + 1) (d + k), C * (qK K : ℝ) ^ ((h : ℝ) / 2)) ≤
      Csqf * (k : ℝ) * (qK K : ℝ) ^ (-((d - k : ℕ) : ℝ) / 2) * (qK K : ℝ) ^ d := by
    calc _ ≤ ∑ _h ∈ Finset.Icc (d + 1) (d + k), C * (qK K : ℝ) ^ (((d + k : ℕ) : ℝ) / 2) :=
          Finset.sum_le_sum (fun h hh => mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hqgt1.le (div_le_div_of_nonneg_right (by exact_mod_cast (Finset.mem_Icc.mp hh).2) (by norm_num)))
            (by linarith))
      _ = (k : ℝ) * (C * (qK K : ℝ) ^ (((d + k : ℕ) : ℝ) / 2)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 1; exact_mod_cast (by omega : d + k + 1 - (d + 1) = k)
      _ ≤ (k : ℝ) * (Csqf * (qK K : ℝ) ^ (((d + k : ℕ) : ℝ) / 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (Nat.cast_nonneg _)
          rw [hCsq]; nlinarith
      _ = Csqf * (k : ℝ) * (qK K : ℝ) ^ (-((d - k : ℕ) : ℝ) / 2) * (qK K : ℝ) ^ d := by
          rw [mul_assoc (Csqf * (k : ℝ)), ← Real.rpow_natCast (qK K : ℝ) d, ← Real.rpow_add hqpos]
          have hexp : -((d - k : ℕ) : ℝ) / 2 + (d : ℝ) = ((d + k : ℕ) : ℝ) / 2 := by
            rw [Nat.cast_sub hkd, Nat.cast_add]; ring
          rw [hexp]; ring
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ d)]; linarith

omit [Fintype K] [CharP K 2] in
private theorem exists_subset_deg_in_window {S : Finset K[X]} {j₀ D₀ : ℕ}
    (hcap : ∀ P ∈ S, P.natDegree ≤ j₀) (hgt : D₀ < ∑ P ∈ S, P.natDegree) :
    ∃ T ⊆ S, D₀ < (∑ P ∈ T, P.natDegree) ∧ (∑ P ∈ T, P.natDegree) ≤ D₀ + j₀ := by
  have hstrong : ∀ n : ℕ, ∀ S : Finset K[X], S.card = n →
      (∀ P ∈ S, P.natDegree ≤ j₀) → D₀ < (∑ P ∈ S, P.natDegree) →
      ∃ T ⊆ S, D₀ < (∑ P ∈ T, P.natDegree) ∧ (∑ P ∈ T, P.natDegree) ≤ D₀ + j₀ := by
    intro n; induction n with
    | zero => intro S hcard _ hgt'; rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty] at hgt'; omega
    | succ n ih =>
      intro S hcard hcap' hgt'
      by_cases hle : (∑ P ∈ S, P.natDegree) ≤ D₀ + j₀
      · exact ⟨S, Subset.rfl, hgt', hle⟩
      · obtain ⟨P, hPS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hPdeg := hcap' P hPS
        have hsum_er : (∑ Q ∈ S.erase P, Q.natDegree) + P.natDegree = ∑ Q ∈ S, Q.natDegree :=
          Finset.sum_erase_add S Polynomial.natDegree hPS
        obtain ⟨T, hTsub, hTgt, hTle⟩ := ih (S.erase P) (by rw [Finset.card_erase_of_mem hPS, hcard]; omega)
          (fun Q hQ => hcap' Q (Finset.mem_of_mem_erase hQ)) (by omega)
        exact ⟨T, hTsub.trans (Finset.erase_subset P S), hTgt, hTle⟩
  exact hstrong S.card S rfl hcap hgt

/-- **Zero-`q^δ`-Loss Dilated AP Rankin `j₀`-Smooth Tail** over `MonicDegK K d`. -/
theorem card_monicDegK_ap_rankin_tail_le {d j₀ D₀ : ℕ} {c' w' : K[X]}
    (hc'm : c'.Monic) (hcop : IsCoprime c' w') (hw' : w'.natDegree < c'.natDegree + d)
    (hD0j0 : D₀ + j₀ ≤ d) {α : ℝ} (hα0 : 0 < α) :
    (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => D₀ < (j0SmoothSqfK j₀ (c' * M.1 + w')).natDegree)).card : ℝ) / (qK K : ℝ) ^ d ≤
      (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K))
  set U := (smoothPrimesK K j₀).filter (fun P => ¬ (P ∣ c'))
  have hUpr : ∀ P ∈ U, Prime P := fun _ hP =>
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (mem_smoothPrimesK.mp (Finset.mem_filter.mp hP).1).2.2.2
  have hUmon : ∀ P ∈ U, P.Monic := fun _ hP => (mem_smoothPrimesK.mp (Finset.mem_filter.mp hP).1).1
  set BadM := (Finset.univ : Finset (MonicDegK K d)).filter (fun M => D₀ < (j0SmoothSqfK j₀ (c' * M.1 + w')).natDegree)
  set GoodS := U.powerset.filter (fun S => D₀ < (∑ P ∈ S, P.natDegree) ∧ (∑ P ∈ S, P.natDegree) ≤ d)
  have hcover : BadM ⊆ GoodS.biUnion (fun S => (Finset.univ : Finset (MonicDegK K d)).filter (fun M => (∏ P ∈ S, P) ∣ c' * M.1 + w')) := by
    intro M hM; have hgt := (Finset.mem_filter.mp hM).2
    have hFM_m : (c' * M.1 + w').Monic := by
      have hcm := hc'm.mul M.2.1
      have hcd : (c' * M.1).natDegree = c'.natDegree + d := by rw [Polynomial.natDegree_mul hc'm.ne_zero M.2.1.ne_zero, M.2.2]
      exact hcm.add_of_left (by rw [Polynomial.degree_eq_natDegree hcm.ne_zero, hcd]; exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hw'))
    set S₀ := (irredSuppK (sqfreePartK (c' * M.1 + w'))).filter (fun P => P.natDegree ≤ j₀)
    have hS0U : S₀ ⊆ U := fun P hP => by
      have hm := Finset.mem_filter.mp hP
      have hPm := monic_of_mem_irredSuppK hm.1; have hIrr := irreducible_of_mem_irredSuppK hm.1
      have hPd : P ∣ c' * M.1 + w' := ((mem_irredSuppK_iff hFM_m.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp hm.1).1).2.2
      refine Finset.mem_filter.mpr ⟨mem_smoothPrimesK.mpr ⟨hPm, Irreducible.natDegree_pos hIrr, hm.2, hIrr⟩, fun hPc => ?_⟩
      have hPw : P ∣ w' := by
        rw [show w' = (c' * M.1 + w') - c' * M.1 by ring]; exact dvd_sub hPd (dvd_mul_of_dvd_left hPc M.1)
      exact hIrr.not_isUnit (hcop.isUnit_of_dvd' hPc hPw)
    have hS0deg : (j0SmoothSqfK j₀ (c' * M.1 + w')).natDegree = ∑ P ∈ S₀, P.natDegree :=
      Polynomial.natDegree_prod_of_monic S₀ _ (fun P hP => hUmon P (hS0U hP))
    obtain ⟨S, hSS0, hSgt, hSle⟩ := exists_subset_deg_in_window (fun P hP => (Finset.mem_filter.mp hP).2) (hS0deg ▸ hgt)
    have hSU : S ⊆ U := hSS0.trans hS0U
    have hdvd : (∏ P ∈ S, P) ∣ c' * M.1 + w' := by
      rw [prod_monic_primes_dvd_iff_K (fun P hP => hUmon P (hSU hP)) (fun P hP => hUpr P (hSU hP))]
      intro P hP
      exact ((mem_irredSuppK_iff hFM_m.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp (hSS0 hP)).1).1).2.2
    exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSU, hSgt, hSle.trans hD0j0⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ M, hdvd⟩⟩
  have hcard_le : (BadM.card : ℝ) / (qK K : ℝ) ^ d ≤ ∑ S ∈ GoodS, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ)) := by
    have h1R : (BadM.card : ℝ) ≤ ∑ S ∈ GoodS,
        (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => (∏ P ∈ S, P) ∣ c' * M.1 + w')).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ d)]
    refine h1R.trans ?_; rw [Finset.sum_mul]; refine Finset.sum_le_sum (fun S hS => ?_)
    have hSU := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hle_d := (Finset.mem_filter.mp hS).2.2
    have hDmon : (∏ P ∈ S, P).Monic := Polynomial.monic_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))
    have hDcop : IsCoprime (∏ P ∈ S, P) c' := IsCoprime.prod_left (fun P hP =>
      (hUpr P (hSU hP)).irreducible.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp (hSU hP)).2)
    have hDdeg : (∏ P ∈ S, P).natDegree = ∑ P ∈ S, P.natDegree :=
      Polynomial.natDegree_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))
    rw [card_monicDegK_ap_dvd_eq hDmon hDcop (by omega), hDdeg]; push_cast
    rw [← Real.rpow_natCast (qK K : ℝ) d, ← Real.rpow_add hqpos, ← Real.rpow_natCast (qK K : ℝ)]
    refine le_of_eq (congrArg _ ?_); rw [Nat.cast_sub hle_d, Nat.cast_sum]; ring
  have hrankin : (∑ S ∈ GoodS, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ))) ≤
      (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * ∑ S ∈ U.powerset, ∏ P ∈ S, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ S ∈ GoodS, (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * ∏ P ∈ S, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)) :=
          Finset.sum_le_sum (fun S hS => by
            have hgt := (Finset.mem_filter.mp hS).2.1
            have hprod : (∏ P ∈ S, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) =
                (qK K : ℝ) ^ ((α - 1) * ((∑ P ∈ S, P.natDegree : ℕ) : ℝ)) := by
              rw [Nat.cast_sum, Finset.mul_sum]; simp_rw [Real.rpow_def_of_pos hqpos]; rw [← Real.exp_sum, ← Finset.mul_sum]
            rw [hprod, ← Real.rpow_add hqpos]
            refine Real.rpow_le_rpow_of_exponent_le hqge1 ?_
            have hgtR : (D₀ : ℝ) ≤ ((∑ P ∈ S, P.natDegree : ℕ) : ℝ) := by exact_mod_cast le_of_lt hgt
            nlinarith)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  have heuler : (∑ S ∈ U.powerset, ∏ P ∈ S, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) ≤
      Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) := by
    rw [← Finset.prod_one_add U]
    calc ∏ P ∈ U, (1 + (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)))
        ≤ ∏ P ∈ U, Real.exp ((qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P _ => by linarith [Real.add_one_le_exp ((qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)))])
      _ = Real.exp (∑ P ∈ U, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑ P ∈ smoothPrimesK K j₀, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) :=
          Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
      _ ≤ Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_
          have hpart : smoothPrimesK K j₀ = (Finset.Icc 1 j₀).biUnion (fun r => monicIrredFinsetK K r) := by
            ext P; simp only [mem_smoothPrimesK, Finset.mem_biUnion, Finset.mem_Icc, mem_monicIrredFinsetK]
            exact ⟨fun ⟨hm, h1, hle, hIrr⟩ => ⟨P.natDegree, ⟨h1, hle⟩, hm, rfl, hIrr⟩,
              fun ⟨r, ⟨hr1, hrj⟩, hm, hdeg, hIrr⟩ => ⟨hm, hdeg ▸ hr1, hdeg ▸ hrj, hIrr⟩⟩
          rw [hpart, Finset.sum_biUnion]
          · calc ∑ r ∈ Finset.Icc 1 j₀, ∑ P ∈ monicIrredFinsetK K r, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))
                ≤ ∑ _r ∈ Finset.Icc 1 j₀, (qK K : ℝ) ^ (α * (j₀ : ℝ)) := Finset.sum_le_sum (fun r hr => by
                  have hr1 := (Finset.mem_Icc.mp hr).1; have hrj := (Finset.mem_Icc.mp hr).2
                  have hcongr : (∑ P ∈ monicIrredFinsetK K r, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) =
                      (Iq K r : ℝ) * (qK K : ℝ) ^ ((α - 1) * (r : ℝ)) := by
                    rw [Finset.sum_congr rfl (fun P hP => by rw [(mem_monicIrredFinsetK.mp hP).2.1]),
                      Finset.sum_const, nsmul_eq_mul]; rfl
                  rw [hcongr]
                  have hIq : (Iq K r : ℝ) ≤ (qK K : ℝ) ^ (r : ℝ) := by
                    have hup : (r : ℝ) * (Iq K r : ℝ) ≤ (qK K : ℝ) ^ r := by exact_mod_cast Iq_upper_bound (K := K) hr1
                    rw [Real.rpow_natCast]; have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
                    nlinarith [show (0 : ℝ) ≤ (Iq K r : ℝ) by positivity]
                  calc (Iq K r : ℝ) * (qK K : ℝ) ^ ((α - 1) * (r : ℝ))
                      ≤ (qK K : ℝ) ^ (r : ℝ) * (qK K : ℝ) ^ ((α - 1) * (r : ℝ)) := mul_le_mul_of_nonneg_right hIq (by positivity)
                    _ = (qK K : ℝ) ^ (α * (r : ℝ)) := by rw [← Real.rpow_add hqpos]; congr 1; ring
                    _ ≤ (qK K : ℝ) ^ (α * (j₀ : ℝ)) := Real.rpow_le_rpow_of_exponent_le hqge1
                        (mul_le_mul_of_nonneg_left (by exact_mod_cast hrj) hα0.le))
              _ = (j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ)) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
          · intro _ _ _ _ hij; rw [Function.onFun, Finset.disjoint_left]; intro P hi hj
            exact hij ((mem_monicIrredFinsetK.mp hi).2.1.symm.trans (mem_monicIrredFinsetK.mp hj).2.1)
  exact hcard_le.trans (hrankin.trans (mul_le_mul_of_nonneg_left heuler (by positivity)))

private theorem Csqf_le_twelve :
    (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 ≤ (12 : ℝ) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hq2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hinv_le : (qK K : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (71 / 100 : ℝ) := by
    rw [Real.rpow_neg hqpos.le]
    have hsqrt : (100 / 71 : ℝ) ≤ (qK K : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by nlinarith)
    calc ((qK K : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ (100 / 71 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsqrt
      _ = 71 / 100 := by norm_num
  have hinv2 : (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ (100 / 29 : ℝ) := by
    calc _ ≤ (29 / 100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 100 / 29 := by norm_num
  have hinv_nn : (0 : ℝ) ≤ (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := inv_nonneg.mpr (by linarith)
  calc (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 ≤ (100 / 29 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hinv_nn hinv2 2
    _ ≤ 12 := by norm_num

omit [Fintype K] [CharP K 2] in
private theorem exists_gcd_coprime_factor {c b : K[X]} (hcm : c.Monic) :
    ∃ g c' b' : K[X], g.Monic ∧ c'.Monic ∧ c = g * c' ∧ b = g * b' ∧ IsCoprime c' b' := by
  set g0 := EuclideanDomain.gcd c b
  have hg0_ne : g0 ≠ 0 := fun h0 => hcm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  set g := monicizeNonzeroK g0
  have hgm : g.Monic := monicizeNonzeroK_monic g0
  have hg_assoc : Associated g g0 := by
    dsimp only [g]; unfold monicizeNonzeroK; rw [ite_eq_right hg0_ne]
    obtain ⟨u, hu⟩ := Polynomial.isUnit_C.mpr
      (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hg0_ne))
    exact ⟨u, by
      rw [hu]; change Polynomial.C g0.leadingCoeff⁻¹ * g0 * Polynomial.C g0.leadingCoeff = g0
      rw [mul_comm _ g0, mul_assoc, ← map_mul,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0_ne), map_one, mul_one]⟩
  have hgc : g ∣ c := dvd_trans hg_assoc.dvd (EuclideanDomain.gcd_dvd_left c b)
  have hgb : g ∣ b := dvd_trans hg_assoc.dvd (EuclideanDomain.gcd_dvd_right c b)
  set c' := c /ₘ g
  set b' := b /ₘ g
  have hc_eq : g * c' = c := by
    have h1 := Polynomial.modByMonic_add_div c g
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hgm).mpr hgc, zero_add] at h1
  have hb_eq : g * b' = b := by
    have h1 := Polynomial.modByMonic_add_div b g
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hgm).mpr hgb, zero_add] at h1
  have hc'm : c'.Monic := by
    have hl := congrArg Polynomial.leadingCoeff hc_eq
    rw [Polynomial.leadingCoeff_mul, hgm.leadingCoeff, one_mul, hcm.leadingCoeff] at hl; exact hl
  have hcop : IsCoprime c' b' := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab c b
    obtain ⟨u, hu⟩ := hg_assoc
    set uinv : K[X] := ((u⁻¹ : K[X]ˣ) : K[X])
    have hu_inv : (u : K[X]) * uinv = 1 := by
      change ((u * u⁻¹ : K[X]ˣ) : K[X]) = 1; simp
    have hmul : g * (c' * EuclideanDomain.gcdA c b * uinv + b' * EuclideanDomain.gcdB c b * uinv) = g := by
      calc g * (c' * EuclideanDomain.gcdA c b * uinv + b' * EuclideanDomain.gcdB c b * uinv)
          = (g * c' * EuclideanDomain.gcdA c b + g * b' * EuclideanDomain.gcdB c b) * uinv := by ring
        _ = (c * EuclideanDomain.gcdA c b + b * EuclideanDomain.gcdB c b) * uinv := by rw [hc_eq, hb_eq]
        _ = g0 * uinv := by rw [← hbez]
        _ = g * ((u : K[X]) * uinv) := by rw [← hu]; ring
        _ = g := by rw [hu_inv, mul_one]
    refine ⟨EuclideanDomain.gcdA c b * uinv, EuclideanDomain.gcdB c b * uinv, ?_⟩
    apply mul_left_cancel₀ hgm.ne_zero
    rw [mul_one]; linear_combination hmul
  exact ⟨g, c', b', hgm, hc'm, hc_eq.symm, hb_eq.symm, hcop⟩

/-- The sqfull AP tail, prior to pulling it back along a Frobenius axis. -/
theorem monicAP_sqfull_tail {dD δ hstar : ℕ} {c v : K[X]}
    (hcm : c.Monic) (hcδ : c.natDegree ≤ δ) (hδdD : δ ≤ dD)
    (hdpos : 0 < dD) (hv : v.natDegree < c.natDegree + dD) :
    probMonicDegK K dD (fun U => hstar + 2*δ < (sqfullPartK (c*U+v)).natDegree) ≤
      12*(qK K : ℝ)^(-(hstar : ℝ)/2) +
      12*(δ : ℝ)*(qK K : ℝ)^(-((dD-δ : ℕ) : ℝ)/2) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  obtain ⟨g, c', b', hgm, hc'm, hc_eq, hb_eq, hcop⟩ := exists_gcd_coprime_factor (b := v) hcm
  have hg_le : g.natDegree ≤ δ := by
    have hd := congrArg Polynomial.natDegree hc_eq
    rw [Polynomial.natDegree_mul hgm.ne_zero hc'm.ne_zero] at hd; omega
  have hc'_le : c'.natDegree ≤ δ := by
    have hd := congrArg Polynomial.natDegree hc_eq
    rw [Polynomial.natDegree_mul hgm.ne_zero hc'm.ne_zero] at hd; omega
  have hcd := congrArg Polynomial.natDegree hc_eq
  rw [Polynomial.natDegree_mul hgm.ne_zero hc'm.ne_zero] at hcd
  have hb'_lt : b'.natDegree < c'.natDegree + dD := by
    by_cases hb0 : b' = 0
    · rw [hb0, Polynomial.natDegree_zero]; omega
    · have hd := congrArg Polynomial.natDegree hb_eq
      rw [Polynomial.natDegree_mul hgm.ne_zero hb0] at hd; omega
  have h3 : probMonicDegK K dD (fun U => hstar + 2 * δ < (sqfullPartK (c * U + v)).natDegree) ≤
      probMonicDegK K dD (fun U => hstar < (sqfullPartK (c' * U + b')).natDegree) := by
    rw [probMonicDegK_eq_div, probMonicDegK_eq_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine Nat.cast_le.mpr (Finset.card_le_card (fun U hU => ?_))
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ U, ?_⟩
    have hgt := (Finset.mem_filter.mp hU).2
    have hfac : c * U.1 + v = g * (c' * U.1 + b') := by rw [hc_eq, hb_eq]; ring
    have hne : c' * U.1 + b' ≠ 0 := by
      have hcm' := hc'm.mul U.2.1
      have hcd' : (c' * U.1).natDegree = c'.natDegree + dD := by
        rw [Polynomial.natDegree_mul hc'm.ne_zero U.2.1.ne_zero, U.2.2]
      exact (hcm'.add_of_left (by
        rw [Polynomial.degree_eq_natDegree hcm'.ne_zero, hcd']
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hb'_lt))).ne_zero
    rw [hfac] at hgt
    have habs := sqfullPartK_natDegree_mul_le hgm.ne_zero hne
    omega
  have h4 : probMonicDegK K dD (fun U => hstar < (sqfullPartK (c' * U + b')).natDegree) ≤
      (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
      (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (δ : ℝ) * (qK K : ℝ) ^ (-((dD - δ : ℕ) : ℝ) / 2) := by
    rw [probMonicDegK_eq_div]
    exact card_monicDegK_ap_sqfull_tail_le (K := K) (d := dD) (k := δ) (hstar := hstar)
      hc'm hc'_le hcop hb'_lt hδdD
  have hC12 : (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 ≤ 12 := Csqf_le_twelve (K := K)
  refine (h3.trans h4).trans ?_
  refine add_le_add
    (mul_le_mul_of_nonneg_right hC12 (Real.rpow_nonneg hqpos.le _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC12 (Nat.cast_nonneg δ))
      (Real.rpow_nonneg hqpos.le _))

/-- **Zero-`q^δ`-Loss Dilated Axis Squarefull Tail** (combining `prob_axisD_le`, Lemma 1.3(1),
and `card_monicDegK_ap_sqfull_tail_le`). -/
theorem prob_axisD_dil_sqfull_tail {n' r₀ dD mW δ hstar : ℕ} {π c a : K[X]}
    (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree = r₀)
    (hodd : n' + r₀ = 2 * dD + 1) (hmW : dD + mW = n') (hn'pos : 0 < n')
    (hcm : c.Monic) (hcδ : c.natDegree ≤ δ) (hδdD : δ ≤ dD)
    (ha_deg : (axisD π a).natDegree < dD) :
    probMonicDegK K n' (fun G => hstar + 2 * δ < (sqfullPartK (axisD π (c ^ 2 * G + a))).natDegree) ≤
      12 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) + 12 * (δ : ℝ) * (qK K : ℝ) ^ (-((dD - δ : ℕ) : ℝ) / 2) := by
  have h1 : probMonicDegK K n' (fun G => hstar + 2 * δ < (sqfullPartK (axisD π (c ^ 2 * G + a))).natDegree) =
      probMonicDegK K n' (fun G => hstar + 2 * δ < (sqfullPartK (c * axisD π (G + 0) + axisD π a)).natDegree) := by
    unfold probMonicDegK; congr 3; ext G
    simp only [add_zero, axisD_dil]
  rw [h1]
  have h2 := prob_axisD_le (h_s := 0) hπm hπi hπd hodd hmW (by simp [hn'pos])
    (fun U => hstar + 2 * δ < (sqfullPartK (c * U + axisD π a)).natDegree)
  exact h2.trans (monicAP_sqfull_tail hcm hcδ hδdD (by omega) (by omega))

/-- The smooth AP tail, prior to pulling it back along a Frobenius axis. -/
theorem monicAP_smooth_tail {dD δ j₀ D₀ : ℕ} {c v : K[X]} (hj0 : 1 ≤ j₀)
    (hcm : c.Monic) (hcδ : c.natDegree ≤ δ) (hD0j0 : D₀+j₀ ≤ dD) (hv : v.natDegree < c.natDegree+dD) :
    probMonicDegK K dD (fun U => D₀+δ < (j0SmoothSqfK j₀ (c*U+v)).natDegree) ≤
      (qK K : ℝ)^(-(D₀ : ℝ)/(j₀ : ℝ))*Real.exp ((j₀ : ℝ)*(qK K : ℝ)) := by
  have hj0pos : (0 : ℝ) < (j₀ : ℝ) := by exact_mod_cast (by omega : 0 < j₀)
  obtain ⟨g, c', b', hgm, hc'm, hc_eq, hb_eq, hcop⟩ := exists_gcd_coprime_factor (b := v) hcm
  have hg_le : g.natDegree ≤ δ := by
    have hd := congrArg Polynomial.natDegree hc_eq
    rw [Polynomial.natDegree_mul hgm.ne_zero hc'm.ne_zero] at hd; omega
  have hcd := congrArg Polynomial.natDegree hc_eq
  rw [Polynomial.natDegree_mul hgm.ne_zero hc'm.ne_zero] at hcd
  have hb'_lt : b'.natDegree < c'.natDegree + dD := by
    by_cases hb0 : b' = 0
    · rw [hb0, Polynomial.natDegree_zero]; omega
    · have hd := congrArg Polynomial.natDegree hb_eq
      rw [Polynomial.natDegree_mul hgm.ne_zero hb0] at hd; omega
  have h3 : probMonicDegK K dD (fun U => D₀ + δ < (j0SmoothSqfK j₀ (c * U + v)).natDegree) ≤
      probMonicDegK K dD (fun U => D₀ < (j0SmoothSqfK j₀ (c' * U + b')).natDegree) := by
    rw [probMonicDegK_eq_div, probMonicDegK_eq_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine Nat.cast_le.mpr (Finset.card_le_card (fun U hU => ?_))
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ U, ?_⟩
    have hgt := (Finset.mem_filter.mp hU).2
    have hfac : c * U.1 + v = g * (c' * U.1 + b') := by rw [hc_eq, hb_eq]; ring
    have hne : c' * U.1 + b' ≠ 0 := by
      have hcm' := hc'm.mul U.2.1
      have hcd' : (c' * U.1).natDegree = c'.natDegree + dD := by
        rw [Polynomial.natDegree_mul hc'm.ne_zero U.2.1.ne_zero, U.2.2]
      exact (hcm'.add_of_left (by
        rw [Polynomial.degree_eq_natDegree hcm'.ne_zero, hcd']
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hb'_lt))).ne_zero
    rw [hfac] at hgt
    have habs := j0SmoothSqfK_natDegree_mul_le (j₀ := j₀) hgm.ne_zero hne
    omega
  have h4 : probMonicDegK K dD (fun U => D₀ < (j0SmoothSqfK j₀ (c' * U + b')).natDegree) ≤
      (qK K : ℝ) ^ (-(1 / (j₀ : ℝ)) * (D₀ : ℝ)) *
        Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ ((1 / (j₀ : ℝ)) * (j₀ : ℝ))) := by
    rw [probMonicDegK_eq_div]
    exact card_monicDegK_ap_rankin_tail_le (K := K) (d := dD) (j₀ := j₀) (D₀ := D₀)
      hc'm hcop hb'_lt hD0j0 (α := 1 / (j₀ : ℝ)) (by positivity)
  refine (h3.trans h4).trans_eq ?_
  have hmul1 : -(1 / (j₀ : ℝ)) * (D₀ : ℝ) = -(D₀ : ℝ) / (j₀ : ℝ) := by ring
  have hmul2 : 1 / (j₀ : ℝ) * (j₀ : ℝ) = 1 := one_div_mul_cancel hj0pos.ne'
  rw [hmul1, hmul2, Real.rpow_one]

/-- **Zero-`q^δ`-Loss Dilated Axis Rankin `j₀`-Smooth Tail** (combining `prob_axisD_le`, Lemma 1.3(2),
and `card_monicDegK_ap_rankin_tail_le`). -/
theorem prob_axisD_dil_smooth_tail {n' r₀ dD mW δ j₀ D₀ : ℕ} {π c a : K[X]}
    (hj0 : 1 ≤ j₀) (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree = r₀)
    (hodd : n' + r₀ = 2 * dD + 1) (hmW : dD + mW = n') (hn'pos : 0 < n')
    (hcm : c.Monic) (hcδ : c.natDegree ≤ δ) (hD0j0 : D₀ + j₀ ≤ dD)
    (ha_deg : (axisD π a).natDegree < dD) :
    probMonicDegK K n' (fun G => D₀ + δ < (j0SmoothSqfK j₀ (axisD π (c ^ 2 * G + a))).natDegree) ≤
      (qK K : ℝ) ^ (-(D₀ : ℝ) / (j₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ)) := by
  have h1 : probMonicDegK K n' (fun G => D₀ + δ < (j0SmoothSqfK j₀ (axisD π (c ^ 2 * G + a))).natDegree) =
      probMonicDegK K n' (fun G => D₀ + δ < (j0SmoothSqfK j₀ (c * axisD π (G + 0) + axisD π a)).natDegree) := by
    unfold probMonicDegK; congr 3; ext G; simp only [add_zero, axisD_dil]
  rw [h1]
  have h2 := prob_axisD_le (h_s := 0) hπm hπi hπd hodd hmW (by simp [hn'pos])
    (fun U => D₀ + δ < (j0SmoothSqfK j₀ (c * U + axisD π a)).natDegree)
  exact h2.trans (monicAP_smooth_tail hj0 hcm hcδ hD0j0 (by omega))

omit [CharP K 2] in
/-- Subadditivity of `detMertensSum` on polynomial products. -/
theorem detMertensSum_mul_le {d jMin : ℕ} {A B : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) :
    detMertensSum K d jMin (A * B) ≤ detMertensSum K d jMin A + detMertensSum K d jMin B := by
  unfold detMertensSum
  have hsub : (irredSuppK (A * B)).filter (fun P => jMin ≤ P.natDegree) ⊆
      (irredSuppK A).filter (fun P => jMin ≤ P.natDegree) ∪
      (irredSuppK B).filter (fun P => jMin ≤ P.natDegree) := fun P hP => by
    have hm := Finset.mem_filter.mp hP
    obtain ⟨hPm, hPi, hPd⟩ := (mem_irredSuppK_iff (mul_ne_zero hA hB)).mp hm.1
    have hPr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi
    rcases hPr.dvd_or_dvd hPd with hPA | hPB
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(mem_irredSuppK_iff hA).mpr ⟨hPm, hPi, hPA⟩, hm.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(mem_irredSuppK_iff hB).mpr ⟨hPm, hPi, hPB⟩, hm.2⟩)
  calc _ ≤ ∑ P ∈ (irredSuppK A).filter (fun P => jMin ≤ P.natDegree) ∪
              (irredSuppK B).filter (fun P => jMin ≤ P.natDegree), (d : ℝ) / (qK K : ℝ) ^ P.natDegree :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := sum_union_le_of_nonneg (fun _ _ => by positivity)

/-- **Exponential bound for the Mertens sum**: `exp(detMertensSum K d jMin D) ≤ (exp 2 * (δ + 1))^d`
valid for ALL `δ ≥ 0` (handling `δ = 0` directly via `D = 1`) and any `jMin ≥ 1`. -/
theorem exp_detMertensSum_monic_le {d jMin δ : ℕ} (hjMin : 1 ≤ jMin)
    {D : K[X]} (hDm : D.Monic) (hDdeg : D.natDegree = δ) :
    Real.exp (detMertensSum K d jMin D) ≤ (Real.exp 2 * ((δ + 1 : ℕ) : ℝ)) ^ d := by
  by_cases hδ0 : δ = 0
  · subst hδ0
    have hD1 : D = 1 := Polynomial.eq_one_of_monic_natDegree_zero hDm hDdeg
    have hemp : irredSuppK (1 : K[X]) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro P hP
      exact (irreducible_of_mem_irredSuppK hP).not_isUnit
        (isUnit_of_dvd_one ((mem_irredSuppK_iff one_ne_zero).mp hP).2.2)
    have h0 : detMertensSum K d jMin D = 0 := by unfold detMertensSum; rw [hD1, hemp]; simp
    rw [h0, Real.exp_zero]
    have hge1 : (1 : ℝ) ≤ Real.exp 2 * ((0 + 1 : ℕ) : ℝ) := by
      simp only [zero_add, Nat.cast_one, mul_one]
      exact Real.one_le_exp (by norm_num)
    exact one_le_pow₀ hge1
  · have hδ1 : 1 ≤ δ := by omega
    have hmert := detMertensSum_le (K := K) (d := d) (jMin := jMin) (B := δ) hjMin hδ1 hDm.ne_zero (le_of_eq hDdeg)
    set T := max jMin (Nat.log 2 (δ + 1) + 1)
    have hjMin_pos : (0 : ℝ) < (jMin : ℝ) := by exact_mod_cast (by omega : 0 < jMin)
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < jMin) (le_max_left _ _)
    have hT_div : (T : ℝ) / (jMin : ℝ) ≤ ((δ + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hjMin_pos]
      have hj1 : (1 : ℝ) ≤ (jMin : ℝ) := by exact_mod_cast hjMin
      have hlog_le : Nat.log 2 (δ + 1) + 1 ≤ δ + 1 := by
        have := Nat.log_lt_self 2 (by omega : δ + 1 ≠ 0)
        omega
      dsimp only [T]; push_cast
      refine max_le ?_ ?_
      · have : (1 : ℝ) ≤ (δ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) δ]
        nlinarith only [hjMin_pos, this]
      · have h1 : ((Nat.log 2 (δ + 1) + 1 : ℕ) : ℝ) ≤ ((δ + 1 : ℕ) : ℝ) := by exact_mod_cast hlog_le
        push_cast at h1; nlinarith only [h1, hj1]
    calc Real.exp (detMertensSum K d jMin D)
        ≤ Real.exp ((d : ℝ) * (Real.log ((T : ℝ) / (jMin : ℝ)) + 2)) := Real.exp_le_exp.mpr hmert
      _ = (Real.exp (Real.log ((T : ℝ) / (jMin : ℝ)) + 2)) ^ d := by rw [← Real.exp_nat_mul]
      _ = (Real.exp 2 * ((T : ℝ) / (jMin : ℝ))) ^ d := by
          rw [Real.exp_add, Real.exp_log (div_pos hT_pos hjMin_pos), mul_comm]
      _ ≤ (Real.exp 2 * ((δ + 1 : ℕ) : ℝ)) ^ d :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hT_div (by positivity)) d

end SuperPolyChar2.Part34
