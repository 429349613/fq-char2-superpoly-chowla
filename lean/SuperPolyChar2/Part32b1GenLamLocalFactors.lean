import SuperPolyChar2.Part32aAxisFrobeniusAndXC
import Char2Chowla.Part29aTDualLocalAndVdCFq
import Char2Chowla.Part29c1GoodSetsAndPackingFq

/-!
# Frontier 4A — Part 32b: General-Λ Axis VdC (Patched Lemma 2.3 B1+B2), Lemma 2.1, Lemma 2.2 & Multi-Axis Master Inequality

This module builds the core analytic and combinatorial engine of Frontier 4A over any
characteristic-2 finite field `K`:

1. **General-Λ Linear-Form Pullback** (`genLamLinearK`, `genLamAffineK`, `chiMultiPK_genLam`,
   `chiProdK_genLam`): for ANY polynomial `Λ : K[X]` coprime to `P`, proves
   `frobNormMapK (genLamLinearK Λ δ) = Λ * frobNormMapK δ`, exact 3-step cubic annihilation,
   and exact local Walsh transform pullback — subsuming both `Λ = 1` (Case 2) and `Λ = π` (Case 1).
2. **Patched Lemma 2.3 (Bugs B1 + B2)**:
   - `GenLamFibreSplitDataK` + `prop_multifibre_vdc_genLam_Fq` + `subBoxSumK_genLam_avg_le`.
   - **Bug B1 Exact Patch (`subBoxSumK_genLam_extraBin_avg_le`)**: kills `1[π ∤ ...]` via 1 CS
     step along `subgroupRK α β π` and absorbs any non-periodic bad modulus `R_extra`
     (`deg R_extra + j₀ ≤ mBox`) as **1 extra bin** in `subgroupFNK` (3 differencing steps,
     ZERO false `R`-periodicity assumption!).
   - **Bug B2 Exact Patch (`genLam_vdc_avg_le_of_params_pow` & `bugB2_walsh_condition_of_linear_gap`)**:
     clean single-axis good-fibre power-saving bound `O(m^{-A})` under the explicit linear
     threshold `16 * (3 * t_max + 2 + L_eff) ≤ j₀` (e.g. `L ≥ 100 K_eff`), preventing Case 3
     `walshTerm` blowup.
3. **Lemma 2.1 ($d$-Step CS Direction Elimination)**, **Lemma 2.2 ($I_{\mathrm{Mid}}$-Free
   $B^{\mathrm{Rough}}$ 3-Case Selector with $+4$ slack fix)**, and the **$d$-Fold Multi-Axis
   Telescoping Master Inequality** (`multi_axis_poly_decay_master`).
-/

namespace SuperPolyChar2.Part32b

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part29a
open Char2Chowla.Part29c1
open SuperPolyChar2.Part32a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## Section 1: General-Λ Frobenius Pullback, 3-Step Annihilation & Walsh Transform -/

/-- General-Λ Frobenius-norm multiplier map on `K[X] × K[X]`:
`genLamLinearK Λ (δ₀, δ₁) = (Λ₀ δ₀ + X Λ₁ δ₁, Λ₀ δ₁ + Λ₁ δ₀)`, satisfying
`frobNormMapK (genLamLinearK Λ δ) = Λ * frobNormMapK δ` and `M_Λ² = Λ · I₂`. -/
noncomputable def genLamLinearK (Λ : K[X]) (δ : K[X] × K[X]) : K[X] × K[X] :=
  (split0K Λ * δ.1 + X * split1K Λ * δ.2, split0K Λ * δ.2 + split1K Λ * δ.1)

noncomputable def genLamAffineK (Λ : K[X]) (c_aff x : K[X] × K[X]) : K[X] × K[X] :=
  genLamLinearK Λ x + c_aff

theorem genLamLinearK_zero (Λ : K[X]) : genLamLinearK Λ 0 = 0 := by
  apply Prod.ext <;> simp [genLamLinearK]

theorem genLamLinearK_add (Λ : K[X]) (δ₁ δ₂ : K[X] × K[X]) :
    genLamLinearK Λ (δ₁ + δ₂) = genLamLinearK Λ δ₁ + genLamLinearK Λ δ₂ := by
  apply Prod.ext <;> simp only [genLamLinearK, Prod.fst_add, Prod.snd_add] <;> ring

theorem genLamLinearK_smul (Λ R : K[X]) (δ : K[X] × K[X]) :
    genLamLinearK Λ (R * δ.1, R * δ.2) =
      (R * (genLamLinearK Λ δ).1, R * (genLamLinearK Λ δ).2) := by
  apply Prod.ext <;> simp only [genLamLinearK] <;> ring

theorem genLamAffineK_add (Λ : K[X]) (c_aff x δ : K[X] × K[X]) :
    genLamAffineK Λ c_aff (x + δ) = genLamAffineK Λ c_aff x + genLamLinearK Λ δ := by
  unfold genLamAffineK; rw [genLamLinearK_add]
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

theorem genLamLinearK_one (δ : K[X] × K[X]) : genLamLinearK (1 : K[X]) δ = δ := by
  have h0 : split0K (1 : K[X]) = 1 := by
    have h := split0K_frob (K := K) 1 0; simpa using h
  have h1 : split1K (1 : K[X]) = 0 := by
    have h := split1K_frob (K := K) 1 0; simpa using h
  apply Prod.ext <;> simp [genLamLinearK, h0, h1]

theorem frobNormMapK_genLamLinearK (Λ : K[X]) (δ : K[X] × K[X]) :
    frobNormMapK (genLamLinearK Λ δ) = Λ * frobNormMapK δ := by
  unfold frobNormMapK genLamLinearK
  rw [CharTwo.add_sq, CharTwo.add_sq]
  conv_rhs => rw [frobenius_split_exists_K Λ]
  ring

theorem frobNormMapK_genLamAffineK (Λ : K[X]) (c_aff x : K[X] × K[X]) :
    frobNormMapK (genLamAffineK Λ c_aff x) = Λ * frobNormMapK x + frobNormMapK c_aff := by
  unfold genLamAffineK; rw [frobNormMapK_add, frobNormMapK_genLamLinearK]

theorem genLamLinearK_sq (Λ : K[X]) (δ : K[X] × K[X]) :
    genLamLinearK Λ (genLamLinearK Λ δ) = (Λ * δ.1, Λ * δ.2) := by
  have htwo : (2 : K[X]) = 0 := two_eq_zero_polyK
  have hsp := frobenius_split_exists_K Λ
  apply Prod.ext <;> dsimp only [genLamLinearK]
  · calc split0K Λ * (split0K Λ * δ.1 + X * split1K Λ * δ.2) +
            X * split1K Λ * (split0K Λ * δ.2 + split1K Λ * δ.1)
        = (split0K Λ ^ 2 + X * split1K Λ ^ 2) * δ.1 +
            (2 : K[X]) * (X * split0K Λ * split1K Λ * δ.2) := by ring
      _ = Λ * δ.1 := by rw [← hsp, htwo, zero_mul, add_zero]
  · calc split0K Λ * (split0K Λ * δ.2 + split1K Λ * δ.1) +
            split1K Λ * (split0K Λ * δ.1 + X * split1K Λ * δ.2)
        = (split0K Λ ^ 2 + X * split1K Λ ^ 2) * δ.2 +
            (2 : K[X]) * (split0K Λ * split1K Λ * δ.1) := by ring
      _ = Λ * δ.2 := by rw [← hsp, htwo, zero_mul, add_zero]

/-- Connection to `Part32a` Case 1 (`Λ = π`) and Case 2 (`Λ = 1`). -/
theorem axis_case1_frobNorm_eq (π F : K[X]) (x : K[X] × K[X]) :
    axisE π F + π * frobNormMapK x =
      frobNormMapK (genLamAffineK π (splitPairK (axisE π F)) x) := by
  rw [frobNormMapK_genLamAffineK, frobNormMapK_splitPairK, add_comm]

theorem axis_case2_frobNorm_eq (π F : K[X]) (x : K[X] × K[X]) :
    axisE π F /ₘ π + frobNormMapK x =
      frobNormMapK (genLamAffineK 1 (splitPairK (axisE π F /ₘ π)) x) := by
  rw [frobNormMapK_genLamAffineK, frobNormMapK_splitPairK, one_mul, add_comm]

theorem dvd_frobNormMapK_genLamLinearK_iff {P Λ : K[X]} (hIrr : Irreducible P)
    (hnd : ¬ (P ∣ Λ)) (δ : K[X] × K[X]) :
    P ∣ frobNormMapK (genLamLinearK Λ δ) ↔ P ∣ frobNormMapK δ := by
  have hPr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
  rw [frobNormMapK_genLamLinearK]
  exact ⟨fun h => (hPr.dvd_or_dvd h).resolve_left hnd, fun h => dvd_mul_of_dvd_right h Λ⟩

theorem dvd_snd_genLamLinearK_iff {P Λ : K[X]} (hIrr : Irreducible P)
    (hnd : ¬ (P ∣ Λ)) {δ : K[X] × K[X]} (hku : P ∣ frobNormMapK δ) :
    P ∣ (genLamLinearK Λ δ).2 ↔ P ∣ δ.2 := by
  have hPr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
  constructor
  · intro hy2
    set y := genLamLinearK Λ δ
    have hfy : P ∣ frobNormMapK y := (dvd_frobNormMapK_genLamLinearK_iff hIrr hnd δ).mpr hku
    have hy1sq : P ∣ y.1 ^ 2 := by
      have heq : y.1 ^ 2 = frobNormMapK y - X * y.2 ^ 2 := by unfold frobNormMapK; ring
      rw [heq]; exact dvd_sub hfy (dvd_mul_of_dvd_right (dvd_trans hy2 ⟨y.2, sq _⟩) _)
    have hy1 : P ∣ y.1 := hPr.dvd_of_dvd_pow hy1sq
    have hsq : P ∣ (genLamLinearK Λ y).2 := by
      dsimp only [genLamLinearK]
      exact dvd_add (dvd_mul_of_dvd_right hy2 _) (dvd_mul_of_dvd_right hy1 _)
    have heq2 : (genLamLinearK Λ y).2 = Λ * δ.2 := congrArg Prod.snd (genLamLinearK_sq Λ δ)
    rw [heq2] at hsq
    exact (hPr.dvd_or_dvd hsq).resolve_left hnd
  · intro hd2
    have hd1sq : P ∣ δ.1 ^ 2 := by
      have heq : δ.1 ^ 2 = frobNormMapK δ - X * δ.2 ^ 2 := by unfold frobNormMapK; ring
      rw [heq]; exact dvd_sub hku (dvd_mul_of_dvd_right (dvd_trans hd2 ⟨δ.2, sq _⟩) _)
    have hd1 : P ∣ δ.1 := hPr.dvd_of_dvd_pow hd1sq
    dsimp only [genLamLinearK]
    exact dvd_add (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_right hd1 _)

theorem deltaList_comp_genLamAffineK (Λ : K[X]) (c_aff : K[X] × K[X])
    (ds : List (K[X] × K[X])) (f : (K[X] × K[X]) → ℤ) (x : K[X] × K[X]) :
    deltaList ds (fun y => f (genLamAffineK Λ c_aff y)) x =
      deltaList (ds.map (genLamLinearK Λ)) f (genLamAffineK Λ c_aff x) := by
  induction ds generalizing f x with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, deltaList_cons]
    have hstep : deltaOne d (fun y => f (genLamAffineK Λ c_aff y)) =
        fun y => deltaOne (genLamLinearK Λ d) f (genLamAffineK Λ c_aff y) := by
      ext y; unfold deltaOne; dsimp only; rw [genLamAffineK_add]
    rw [hstep, ih]

noncomputable def chiMultiPK_genLam (Λ : K[X]) (c_aff : K[X] × K[X])
    (M : K[X]) (U : Finset K[X]) (P : K[X]) (x : K[X] × K[X]) : ℤ :=
  chiMultiPK M U P (genLamAffineK Λ c_aff x)

noncomputable def chiProdK_genLam (compLam : K[X] → K[X]) (compCaff : K[X] → K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X]) (B : K[X]) (x : K[X] × K[X]) : ℤ :=
  ∏ P ∈ irredSuppK B, chiMultiPK_genLam (compLam P) (compCaff P) (compM P) (compU P) P x

theorem abs_chiMultiPK_genLam_le_one (Λ : K[X]) (c_aff : K[X] × K[X])
    (M : K[X]) (U : Finset K[X]) (P : K[X]) (x : K[X] × K[X]) :
    |chiMultiPK_genLam Λ c_aff M U P x| ≤ 1 :=
  abs_chiMultiPK_le_one M U P _

theorem abs_chiProdK_genLam_le_one (compLam : K[X] → K[X]) (compCaff : K[X] → K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X]) (B : K[X]) (x : K[X] × K[X]) :
    |chiProdK_genLam compLam compCaff compM compU B x| ≤ 1 := by
  unfold chiProdK_genLam; rw [Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun P _ => abs_chiMultiPK_genLam_le_one _ _ _ _ _ _)).trans_eq Finset.prod_const_one

theorem genLamAffineK_modByMonic {P : K[X]} (hPm : P.Monic) (Λ : K[X])
    (c_aff x : K[X] × K[X]) :
    ((genLamAffineK Λ c_aff (x.1 %ₘ P, x.2 %ₘ P)).1 %ₘ P,
     (genLamAffineK Λ c_aff (x.1 %ₘ P, x.2 %ₘ P)).2 %ₘ P) =
      ((genLamAffineK Λ c_aff x).1 %ₘ P, (genLamAffineK Λ c_aff x).2 %ₘ P) := by
  have hd1 : P ∣ x.1 %ₘ P - x.1 := by simpa [neg_sub] using dvd_neg.mpr (dvd_sub_modByMonic_K x.1 P)
  have hd2 : P ∣ x.2 %ₘ P - x.2 := by simpa [neg_sub] using dvd_neg.mpr (dvd_sub_modByMonic_K x.2 P)
  apply Prod.ext <;> apply modByMonic_eq_of_dvd_sub_K hPm
  · have heq : (genLamAffineK Λ c_aff (x.1 %ₘ P, x.2 %ₘ P)).1 - (genLamAffineK Λ c_aff x).1 =
        split0K Λ * (x.1 %ₘ P - x.1) + X * split1K Λ * (x.2 %ₘ P - x.2) := by
      simp only [genLamAffineK, genLamLinearK, Prod.fst_add]; ring
    rw [heq]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
  · have heq : (genLamAffineK Λ c_aff (x.1 %ₘ P, x.2 %ₘ P)).2 - (genLamAffineK Λ c_aff x).2 =
        split0K Λ * (x.2 %ₘ P - x.2) + split1K Λ * (x.1 %ₘ P - x.1) := by
      simp only [genLamAffineK, genLamLinearK, Prod.snd_add]; ring
    rw [heq]; exact dvd_add (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_right hd1 _)

theorem chiMultiPK_genLam_modByMonic (Λ : K[X]) (c_aff : K[X] × K[X])
    (M : K[X]) (U : Finset K[X]) {P : K[X]} (hPm : P.Monic) (x : K[X] × K[X]) :
    chiMultiPK_genLam Λ c_aff M U P x =
      chiMultiPK_genLam Λ c_aff M U P (x.1 %ₘ P, x.2 %ₘ P) := by
  unfold chiMultiPK_genLam
  rw [chiMultiPK_modByMonic M U hPm (genLamAffineK Λ c_aff x),
    chiMultiPK_modByMonic M U hPm (genLamAffineK Λ c_aff (x.1 %ₘ P, x.2 %ₘ P)),
    genLamAffineK_modByMonic hPm Λ c_aff x]

theorem lem_3step_cubic_annihilation_genLam_local_Fq {P M Λ : K[X]} {U : Finset K[X]}
    (_hPm : P.Monic) (hIrr : Irreducible P) (hnd : ¬ (P ∣ Λ)) (c_aff : K[X] × K[X])
    {δ₁ δ₂ δ₃ : K[X] × K[X]}
    (h1 : P ∣ frobNormMapK δ₁) (h2 : P ∣ frobNormMapK δ₂) (h3 : P ∣ frobNormMapK δ₃)
    (x : K[X] × K[X]) :
    deltaList [δ₁, δ₂, δ₃] (chiMultiPK_genLam Λ c_aff M U P) x =
      if ∀ u ∈ U, ¬ (P ∣ frobNormMapK (genLamAffineK Λ c_aff x) + u) then 1 else 0 := by
  unfold chiMultiPK_genLam
  rw [deltaList_comp_genLamAffineK]
  simp only [List.map_cons, List.map_nil]
  exact lem_3step_cubic_annihilation_local_plain_Fq hIrr
    ((dvd_frobNormMapK_genLamLinearK_iff hIrr hnd δ₁).mpr h1)
    ((dvd_frobNormMapK_genLamLinearK_iff hIrr hnd δ₂).mpr h2)
    ((dvd_frobNormMapK_genLamLinearK_iff hIrr hnd δ₃).mpr h3)
    (genLamAffineK Λ c_aff x)

theorem card_subBoxK_filter_genLam_dvd {α β : ℕ} (hbal : α = β ∨ α = β + 1)
    (x₀ : K[X] × K[X]) {P Λ : K[X]} (hPm : P.Monic) (hIrr : Irreducible P) (hnd : ¬ (P ∣ Λ))
    (hPd : P.natDegree ≤ α + β) (c_aff : K[X] × K[X]) (r : K[X]) :
    ((subBoxK α β x₀).filter
        (fun x => P ∣ frobNormMapK (genLamAffineK Λ c_aff x) + r)).card =
      qK K ^ (α + β - P.natDegree) := by
  have hcop : IsCoprime Λ P := (hIrr.coprime_iff_not_dvd.mpr hnd).symm
  obtain ⟨s_inv, v, hbez⟩ := hcop
  have hSinv : P ∣ Λ * s_inv - 1 := ⟨-v, by linear_combination hbez⟩
  have hiff : ∀ x : K[X] × K[X],
      (P ∣ frobNormMapK (genLamAffineK Λ c_aff x) + r) ↔
        (P ∣ frobNormMapK x + s_inv * (frobNormMapK c_aff + r)) := by
    intro x; rw [frobNormMapK_genLamAffineK, add_assoc]
    set w := frobNormMapK c_aff + r
    constructor
    · intro hd
      rw [show frobNormMapK x + s_inv * w = s_inv * (Λ * frobNormMapK x + w) - (Λ * s_inv - 1) * frobNormMapK x by ring]
      exact dvd_sub (dvd_mul_of_dvd_right hd s_inv) (dvd_mul_of_dvd_left hSinv _)
    · intro hd
      rw [show Λ * frobNormMapK x + w = Λ * (frobNormMapK x + s_inv * w) - (Λ * s_inv - 1) * w by ring]
      exact dvd_sub (dvd_mul_of_dvd_right hd Λ) (dvd_mul_of_dvd_left hSinv _)
  simp_rw [hiff]
  exact card_subBoxK_filter_dvd hbal x₀ hPm hPd (s_inv * (frobNormMapK c_aff + r))

private theorem lem_3step_pointwise_bound_genLam_Fq
    (compLam : K[X] → K[X]) (compCaff : K[X] → K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    {B : K[X]} (hBm : B.Monic) (hB_lam : ∀ P ∈ irredSuppK B, ¬ (P ∣ compLam P))
    (ds_other : List (K[X] × K[X])) {δ₁ δ₂ δ₃ : K[X] × K[X]}
    (hd1 : B ∣ frobNormMapK δ₁) (hd2 : B ∣ frobNormMapK δ₂) (hd3 : B ∣ frobNormMapK δ₃)
    (x : K[X] × K[X]) :
    |(1 : ℝ) - (deltaList (ds_other ++ [δ₁, δ₂, δ₃])
        (chiProdK_genLam compLam compCaff compM compU B) x : ℝ)| ≤
      ∑ P ∈ irredSuppK B, ∑ ε : Fin ds_other.length → Bool, ∑ u ∈ compU P,
        if P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
            (x + bitShiftSum ds_other ε)) + u then (1 : ℝ) else 0 := by
  have hcomm_list : ∀ f : (K[X] × K[X]) → ℤ,
      deltaList (ds_other ++ [δ₁, δ₂, δ₃]) f = deltaList ds_other (deltaList [δ₁, δ₂, δ₃] f) := by
    intro f; rw [deltaList_append]
    have hstep : ∀ (δ : K[X] × K[X]) (g : _ → ℤ),
        deltaOne δ (deltaList ds_other g) = deltaList ds_other (deltaOne δ g) := fun δ g => by
      have h1' := deltaList_comm_head δ ds_other g
      rw [deltaList_append, deltaList_cons] at h1'; simpa [deltaList] using h1'
    simp only [deltaList_cons, deltaList_nil]; rw [hstep δ₁, hstep δ₂, hstep δ₃]
  have hP_ind : ∀ P ∈ irredSuppK B, ∀ y,
      deltaList (ds_other ++ [δ₁, δ₂, δ₃])
          (chiMultiPK_genLam (compLam P) (compCaff P) (compM P) (compU P) P) y =
        if ∀ ε : Fin ds_other.length → Bool, ∀ u ∈ compU P,
            ¬ (P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
              (y + bitShiftSum ds_other ε)) + u) then 1 else 0 := by
    intro P hP y
    have hIrr := irreducible_of_mem_irredSuppK hP
    have hPm := monic_of_mem_irredSuppK hP
    have hPr := prime_of_mem_irredSuppK hP
    have hPB : P ∣ B := (dvd_iff_multK_pos hPm hPr hBm.ne_zero).mpr (multK_pos_of_mem_irredSuppK hP)
    rw [hcomm_list, deltaList_eq_prod_bits]
    have h3s : ∀ z, deltaList [δ₁, δ₂, δ₃]
        (chiMultiPK_genLam (compLam P) (compCaff P) (compM P) (compU P) P) z =
        if ∀ u ∈ compU P, ¬ (P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P) z) + u)
        then 1 else 0 := fun z =>
      lem_3step_cubic_annihilation_genLam_local_Fq hPm hIrr (hB_lam P hP) (compCaff P)
        (dvd_trans hPB hd1) (dvd_trans hPB hd2) (dvd_trans hPB hd3) z
    simp_rw [h3s]
    by_cases hall : ∀ ε : Fin ds_other.length → Bool, ∀ u ∈ compU P,
        ¬ (P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
          (y + bitShiftSum ds_other ε)) + u)
    · rw [ite_eq_left hall]; exact Finset.prod_eq_one (fun ε _ => ite_eq_left (hall ε))
    · rw [ite_eq_right hall]; push Not at hall; obtain ⟨ε, u, hu, hd⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ ε) ?_
      rw [ite_eq_right]; push Not; exact ⟨u, hu, hd⟩
  unfold chiProdK_genLam; rw [deltaList_finset_prod]
  have hprod_eq : (∏ P ∈ irredSuppK B,
      deltaList (ds_other ++ [δ₁, δ₂, δ₃])
        (chiMultiPK_genLam (compLam P) (compCaff P) (compM P) (compU P) P) x) =
      if ∀ P ∈ irredSuppK B, ∀ ε : Fin ds_other.length → Bool, ∀ u ∈ compU P,
          ¬ (P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
            (x + bitShiftSum ds_other ε)) + u) then 1 else 0 := by
    by_cases hall : ∀ P ∈ irredSuppK B, ∀ ε : Fin ds_other.length → Bool,
        ∀ u ∈ compU P, ¬ (P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
          (x + bitShiftSum ds_other ε)) + u)
    · rw [ite_eq_left hall]
      exact Finset.prod_eq_one (fun P hP => by rw [hP_ind P hP x, ite_eq_left (hall P hP)])
    · rw [ite_eq_right hall]; push Not at hall; obtain ⟨P, hP, ε, u, hu, hd⟩ := hall
      refine Finset.prod_eq_zero hP ?_
      rw [hP_ind P hP x, ite_eq_right]; push Not; exact ⟨ε, u, hu, hd⟩
  rw [hprod_eq]
  by_cases hall : ∀ P ∈ irredSuppK B, ∀ ε : Fin ds_other.length → Bool,
      ∀ u ∈ compU P, ¬ (P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
        (x + bitShiftSum ds_other ε)) + u)
  · rw [ite_eq_left hall, Int.cast_one, sub_self, abs_zero]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
  · rw [ite_eq_right hall, Int.cast_zero, sub_zero, abs_one]
    push Not at hall; obtain ⟨P, hP, ε, u, hu, hd⟩ := hall
    have h1 : (1 : ℝ) ≤ ∑ u' ∈ compU P,
        if P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
          (x + bitShiftSum ds_other ε)) + u' then (1 : ℝ) else 0 := by
      simpa [hd] using Finset.single_le_sum (f := fun u' =>
        if P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
          (x + bitShiftSum ds_other ε)) + u' then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hu
    have h2 : (1 : ℝ) ≤ ∑ ε' : Fin ds_other.length → Bool, ∑ u' ∈ compU P,
        if P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
          (x + bitShiftSum ds_other ε')) + u' then (1 : ℝ) else 0 :=
      h1.trans (Finset.single_le_sum (f := fun ε' => ∑ u' ∈ compU P,
          if P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
            (x + bitShiftSum ds_other ε')) + u' then (1 : ℝ) else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
        (Finset.mem_univ ε))
    exact h2.trans (Finset.single_le_sum (f := fun Q => ∑ ε' : Fin ds_other.length → Bool, ∑ u' ∈ compU Q,
        if Q ∣ frobNormMapK (genLamAffineK (compLam Q) (compCaff Q)
          (x + bitShiftSum ds_other ε')) + u' then (1 : ℝ) else 0)
      (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))) hP)

theorem lem_3step_cubic_annihilation_genLam_l1_Fq {α β L : ℕ} (hbal : α = β ∨ α = β + 1)
    (x₀ : K[X] × K[X])
    (compLam : K[X] → K[X]) (compCaff : K[X] → K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    {B : K[X]} (hBm : B.Monic) (hBdeg : B.natDegree ≤ α + β)
    (hB_lam : ∀ P ∈ irredSuppK B, ¬ (P ∣ compLam P))
    (hUL : ∀ P ∈ irredSuppK B, (compU P).card ≤ L)
    (ds : List (K[X] × K[X])) {ds_other : List (K[X] × K[X])} {δ₁ δ₂ δ₃ : K[X] × K[X]}
    (hperm : ds.Perm (ds_other ++ [δ₁, δ₂, δ₃]))
    (hd1 : δ₁ ∈ frobNormSubspaceK α β B) (hd2 : δ₂ ∈ frobNormSubspaceK α β B)
    (hd3 : δ₃ ∈ frobNormSubspaceK α β B) :
    (1 / (qK K : ℝ) ^ (α + β)) *
      ∑ x ∈ subBoxK α β x₀,
        |(1 : ℝ) - (deltaList ds (chiProdK_genLam compLam compCaff compM compU B) x : ℝ)| ≤
      (2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
        ∑ P ∈ irredSuppK B, (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have h1 : B ∣ frobNormMapK δ₁ := ((mem_frobNormSubspaceK_iff hbal hBm hBdeg δ₁).mp hd1).2
  have h2 : B ∣ frobNormMapK δ₂ := ((mem_frobNormSubspaceK_iff hbal hBm hBdeg δ₂).mp hd2).2
  have h3 : B ∣ frobNormMapK δ₃ := ((mem_frobNormSubspaceK_iff hbal hBm hBdeg δ₃).mp hd3).2
  have hlen : ds_other.length = ds.length - 3 := by
    have := hperm.length_eq; simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
  have hpt : ∀ x ∈ subBoxK α β x₀,
      |(1 : ℝ) - (deltaList ds (chiProdK_genLam compLam compCaff compM compU B) x : ℝ)| ≤
      ∑ P ∈ irredSuppK B, ∑ ε : Fin ds_other.length → Bool, ∑ u ∈ compU P,
        if P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
            (x + bitShiftSum ds_other ε)) + u then (1 : ℝ) else 0 := fun x _ => by
    rw [deltaList_perm hperm]
    exact lem_3step_pointwise_bound_genLam_Fq compLam compCaff compM compU hBm hB_lam ds_other h1 h2 h3 x
  have hsum_x : (∑ x ∈ subBoxK α β x₀,
      |(1 : ℝ) - (deltaList ds (chiProdK_genLam compLam compCaff compM compU B) x : ℝ)|) ≤
      ∑ P ∈ irredSuppK B, ∑ ε : Fin ds_other.length → Bool, ∑ u ∈ compU P,
        (((subBoxK α β x₀).filter (fun x => P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
            (x + bitShiftSum ds_other ε)) + u)).card : ℝ) := by
    calc _ ≤ ∑ x ∈ subBoxK α β x₀, ∑ P ∈ irredSuppK B, ∑ ε : Fin ds_other.length → Bool,
            ∑ u ∈ compU P, if P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
              (x + bitShiftSum ds_other ε)) + u then (1 : ℝ) else 0 := Finset.sum_le_sum hpt
      _ = ∑ P ∈ irredSuppK B, ∑ ε : Fin ds_other.length → Bool, ∑ u ∈ compU P,
            ∑ x ∈ subBoxK α β x₀, if P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
              (x + bitShiftSum ds_other ε)) + u then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun _ _ => ?_)
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
          Finset.sum_congr rfl (fun _ _ => by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one])))
  have hcard : ∀ P ∈ irredSuppK B, ∀ ε : Fin ds_other.length → Bool, ∀ u ∈ compU P,
      (((subBoxK α β x₀).filter (fun x => P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
          (x + bitShiftSum ds_other ε)) + u)).card : ℝ) =
        (qK K : ℝ) ^ (α + β - P.natDegree) := fun P hP ε u _ => by
    have hPm := monic_of_mem_irredSuppK hP
    have hIrr := irreducible_of_mem_irredSuppK hP
    have hPB : P ∣ B := (dvd_iff_multK_pos hPm (prime_of_mem_irredSuppK hP) hBm.ne_zero).mpr
      (multK_pos_of_mem_irredSuppK hP)
    have hPd : P.natDegree ≤ α + β := le_trans (Polynomial.natDegree_le_of_dvd hPB hBm.ne_zero) hBdeg
    have hshift : ∀ x, frobNormMapK (genLamAffineK (compLam P) (compCaff P) (x + bitShiftSum ds_other ε)) + u =
        frobNormMapK (genLamAffineK (compLam P) (compCaff P) x) +
          (frobNormMapK (genLamLinearK (compLam P) (bitShiftSum ds_other ε)) + u) := fun x => by
      rw [genLamAffineK_add, frobNormMapK_add]; ring
    simp_rw [hshift]
    exact_mod_cast card_subBoxK_filter_genLam_dvd hbal x₀ hPm hIrr (hB_lam P hP) hPd (compCaff P) _
  have hinner : (∑ P ∈ irredSuppK B, ∑ ε : Fin ds_other.length → Bool, ∑ u ∈ compU P,
      (((subBoxK α β x₀).filter (fun x => P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
          (x + bitShiftSum ds_other ε)) + u)).card : ℝ)) ≤
      (2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
        ∑ P ∈ irredSuppK B, (qK K : ℝ) ^ (α + β - P.natDegree) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun P hP => ?_)
    have h1' : (∑ ε : Fin ds_other.length → Bool, ∑ u ∈ compU P,
        (((subBoxK α β x₀).filter (fun x => P ∣ frobNormMapK (genLamAffineK (compLam P) (compCaff P)
            (x + bitShiftSum ds_other ε)) + u)).card : ℝ)) =
        (2 : ℝ) ^ (ds.length - 3) * ((compU P).card : ℝ) * (qK K : ℝ) ^ (α + β - P.natDegree) := by
      rw [Finset.sum_congr rfl (fun ε _ => Finset.sum_congr rfl (fun u hu => hcard P hP ε u hu))]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        hlen, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [h1']
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hUL P hP) (by positivity)) (by positivity)
  calc (1 / (qK K : ℝ) ^ (α + β)) * _
      ≤ (1 / (qK K : ℝ) ^ (α + β)) * ((2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
          ∑ P ∈ irredSuppK B, (qK K : ℝ) ^ (α + β - P.natDegree)) :=
        mul_le_mul_of_nonneg_left (hsum_x.trans hinner) (by positivity)
    _ = (2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
          ∑ P ∈ irredSuppK B, (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
        rw [← mul_assoc, mul_comm (1 / (qK K : ℝ) ^ (α + β)), mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl (fun P hP => ?_)
        have hPm := monic_of_mem_irredSuppK hP
        have hPB : P ∣ B := (dvd_iff_multK_pos hPm (prime_of_mem_irredSuppK hP) hBm.ne_zero).mpr
          (multK_pos_of_mem_irredSuppK hP)
        have hPd : P.natDegree ≤ α + β := le_trans (Polynomial.natDegree_le_of_dvd hPB hBm.ne_zero) hBdeg
        rw [zpow_neg, zpow_natCast, one_div, mul_comm]
        have hpow : (qK K : ℝ) ^ (α + β) = (qK K : ℝ) ^ (α + β - P.natDegree) * (qK K : ℝ) ^ P.natDegree := by
          rw [← pow_add, Nat.sub_add_cancel hPd]
        rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hqpos.ne'), one_mul]

theorem lem_3step_cubic_annihilation_genLam_l1_multi_Fq {α β L t : ℕ} (hbal : α = β ∨ α = β + 1)
    (x₀ : K[X] × K[X])
    (compLam : K[X] → K[X]) (compCaff : K[X] → K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    (B : Fin t → K[X]) (hBm : ∀ r, (B r).Monic) (hBdeg : ∀ r, (B r).natDegree ≤ α + β)
    (hB_lam : ∀ r, ∀ P ∈ irredSuppK (B r), ¬ (P ∣ compLam P))
    (hUL : ∀ r, ∀ P ∈ irredSuppK (B r), (compU P).card ≤ L)
    (ds : List (K[X] × K[X]))
    (h3 : ∀ r : Fin t, ∃ (ds_other : List (K[X] × K[X])) (δ₁ δ₂ δ₃ : K[X] × K[X]),
      ds.Perm (ds_other ++ [δ₁, δ₂, δ₃]) ∧
      δ₁ ∈ frobNormSubspaceK α β (B r) ∧ δ₂ ∈ frobNormSubspaceK α β (B r) ∧
      δ₃ ∈ frobNormSubspaceK α β (B r)) :
    (1 / (qK K : ℝ) ^ (α + β)) *
      ∑ x ∈ subBoxK α β x₀,
        |(1 : ℝ) - ∏ r : Fin t,
          (deltaList ds (chiProdK_genLam compLam compCaff compM compU (B r)) x : ℝ)| ≤
      (2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
        ∑ r : Fin t, ∑ P ∈ irredSuppK (B r), (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
  have hpt : ∀ x ∈ subBoxK α β x₀,
      |(1 : ℝ) - ∏ r : Fin t,
          (deltaList ds (chiProdK_genLam compLam compCaff compM compU (B r)) x : ℝ)| ≤
      ∑ r : Fin t, |(1 : ℝ) - (deltaList ds (chiProdK_genLam compLam compCaff compM compU (B r)) x : ℝ)| :=
    fun x _ => abs_one_sub_finset_prod_le Finset.univ _ (fun r _ => by
      exact_mod_cast deltaList_abs_le_one ds (abs_chiProdK_genLam_le_one compLam compCaff compM compU (B r)) x)
  calc (1 / (qK K : ℝ) ^ (α + β)) * _
      ≤ (1 / (qK K : ℝ) ^ (α + β)) * ∑ x ∈ subBoxK α β x₀,
          ∑ r : Fin t, |(1 : ℝ) - (deltaList ds (chiProdK_genLam compLam compCaff compM compU (B r)) x : ℝ)| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ = ∑ r : Fin t, (1 / (qK K : ℝ) ^ (α + β)) *
          ∑ x ∈ subBoxK α β x₀,
            |(1 : ℝ) - (deltaList ds (chiProdK_genLam compLam compCaff compM compU (B r)) x : ℝ)| := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ r : Fin t, (2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
          ∑ P ∈ irredSuppK (B r), (qK K : ℝ) ^ (-(P.natDegree : ℤ)) :=
        Finset.sum_le_sum (fun r _ => by
          obtain ⟨ds_other, δ₁, δ₂, δ₃, hperm, hd1, hd2, hd3⟩ := h3 r
          exact lem_3step_cubic_annihilation_genLam_l1_Fq hbal x₀ compLam compCaff compM compU
            (hBm r) (hBdeg r) (hB_lam r) (hUL r) ds hperm hd1 hd2 hd3)
    _ = _ := by rw [Finset.mul_sum]

/-! ### Local Walsh Transform Pullback & Pole Coordinate Scaling for General-Λ -/

noncomputable def genLamLinearInvK (Λ Λ_inv : K[X]) (y : K[X] × K[X]) : K[X] × K[X] :=
  (Λ_inv * (genLamLinearK Λ y).1, Λ_inv * (genLamLinearK Λ y).2)

noncomputable def genLamAffineEquivDegreeLTK {P Λ Λ_inv : K[X]} (hPm : P.Monic)
    (c_aff : K[X] × K[X]) (hΛinv : P ∣ Λ * Λ_inv - 1) :
    (degreeLT K P.natDegree × degreeLT K P.natDegree) ≃
      (degreeLT K P.natDegree × degreeLT K P.natDegree) :=
  { toFun := fun p =>
      (⟨(genLamAffineK Λ c_aff (p.1.1, p.2.1)).1 %ₘ P, modByMonic_mem_degreeLTK hPm _⟩,
       ⟨(genLamAffineK Λ c_aff (p.1.1, p.2.1)).2 %ₘ P, modByMonic_mem_degreeLTK hPm _⟩)
    invFun := fun q =>
      (⟨(genLamLinearInvK Λ Λ_inv ((q.1.1, q.2.1) + c_aff)).1 %ₘ P, modByMonic_mem_degreeLTK hPm _⟩,
       ⟨(genLamLinearInvK Λ Λ_inv ((q.1.1, q.2.1) + c_aff)).2 %ₘ P, modByMonic_mem_degreeLTK hPm _⟩)
    left_inv := fun ⟨a, b⟩ => by
      set y := genLamAffineK Λ c_aff (a.1, b.1)
      have hd1 : P ∣ y.1 %ₘ P - y.1 := by simpa [neg_sub] using dvd_neg.mpr (dvd_sub_modByMonic_K y.1 P)
      have hd2 : P ∣ y.2 %ₘ P - y.2 := by simpa [neg_sub] using dvd_neg.mpr (dvd_sub_modByMonic_K y.2 P)
      have hsq := genLamLinearK_sq Λ (a.1, b.1)
      have hcc1 : c_aff.1 + c_aff.1 = 0 := add_self_polyK _
      have hcc2 : c_aff.2 + c_aff.2 = 0 := add_self_polyK _
      have hsub1 : (genLamLinearInvK Λ Λ_inv ((y.1 %ₘ P, y.2 %ₘ P) + c_aff)).1 - a.1 =
          Λ_inv * (split0K Λ * (y.1 %ₘ P - y.1) + X * split1K Λ * (y.2 %ₘ P - y.2)) +
          (Λ * Λ_inv - 1) * a.1 := by
        have h1 := congrArg Prod.fst hsq
        simp only [genLamLinearInvK, genLamLinearK, Prod.fst_add, Prod.snd_add] at h1 ⊢
        dsimp only [y, genLamAffineK, genLamLinearK]; simp only [Prod.fst_add, Prod.snd_add]
        linear_combination Λ_inv * h1 + (Λ_inv * split0K Λ) * hcc1 + (Λ_inv * X * split1K Λ) * hcc2
      have hsub2 : (genLamLinearInvK Λ Λ_inv ((y.1 %ₘ P, y.2 %ₘ P) + c_aff)).2 - b.1 =
          Λ_inv * (split0K Λ * (y.2 %ₘ P - y.2) + split1K Λ * (y.1 %ₘ P - y.1)) +
          (Λ * Λ_inv - 1) * b.1 := by
        have h2 := congrArg Prod.snd hsq
        simp only [genLamLinearInvK, genLamLinearK, Prod.fst_add, Prod.snd_add] at h2 ⊢
        dsimp only [y, genLamAffineK, genLamLinearK]; simp only [Prod.fst_add, Prod.snd_add]
        linear_combination Λ_inv * h2 + (Λ_inv * split0K Λ) * hcc2 + (Λ_inv * split1K Λ) * hcc1
      apply Prod.ext <;> apply Subtype.ext <;> dsimp only
      · conv_rhs => rw [← modByMonic_eq_self_of_mem_degreeLTK hPm a.2]
        apply modByMonic_eq_of_dvd_sub_K hPm; rw [hsub1]
        exact dvd_add (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)) _)
          (dvd_mul_of_dvd_left hΛinv _)
      · conv_rhs => rw [← modByMonic_eq_self_of_mem_degreeLTK hPm b.2]
        apply modByMonic_eq_of_dvd_sub_K hPm; rw [hsub2]
        exact dvd_add (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_right hd1 _)) _)
          (dvd_mul_of_dvd_left hΛinv _)
    right_inv := fun ⟨a, b⟩ => by
      set z := genLamLinearInvK Λ Λ_inv ((a.1, b.1) + c_aff)
      have hd1 : P ∣ z.1 %ₘ P - z.1 := by simpa [neg_sub] using dvd_neg.mpr (dvd_sub_modByMonic_K z.1 P)
      have hd2 : P ∣ z.2 %ₘ P - z.2 := by simpa [neg_sub] using dvd_neg.mpr (dvd_sub_modByMonic_K z.2 P)
      have hsq := genLamLinearK_sq Λ (a.1 + c_aff.1, b.1 + c_aff.2)
      have hcc1 : c_aff.1 + c_aff.1 = 0 := add_self_polyK _
      have hcc2 : c_aff.2 + c_aff.2 = 0 := add_self_polyK _
      have hsub1 : (genLamAffineK Λ c_aff (z.1 %ₘ P, z.2 %ₘ P)).1 - a.1 =
          split0K Λ * (z.1 %ₘ P - z.1) + X * split1K Λ * (z.2 %ₘ P - z.2) +
          (Λ * Λ_inv - 1) * (a.1 + c_aff.1) := by
        have h1 := congrArg Prod.fst hsq
        simp only [genLamAffineK, genLamLinearK, Prod.fst_add] at h1 ⊢
        dsimp only [z, genLamLinearInvK, genLamLinearK]; simp only [Prod.fst_add, Prod.snd_add]
        linear_combination Λ_inv * h1 + hcc1
      have hsub2 : (genLamAffineK Λ c_aff (z.1 %ₘ P, z.2 %ₘ P)).2 - b.1 =
          split0K Λ * (z.2 %ₘ P - z.2) + split1K Λ * (z.1 %ₘ P - z.1) +
          (Λ * Λ_inv - 1) * (b.1 + c_aff.2) := by
        have h2 := congrArg Prod.snd hsq
        simp only [genLamAffineK, genLamLinearK, Prod.snd_add] at h2 ⊢
        dsimp only [z, genLamLinearInvK, genLamLinearK]; simp only [Prod.fst_add, Prod.snd_add]
        linear_combination Λ_inv * h2 + hcc2
      apply Prod.ext <;> apply Subtype.ext <;> dsimp only
      · conv_rhs => rw [← modByMonic_eq_self_of_mem_degreeLTK hPm a.2]
        apply modByMonic_eq_of_dvd_sub_K hPm; rw [hsub1]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _))
          (dvd_mul_of_dvd_left hΛinv _)
      · conv_rhs => rw [← modByMonic_eq_self_of_mem_degreeLTK hPm b.2]
        apply modByMonic_eq_of_dvd_sub_K hPm; rw [hsub2]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_right hd1 _))
          (dvd_mul_of_dvd_left hΛinv _) }

theorem abs_localWalshK_comp_genLamAffineK {P Λ : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hnd : ¬ (P ∣ Λ)) (c_aff : K[X] × K[X])
    (g : (K[X] × K[X]) → ℤ) (hg : ∀ x, g x = g (x.1 %ₘ P, x.2 %ₘ P)) (u v : K[X]) :
    ∃ u' v' : K[X],
      |localWalshK P (fun x => g (genLamAffineK Λ c_aff x)) u v| =
        |localWalshK P g u' v'| := by
  have hcop : IsCoprime Λ P := (hIrr.coprime_iff_not_dvd.mpr hnd).symm
  set Λ_inv := bezoutCofK Λ P
  have hΛinv : P ∣ Λ * Λ_inv - 1 := bezoutCofK_spec hcop
  set u' := Λ_inv * (u * split0K Λ + v * split1K Λ)
  set v' := Λ_inv * (u * X * split1K Λ + v * split0K Λ)
  set c_phase := Λ_inv * (u * (split0K Λ * c_aff.1 + X * split1K Λ * c_aff.2) +
    v * (split0K Λ * c_aff.2 + split1K Λ * c_aff.1))
  let e := genLamAffineEquivDegreeLTK hPm c_aff hΛinv
  have hsp := frobenius_split_exists_K Λ
  have htwo : (2 : K[X]) = 0 := two_eq_zero_polyK
  have heq : localWalshK P (fun x => g (genLamAffineK Λ c_aff x)) u v =
      resCharK P c_phase * localWalshK P g u' v' := by
    unfold localWalshK
    let _ : Fintype (degreeLT K P.natDegree) := fintypeDegreeLTK K P.natDegree
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => e p) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => e.injective h)
      (fun q _ => ⟨e.symm q, Finset.mem_univ _, e.apply_symm_apply q⟩) ?_
    rintro ⟨a, b⟩ _
    change g (genLamAffineK Λ c_aff (a.1, b.1)) * resCharK P (u * a.1 + v * b.1) =
      resCharK P c_phase *
        (g ((genLamAffineK Λ c_aff (a.1, b.1)).1 %ₘ P, (genLamAffineK Λ c_aff (a.1, b.1)).2 %ₘ P) *
          resCharK P (u' * ((genLamAffineK Λ c_aff (a.1, b.1)).1 %ₘ P) +
            v' * ((genLamAffineK Λ c_aff (a.1, b.1)).2 %ₘ P)))
    rw [hg (genLamAffineK Λ c_aff (a.1, b.1))]
    have hchar : resCharK P (u * a.1 + v * b.1) =
        resCharK P c_phase * resCharK P (u' * ((genLamAffineK Λ c_aff (a.1, b.1)).1 %ₘ P) +
          v' * ((genLamAffineK Λ c_aff (a.1, b.1)).2 %ₘ P)) := by
      rw [← resCharK_add]
      apply resCharK_eq_of_dvd_sub
      have hd1 : P ∣ (genLamAffineK Λ c_aff (a.1, b.1)).1 -
          (genLamAffineK Λ c_aff (a.1, b.1)).1 %ₘ P := dvd_sub_modByMonic_K _ P
      have hd2 : P ∣ (genLamAffineK Λ c_aff (a.1, b.1)).2 -
          (genLamAffineK Λ c_aff (a.1, b.1)).2 %ₘ P := dvd_sub_modByMonic_K _ P
      have hmain : P ∣ (u * a.1 + v * b.1) -
          (c_phase + (u' * (genLamAffineK Λ c_aff (a.1, b.1)).1 +
            v' * (genLamAffineK Λ c_aff (a.1, b.1)).2)) := by
        have hcalc : (u * a.1 + v * b.1) -
            (c_phase + (u' * (genLamAffineK Λ c_aff (a.1, b.1)).1 +
              v' * (genLamAffineK Λ c_aff (a.1, b.1)).2)) =
            -(Λ * Λ_inv - 1) * (u * a.1 + v * b.1) -
            (2 : K[X]) * (Λ_inv * (u * X * split0K Λ * split1K Λ * b.1 +
              v * split0K Λ * split1K Λ * a.1 +
              u * (split0K Λ * c_aff.1 + X * split1K Λ * c_aff.2) +
              v * (split0K Λ * c_aff.2 + split1K Λ * c_aff.1))) := by
          dsimp only [u', v', c_phase, genLamAffineK, genLamLinearK, Prod.fst_add, Prod.snd_add]
          linear_combination (Λ_inv * (u * a.1 + v * b.1)) * hsp
        rw [hcalc, htwo, zero_mul, sub_zero]
        exact dvd_mul_of_dvd_left (dvd_neg.mpr hΛinv) _
      have hsplit : (u * a.1 + v * b.1) -
          (c_phase + (u' * ((genLamAffineK Λ c_aff (a.1, b.1)).1 %ₘ P) +
            v' * ((genLamAffineK Λ c_aff (a.1, b.1)).2 %ₘ P))) =
          ((u * a.1 + v * b.1) - (c_phase + (u' * (genLamAffineK Λ c_aff (a.1, b.1)).1 +
            v' * (genLamAffineK Λ c_aff (a.1, b.1)).2))) +
          u' * ((genLamAffineK Λ c_aff (a.1, b.1)).1 - (genLamAffineK Λ c_aff (a.1, b.1)).1 %ₘ P) +
          v' * ((genLamAffineK Λ c_aff (a.1, b.1)).2 - (genLamAffineK Λ c_aff (a.1, b.1)).2 %ₘ P) := by ring
      rw [hsplit]
      exact dvd_add (dvd_add hmain (dvd_mul_of_dvd_right hd1 _)) (dvd_mul_of_dvd_right hd2 _)
    rw [hchar]; ring
  exact ⟨u', v', by rw [heq, abs_mul, abs_resCharK, one_mul]⟩

noncomputable def genLamPoleScaleK (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (Λ : K[X]) : AdjoinRoot P :=
  poleCoordK P (splitPairK Λ)

noncomputable def genLamPoleCoordK (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (Λ : K[X]) (δ : K[X] × K[X]) : AdjoinRoot P :=
  poleCoordK P (genLamLinearK Λ δ)

theorem poleCoordK_genLamLinearK (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (Λ : K[X]) (δ : K[X] × K[X]) :
    poleCoordK P (genLamLinearK Λ δ) = genLamPoleScaleK P Λ * poleCoordK P δ := by
  unfold genLamPoleScaleK splitPairK
  unfold poleCoordK genLamLinearK
  simp only [map_add, map_mul, AdjoinRoot.mk_X, ← sigmaRootK_pow_four P]
  ring

theorem genLamPoleCoordK_eq_mul (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (Λ : K[X]) (δ : K[X] × K[X]) :
    genLamPoleCoordK P Λ δ = genLamPoleScaleK P Λ * poleCoordK P δ :=
  poleCoordK_genLamLinearK P Λ δ

theorem genLamPoleScaleK_ne_zero {P Λ : K[X]} (hnd : ¬ (P ∣ Λ))
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    genLamPoleScaleK P Λ ≠ 0 := by
  unfold genLamPoleScaleK
  intro h0
  have hd := (poleCoordK_eq_zero_iff P (splitPairK Λ)).mp h0
  rw [frobNormMapK_splitPairK] at hd
  exact hnd hd

theorem abs_localWalshK_deltaList_chiMultiPK_genLam_le {P M Λ : K[X]} {U : Finset K[X]}
    (hP : P.Monic) (hIrr : Irreducible P) (hnd : ¬ (P ∣ Λ)) (c_aff : K[X] × K[X])
    (hP1 : P ∣ M) (hP2 : ¬ P ^ 2 ∣ M)
    (hUinj : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂))
    (ds : List (K[X] × K[X])) (δk : K[X] × K[X])
    (hku : P ∣ frobNormMapK δk) (hks : ¬ P ∣ δk.2)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hne : (iterSymmDiff (ds.map (genLamPoleCoordK P Λ)) (poleSetK P U)).Nonempty)
    (u v : K[X]) :
    |localWalshK P (deltaList (ds ++ [δk]) (chiMultiPK_genLam Λ c_aff M U P)) u v| ≤
      2 ^ (ds.length + 1) * (U.card : ℤ) * (qK K : ℤ) ^ P.natDegree := by
  let g : (K[X] × K[X]) → ℤ :=
    deltaList (ds.map (genLamLinearK Λ) ++ [genLamLinearK Λ δk]) (chiMultiPK M U P)
  have hpull : deltaList (ds ++ [δk]) (chiMultiPK_genLam Λ c_aff M U P) =
      fun x => g (genLamAffineK Λ c_aff x) := by
    ext x; unfold chiMultiPK_genLam; rw [deltaList_comp_genLamAffineK]; simp [g]
  have hg_per : ∀ x : K[X] × K[X], g x = g (x.1 %ₘ P, x.2 %ₘ P) := by
    intro x; dsimp only [g]; rw [deltaList_eq_prod_bits, deltaList_eq_prod_bits]
    refine Finset.prod_congr rfl (fun ε _ => ?_)
    rw [chiMultiPK_modByMonic _ _ hP, chiMultiPK_modByMonic _ _ hP ((x.1 %ₘ P, x.2 %ₘ P) + _)]
    congr 1; apply Prod.ext <;> apply modByMonic_eq_of_dvd_sub_K hP
    · exact ⟨x.1 /ₘ P, by
        change (x.1 + (bitShiftSum _ ε).1) - (x.1 %ₘ P + (bitShiftSum _ ε).1) = _
        linear_combination (Polynomial.modByMonic_add_div x.1 P).symm⟩
    · exact ⟨x.2 /ₘ P, by
        change (x.2 + (bitShiftSum _ ε).2) - (x.2 %ₘ P + (bitShiftSum _ ε).2) = _
        linear_combination (Polynomial.modByMonic_add_div x.2 P).symm⟩
  rw [hpull]
  obtain ⟨u', v', hweq⟩ := abs_localWalshK_comp_genLamAffineK hP hIrr hnd c_aff g hg_per u v
  rw [hweq]
  have hku' : P ∣ frobNormMapK (genLamLinearK Λ δk) :=
    (dvd_frobNormMapK_genLamLinearK_iff hIrr hnd δk).mpr hku
  have hks' : ¬ P ∣ (genLamLinearK Λ δk).2 := fun h =>
    hks ((dvd_snd_genLamLinearK_iff hIrr hnd hku).mp h)
  have hne' : (iterSymmDiff ((ds.map (genLamLinearK Λ)).map (poleCoordK P)) (poleSetK P U)).Nonempty := by
    rwa [List.map_map]
  simpa [g] using abs_localWalshK_deltaList_chiMultiPK_le hP hIrr hP1 hP2 hUinj
    (ds.map (genLamLinearK Λ)) (genLamLinearK Λ δk) hku' hks' hne' u' v'

theorem abs_subBoxK_delta_chiProdK_genLam_le {α β L : ℕ} (x₀ : K[X] × K[X])
    (compLam : K[X] → K[X]) (compCaff : K[X] → K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    {Qstar : K[X]} (hQmon : Qstar.Monic) (hQsqf : Squarefree Qstar)
    (hQA : α ≤ Qstar.natDegree) (hQB : β ≤ Qstar.natDegree)
    (ds : List (K[X] × K[X])) (δk : K[X] × K[X]) (hku : Qstar ∣ frobNormMapK δk)
    (hgood : ∀ P ∈ irredSuppK Qstar,
      ¬ (P ∣ compLam P) ∧ P ∣ compM P ∧ ¬ (P ^ 2 ∣ compM P) ∧ (compU P).card ≤ L ∧
      (∀ u₁ ∈ compU P, ∀ u₂ ∈ compU P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂)) ∧
      ¬ (P ∣ δk.2) ∧
      ∀ (hIrr : Irreducible P),
        let _ : Fact (Irreducible P) := ⟨hIrr⟩
        let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
        let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
        (iterSymmDiff (ds.map (genLamPoleCoordK P (compLam P)))
          (poleSetK P (compU P))).Nonempty) :
    |(∑ x ∈ subBoxK α β x₀,
        (deltaList (ds ++ [δk]) (chiProdK_genLam compLam compCaff compM compU Qstar) x : ℝ))| ≤
      ((2 : ℝ) ^ (ds.length + 1) * (L : ℝ)) ^ (irredSuppK Qstar).card * (qK K : ℝ) ^ Qstar.natDegree := by
  set S := irredSuppK Qstar
  have hS_mon : ∀ P ∈ S, P.Monic := fun _ hP => monic_of_mem_irredSuppK hP
  have hS_cop : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → IsCoprime P Q := fun P hP Q hQ hne =>
    (irreducible_of_mem_irredSuppK hP).coprime_iff_not_dvd.mpr (fun hd =>
      hne (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hP) (monic_of_mem_irredSuppK hQ)
        (prime_of_mem_irredSuppK hP) (prime_of_mem_irredSuppK hQ) hd))
  have hQeq : Qstar = ∏ P ∈ S, P := eq_prod_irredSuppK_of_monic_sqf hQmon hQsqf
  have hQdeg_sum : Qstar.natDegree = ∑ P ∈ S, P.natDegree := by
    conv_lhs => rw [hQeq]; exact Polynomial.natDegree_prod_of_monic S _ hS_mon
  let χ : K[X] → (K[X] × K[X]) → ℤ := fun P x =>
    deltaList (ds ++ [δk])
      (chiMultiPK_genLam (compLam P) (compCaff P) (compM P) (compU P) P) x
  have hχ_per : ∀ P ∈ S, ∀ x : K[X] × K[X], χ P x = χ P (x.1 %ₘ P, x.2 %ₘ P) := by
    intro P hP x; dsimp only [χ]; rw [deltaList_eq_prod_bits, deltaList_eq_prod_bits]
    refine Finset.prod_congr rfl (fun ε _ => ?_)
    have hPm := hS_mon P hP
    rw [chiMultiPK_genLam_modByMonic _ _ _ _ hPm,
      chiMultiPK_genLam_modByMonic _ _ _ _ hPm ((x.1 %ₘ P, x.2 %ₘ P) + _)]
    congr 1; apply Prod.ext <;> apply modByMonic_eq_of_dvd_sub_K hPm
    · exact ⟨x.1 /ₘ P, by
        change (x.1 + (bitShiftSum (ds ++ [δk]) ε).1) - (x.1 %ₘ P + (bitShiftSum (ds ++ [δk]) ε).1) = _
        linear_combination (Polynomial.modByMonic_add_div x.1 P).symm⟩
    · exact ⟨x.2 /ₘ P, by
        change (x.2 + (bitShiftSum (ds ++ [δk]) ε).2) - (x.2 %ₘ P + (bitShiftSum (ds ++ [δk]) ε).2) = _
        linear_combination (Polynomial.modByMonic_add_div x.2 P).symm⟩
  have hprod_eq : deltaList (ds ++ [δk])
      (chiProdK_genLam compLam compCaff compM compU Qstar) = fun x => ∏ P ∈ S, χ P x :=
    funext (fun x => deltaList_finset_prod (ds ++ [δk]) S _ x)
  have hprod_per : ∀ x : K[X] × K[X],
      deltaList (ds ++ [δk]) (chiProdK_genLam compLam compCaff compM compU Qstar) x =
        deltaList (ds ++ [δk]) (chiProdK_genLam compLam compCaff compM compU Qstar)
          (x.1 %ₘ Qstar, x.2 %ₘ Qstar) := by
    intro x; rw [hprod_eq]; refine Finset.prod_congr rfl (fun P hP => ?_)
    have hPm := hS_mon P hP
    have hPQ : P ∣ Qstar := by rw [hQeq]; exact Finset.dvd_prod_of_mem id hP
    have hmod : ∀ p : K[X], (p %ₘ Qstar) %ₘ P = p %ₘ P := fun p =>
      modByMonic_eq_of_dvd_sub_K hPm (dvd_trans hPQ ⟨-(p /ₘ Qstar), by
        linear_combination Polynomial.modByMonic_add_div p Qstar⟩)
    calc χ P x = χ P (x.1 %ₘ P, x.2 %ₘ P) := hχ_per P hP x
      _ = χ P ((x.1 %ₘ Qstar) %ₘ P, (x.2 %ₘ Qstar) %ₘ P) := by rw [hmod, hmod]
      _ = χ P (x.1 %ₘ Qstar, x.2 %ₘ Qstar) := (hχ_per P hP (x.1 %ₘ Qstar, x.2 %ₘ Qstar)).symm
  refine subBox_fourier_completion_K hQmon hQA hQB x₀ _ hprod_per _ (fun u v => ?_)
  rw [hprod_eq]
  have hW_crt : |(localWalshK (∏ P ∈ S, P) (fun x => ∏ P ∈ S, χ P x) u v : ℝ)| ≤
      ∏ P ∈ S, ((2 : ℝ) ^ (ds.length + 1) * (L : ℝ) * (qK K : ℝ) ^ P.natDegree) := by
    refine abs_localWalshK_finset_prod_le S id χ
      (fun P => (2 : ℝ) ^ (ds.length + 1) * (L : ℝ) * (qK K : ℝ) ^ P.natDegree)
      hS_mon hS_cop hχ_per (fun P hP u' v' => ?_) u v
    obtain ⟨hnd, hP1, hP2, hUL, hUinj, hnd2, hne⟩ := hgood P hP
    have hIrr := irreducible_of_mem_irredSuppK hP
    have hPQ : P ∣ Qstar := by rw [hQeq]; exact Finset.dvd_prod_of_mem id hP
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    have hb := abs_localWalshK_deltaList_chiMultiPK_genLam_le (hS_mon P hP) hIrr hnd
      (compCaff P) hP1 hP2 hUinj ds δk (dvd_trans hPQ hku) hnd2 (hne hIrr) u' v'
    have hbR : |(localWalshK P (χ P) u' v' : ℝ)| ≤
        (2 : ℝ) ^ (ds.length + 1) * ((compU P).card : ℝ) * (qK K : ℝ) ^ P.natDegree := by
      exact_mod_cast hb
    exact hbR.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hUL) (by positivity)) (by positivity))
  rw [← hQeq] at hW_crt
  refine hW_crt.trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, ← hQdeg_sum]


end SuperPolyChar2.Part32b
