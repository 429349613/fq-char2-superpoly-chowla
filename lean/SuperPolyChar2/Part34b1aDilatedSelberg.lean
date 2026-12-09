/-
Copyright (c) 2026 Changlong Du. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Depends on upstream `Char2Chowla` (`CappuChira/fq-char2-full-chowla-collapse`, MIT license).
-/
import SuperPolyChar2.Part34aDilatedSquareReduction

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Frontier 5A-1 — Part 34b1: Dilated `X_C`, Zero-Remainder 2-Var Selberg Sieve, Bad-Set & Cross-Collision Bounds

Implements Referee MF-1 cleanly inside `SuperPolyChar2.Part34` without editing `Part32a`/`Part32c2`/`Part32c3`:
1. Dilated squarefree relaxation `eventXCDil`, exact coprime independence, CRT product factorization,
   1-form / 2-form Cramer bounds, and `3×3` + `X_C^{dil}` exclusion using Lemma 1.2
   (`d_{ia} d_{ib} d_{ic} * dil3x3Det = D^2 * axis3x3Det`).
2. Dilated zero-remainder 2-variable Selberg sieve wrapper `prob_eventXCDil_and_eventAC_and_sifted_le`
   and cofactor-sum closure `prob_eventSDil_and_all_rough_le` (with `Dbad^{dil} = D * axisDbad h π`).
3. Dilated single-axis bad event `isDilAxisBadK` (shifted thresholds `hstar + 2 * δ`, `D₀ + δ`),
   `d`-way bad-set intersection density bound `prob_eventSDil_and_all_dilAxisBad_le`, and dilated
   cross-collision density bound `dil_cross_collision_avg_le` (`≤ (L * 2^j)^2 * (dD + δ) * q^{-j₀}`).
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

/-! ## Section 1: Dilated `eventXCDil`, CRT Factorization & `3×3` Exclusion (MF-1) -/

/-- Dilated squarefree support event: `∀ i, Squarefree ((c i)^2 * G + a i)`. -/
def eventSDil {L : ℕ} (c a : Fin L → K[X]) (G : K[X]) : Prop :=
  ∀ i : Fin L, Squarefree ((c i) ^ 2 * G + a i)

/-- Finite-modulus relaxation `X_C^{dil}` of `eventSDil`. -/
def eventXCDil {L : ℕ} (c a : Fin L → K[X]) (M : K[X]) (G : K[X]) : Prop :=
  ∀ ℓ ∈ irredSuppK M, ∀ i : Fin L, ¬ (ℓ ^ 2 ∣ (c i) ^ 2 * G + a i)

/-- Residue-box predicate for `eventXCDil` modulo `M`. -/
def eventXCDilMod {L : ℕ} (c a : Fin L → K[X]) (M : K[X]) (r : K[X] × K[X]) : Prop :=
  ∀ ℓ ∈ irredSuppK M, ∀ i : Fin L,
    ¬ (ℓ ∣ c i * r.1 + split0K (a i) ∧ ℓ ∣ c i * r.2 + split1K (a i))

/-- Local residue-box predicate at a single prime `ℓ` for `eventXCDil`. -/
def eventXCDilLocal {L : ℕ} (c a : Fin L → K[X]) (ℓ : K[X]) (r : K[X] × K[X]) : Prop :=
  ∀ i : Fin L, ¬ (ℓ ∣ c i * r.1 + split0K (a i) ∧ ℓ ∣ c i * r.2 + split1K (a i))

omit [Fintype K] [CharP K 2] in
theorem eventSDil_imp_eventXCDil {L : ℕ} (c a : Fin L → K[X]) (M G : K[X])
    (hS : eventSDil c a G) : eventXCDil c a M G := by
  intro ℓ hℓ i hd
  have hIrr := irreducible_of_mem_irredSuppK hℓ
  exact hIrr.not_isUnit (hS i ℓ (by rwa [← sq]))

theorem split0K_mul_sq (c G : K[X]) : split0K (c ^ 2 * G) = c * split0K G := by
  have h : c ^ 2 * G = (c * split0K G) ^ 2 + Polynomial.X * (c * split1K G) ^ 2 := by
    conv_lhs => rw [frobenius_split_exists_K G]
    ring
  rw [h, split0K_frob]

theorem split1K_mul_sq (c G : K[X]) : split1K (c ^ 2 * G) = c * split1K G := by
  have h : c ^ 2 * G = (c * split0K G) ^ 2 + Polynomial.X * (c * split1K G) ^ 2 := by
    conv_lhs => rw [frobenius_split_exists_K G]
    ring
  rw [h, split1K_frob]

theorem eventXCDil_iff_modByMonic {L : ℕ} {c a : Fin L → K[X]} {M : K[X]} (hMm : M.Monic) (G : K[X]) :
    eventXCDil c a M G ↔ eventXCDilMod c a M (split0K G %ₘ M, split1K G %ₘ M) := by
  unfold eventXCDil eventXCDilMod
  refine forall₂_congr (fun ℓ hℓ => forall_congr' (fun i => not_congr ?_))
  have hIrr := irreducible_of_mem_irredSuppK hℓ
  have hℓM : ℓ ∣ M := ((mem_irredSuppK_iff hMm.ne_zero).mp hℓ).2.2
  rw [irred_sq_dvd_add_iff hIrr, split0K_mul_sq, split1K_mul_sq]
  have hiff0 : (ℓ ∣ c i * split0K G + split0K (a i)) ↔ (ℓ ∣ c i * (split0K G %ₘ M) + split0K (a i)) := by
    have hd : ℓ ∣ c i * (split0K G - split0K G %ₘ M) :=
      dvd_mul_of_dvd_right (dvd_trans hℓM (dvd_sub_modByMonic_K (split0K G) M)) _
    constructor
    · intro h1
      rw [show c i * (split0K G %ₘ M) + split0K (a i) =
          (c i * split0K G + split0K (a i)) - c i * (split0K G - split0K G %ₘ M) by ring]
      exact dvd_sub h1 hd
    · intro h1
      rw [show c i * split0K G + split0K (a i) =
          (c i * (split0K G %ₘ M) + split0K (a i)) + c i * (split0K G - split0K G %ₘ M) by ring]
      exact dvd_add h1 hd
  have hiff1 : (ℓ ∣ c i * split1K G + split1K (a i)) ↔ (ℓ ∣ c i * (split1K G %ₘ M) + split1K (a i)) := by
    have hd : ℓ ∣ c i * (split1K G - split1K G %ₘ M) :=
      dvd_mul_of_dvd_right (dvd_trans hℓM (dvd_sub_modByMonic_K (split1K G) M)) _
    constructor
    · intro h1
      rw [show c i * (split1K G %ₘ M) + split1K (a i) =
          (c i * split1K G + split1K (a i)) - c i * (split1K G - split1K G %ₘ M) by ring]
      exact dvd_sub h1 hd
    · intro h1
      rw [show c i * split1K G + split1K (a i) =
          (c i * (split1K G %ₘ M) + split1K (a i)) + c i * (split1K G - split1K G %ₘ M) by ring]
      exact dvd_add h1 hd
  rw [hiff0, hiff1]

theorem prob_eventXCDil_and_eventAC_and_coprime_eq {n L d : ℕ}
    (c a : Fin L → K[X]) (F : Fin d → AffineForm2K K) (C : Fin d → K[X])
    (hCm : ∀ j, (C j).Monic) {U : K[X]} (hUm : U.Monic)
    (hcop : IsCoprime (lcmModK C) U)
    (h2deg : 2 * ((lcmModK C).natDegree + U.natDegree) ≤ n)
    (Z : K[X] → Prop) (QZ : K[X] × K[X] → Prop)
    (hZmeas : ∀ G, Z G ↔ QZ (split0K G %ₘ U, split1K G %ₘ U)) :
    probMonicDegK K n (fun G => eventXCDil c a (lcmModK C) G ∧ eventAC (fun j => (F j).evalPoly) C G ∧ Z G) =
      probMonicDegK K n (fun G => eventXCDil c a (lcmModK C) G ∧ eventAC (fun j => (F j).evalPoly) C G) *
        probMonicDegK K n Z := by
  have hMm : (lcmModK C).Monic := lcmModK_monic C
  have hCM : ∀ j, C j ∣ lcmModK C := fun j => dvd_lcmModK (hCm j)
  have heq : probMonicDegK K n (fun G => eventXCDil c a (lcmModK C) G ∧ eventAC (fun j => (F j).evalPoly) C G ∧ Z G) =
      probMonicDegK K n (fun G => (eventXCDil c a (lcmModK C) G ∧ eventAC (fun j => (F j).evalPoly) C G) ∧ Z G) := by
    unfold probMonicDegK; congr 3; ext G; simp [and_assoc]
  rw [heq]
  exact prob_monicDegK_coprime_indep hMm hUm hcop h2deg
    (fun G => eventXCDil c a (lcmModK C) G ∧ eventAC (fun j => (F j).evalPoly) C G) Z
    (fun r => eventXCDilMod c a (lcmModK C) r ∧ eventACMod F C r) QZ
    (fun G => and_congr (eventXCDil_iff_modByMonic hMm G) (eventAC_iff_modByMonic hCM G))
    hZmeas

/-- Local dilated density `ρ_ℓ^{dil}(C)` modulo `ℓ ^ multK (lcmModK C) ℓ`. -/
noncomputable def localDensityXCDil {L d : ℕ} (c a : Fin L → K[X]) (F : Fin d → AffineForm2K K)
    (C : Fin d → K[X]) (ℓ : K[X]) : ℝ :=
  probModPairK K (ℓ ^ multK (lcmModK C) ℓ)
    (fun r => eventXCDilLocal c a ℓ r ∧ eventACLocal F C ℓ r)

theorem prob_eventXCDil_and_eventAC_eq_crt_prod {n L d : ℕ}
    (c a : Fin L → K[X]) (F : Fin d → AffineForm2K K) (C : Fin d → K[X])
    (hCm : ∀ j, (C j).Monic) (h2M : 2 * (lcmModK C).natDegree ≤ n) :
    probMonicDegK K n (fun G => eventXCDil c a (lcmModK C) G ∧ eventAC (fun j => (F j).evalPoly) C G) =
      ∏ ℓ ∈ irredSuppK (lcmModK C), localDensityXCDil c a F C ℓ := by
  set M := lcmModK C
  have hMm : M.Monic := lcmModK_monic C
  have hCM : ∀ j, C j ∣ M := fun j => dvd_lcmModK (hCm j)
  rw [prob_monicDegK_of_modByMonic hMm h2M
    (fun G => eventXCDil c a M G ∧ eventAC (fun j => (F j).evalPoly) C G)
    (fun r => eventXCDilMod c a M r ∧ eventACMod F C r)
    (fun G => and_congr (eventXCDil_iff_modByMonic hMm G) (eventAC_iff_modByMonic hCM G))]
  have hMeq : M = ∏ ℓ ∈ irredSuppK M, ℓ ^ multK M ℓ := monic_eq_prod_irredSuppK hMm
  have hmon : ∀ ℓ ∈ irredSuppK M, (ℓ ^ multK M ℓ).Monic := fun ℓ hℓ => (monic_of_mem_irredSuppK hℓ).pow _
  have hcop : ∀ ℓ₁ ∈ irredSuppK M, ∀ ℓ₂ ∈ irredSuppK M, ℓ₁ ≠ ℓ₂ →
      IsCoprime (ℓ₁ ^ multK M ℓ₁) (ℓ₂ ^ multK M ℓ₂) := fun ℓ₁ h1 ℓ₂ h2 hne =>
    (((irreducible_of_mem_irredSuppK h1).coprime_iff_not_dvd.mpr (fun hd =>
      hne (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK h1) (monic_of_mem_irredSuppK h2)
        (prime_of_mem_irredSuppK h1) (prime_of_mem_irredSuppK h2) hd))).pow_left).pow_right
  have hiff : ∀ r : K[X] × K[X],
      (eventXCDilMod c a M r ∧ eventACMod F C r) ↔
      (∀ ℓ ∈ irredSuppK M,
        (eventXCDilLocal c a ℓ (r.1 %ₘ ℓ ^ multK M ℓ, r.2 %ₘ ℓ ^ multK M ℓ) ∧
         eventACLocal F C ℓ (r.1 %ₘ ℓ ^ multK M ℓ, r.2 %ₘ ℓ ^ multK M ℓ))) := by
    intro r
    have hlocal_mod : ∀ ℓ ∈ irredSuppK M,
        (eventXCDilLocal c a ℓ (r.1 %ₘ ℓ ^ multK M ℓ, r.2 %ₘ ℓ ^ multK M ℓ) ↔ eventXCDilLocal c a ℓ r) ∧
        (eventACLocal F C ℓ (r.1 %ₘ ℓ ^ multK M ℓ, r.2 %ₘ ℓ ^ multK M ℓ) ↔ eventACLocal F C ℓ r) := by
      intro ℓ hℓ
      have hepos : 1 ≤ multK M ℓ := multK_pos_of_mem_irredSuppK hℓ
      have hℓ_pow : ℓ ∣ ℓ ^ multK M ℓ := dvd_pow_self ℓ (by omega)
      have hd0 : ℓ ^ multK M ℓ ∣ r.1 - r.1 %ₘ ℓ ^ multK M ℓ := dvd_sub_modByMonic_K r.1 _
      have hd1 : ℓ ^ multK M ℓ ∣ r.2 - r.2 %ₘ ℓ ^ multK M ℓ := dvd_sub_modByMonic_K r.2 _
      constructor
      · unfold eventXCDilLocal
        refine forall_congr' (fun i => not_congr (and_congr ?_ ?_))
        · have h0 := dvd_mul_of_dvd_right (dvd_trans hℓ_pow hd0) (c i)
          constructor
          · intro h1; rw [show c i * r.1 + split0K (a i) =
                (c i * (r.1 %ₘ ℓ ^ multK M ℓ) + split0K (a i)) + c i * (r.1 - r.1 %ₘ ℓ ^ multK M ℓ) by ring]
            exact dvd_add h1 h0
          · intro h1; rw [show c i * (r.1 %ₘ ℓ ^ multK M ℓ) + split0K (a i) =
                (c i * r.1 + split0K (a i)) - c i * (r.1 - r.1 %ₘ ℓ ^ multK M ℓ) by ring]
            exact dvd_sub h1 h0
        · have h1' := dvd_mul_of_dvd_right (dvd_trans hℓ_pow hd1) (c i)
          constructor
          · intro h1; rw [show c i * r.2 + split1K (a i) =
                (c i * (r.2 %ₘ ℓ ^ multK M ℓ) + split1K (a i)) + c i * (r.2 - r.2 %ₘ ℓ ^ multK M ℓ) by ring]
            exact dvd_add h1 h1'
          · intro h1; rw [show c i * (r.2 %ₘ ℓ ^ multK M ℓ) + split1K (a i) =
                (c i * r.2 + split1K (a i)) - c i * (r.2 - r.2 %ₘ ℓ ^ multK M ℓ) by ring]
            exact dvd_sub h1 h1'
      · unfold eventACLocal AffineForm2K.evalPair
        refine forall_congr' (fun j => ?_)
        have hle : multK (C j) ℓ ≤ multK M ℓ := by
          rw [multK_lcmModK (monic_of_mem_irredSuppK hℓ) (prime_of_mem_irredSuppK hℓ)]
          exact Finset.le_sup (f := fun i => multK (C i) ℓ) (mem_univ j)
        have hpow_dvd : ℓ ^ multK (C j) ℓ ∣ ℓ ^ multK M ℓ := pow_dvd_pow ℓ hle
        have hdiff : ((F j).α₁ * r.1 + (F j).α₀ * r.2 + (F j).c) -
            ((F j).α₁ * (r.1 %ₘ ℓ ^ multK M ℓ) + (F j).α₀ * (r.2 %ₘ ℓ ^ multK M ℓ) + (F j).c) =
            (F j).α₁ * (r.1 - r.1 %ₘ ℓ ^ multK M ℓ) + (F j).α₀ * (r.2 - r.2 %ₘ ℓ ^ multK M ℓ) := by ring
        have hdd : ℓ ^ multK (C j) ℓ ∣ ((F j).α₁ * r.1 + (F j).α₀ * r.2 + (F j).c) -
            ((F j).α₁ * (r.1 %ₘ ℓ ^ multK M ℓ) + (F j).α₀ * (r.2 %ₘ ℓ ^ multK M ℓ) + (F j).c) := by
          rw [hdiff]; exact dvd_add (dvd_mul_of_dvd_right (dvd_trans hpow_dvd hd0) _)
            (dvd_mul_of_dvd_right (dvd_trans hpow_dvd hd1) _)
        constructor
        · intro h1; rw [show (F j).α₁ * r.1 + (F j).α₀ * r.2 + (F j).c =
              ((F j).α₁ * (r.1 %ₘ ℓ ^ multK M ℓ) + (F j).α₀ * (r.2 %ₘ ℓ ^ multK M ℓ) + (F j).c) +
              (((F j).α₁ * r.1 + (F j).α₀ * r.2 + (F j).c) -
                ((F j).α₁ * (r.1 %ₘ ℓ ^ multK M ℓ) + (F j).α₀ * (r.2 %ₘ ℓ ^ multK M ℓ) + (F j).c)) by ring]
          exact dvd_add h1 hdd
        · intro h1; rw [show (F j).α₁ * (r.1 %ₘ ℓ ^ multK M ℓ) + (F j).α₀ * (r.2 %ₘ ℓ ^ multK M ℓ) + (F j).c =
              ((F j).α₁ * r.1 + (F j).α₀ * r.2 + (F j).c) -
              (((F j).α₁ * r.1 + (F j).α₀ * r.2 + (F j).c) -
                ((F j).α₁ * (r.1 %ₘ ℓ ^ multK M ℓ) + (F j).α₀ * (r.2 %ₘ ℓ ^ multK M ℓ) + (F j).c)) by ring]
          exact dvd_sub h1 hdd
    constructor
    · rintro ⟨hX, hA⟩ ℓ hℓ
      refine ⟨(hlocal_mod ℓ hℓ).1.mpr (hX ℓ hℓ), (hlocal_mod ℓ hℓ).2.mpr (fun j => ?_)⟩
      have hCj_pow : ℓ ^ multK (C j) ℓ ∣ C j :=
        (pow_dvd_iff_multK_le (monic_of_mem_irredSuppK hℓ) (prime_of_mem_irredSuppK hℓ)
          (hCm j).ne_zero (multK (C j) ℓ)).mpr le_rfl
      exact dvd_trans hCj_pow (hA j)
    · intro hall
      refine ⟨fun ℓ hℓ => (hlocal_mod ℓ hℓ).1.mp (hall ℓ hℓ).1, fun j => ?_⟩
      rw [monic_eq_prod_irredSuppK (hCm j)]
      refine Finset.prod_dvd_of_coprime ?_ (fun ℓ hℓ => ?_)
      · intro ℓ₁ h1 ℓ₂ h2 hne
        exact (((irreducible_of_mem_irredSuppK h1).coprime_iff_not_dvd.mpr (fun hd =>
          hne (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK h1) (monic_of_mem_irredSuppK h2)
            (prime_of_mem_irredSuppK h1) (prime_of_mem_irredSuppK h2) hd))).pow_left).pow_right
      · exact (hlocal_mod ℓ (mem_irredSuppK_lcmModK_iff.mpr ⟨j, hℓ⟩)).2.mp (hall ℓ (mem_irredSuppK_lcmModK_iff.mpr ⟨j, hℓ⟩)).2 j
  have hrew : probModPairK K M (fun r => eventXCDilMod c a M r ∧ eventACMod F C r) =
      probModPairK K (∏ ℓ ∈ irredSuppK M, ℓ ^ multK M ℓ)
        (fun r => ∀ ℓ ∈ irredSuppK M,
          eventXCDilLocal c a ℓ (r.1 %ₘ ℓ ^ multK M ℓ, r.2 %ₘ ℓ ^ multK M ℓ) ∧
          eventACLocal F C ℓ (r.1 %ₘ ℓ ^ multK M ℓ, r.2 %ₘ ℓ ^ multK M ℓ)) := by
    rw [probModPairK_congr hiff]
    exact congrArg (fun P => probModPairK K P (fun r => ∀ ℓ ∈ irredSuppK M,
      eventXCDilLocal c a ℓ (r.1 %ₘ ℓ ^ multK M ℓ, r.2 %ₘ ℓ ^ multK M ℓ) ∧
      eventACLocal F C ℓ (r.1 %ₘ ℓ ^ multK M ℓ, r.2 %ₘ ℓ ^ multK M ℓ))) hMeq
  rw [hrew]
  exact probModPairK_finset_prod (irredSuppK M) (fun ℓ => ℓ ^ multK M ℓ) hmon hcop
    (fun ℓ r => eventXCDilLocal c a ℓ r ∧ eventACLocal F C ℓ r)

theorem localDensityXCDil_le_two_form {L d : ℕ} (c a : Fin L → K[X]) (F : Fin d → AffineForm2K K)
    (C : Fin d → K[X]) {ℓ : K[X]} (hℓm : ℓ.Monic) (hℓ : Irreducible ℓ)
    {j₁ j₂ : Fin d} (hdet : ¬ (ℓ ∣ (F j₁).det2 (F j₂))) :
    localDensityXCDil c a F C ℓ ≤
      (qK K : ℝ) ^ (-(((multK (C j₁) ℓ + multK (C j₂) ℓ) * ℓ.natDegree : ℕ) : ℤ)) := by
  have hPr : Prime ℓ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hℓ
  set e := multK (lcmModK C) ℓ
  have hv1 : multK (C j₁) ℓ ≤ e := by
    dsimp only [e]; rw [multK_lcmModK hℓm hPr]; exact Finset.le_sup (f := fun i => multK (C i) ℓ) (mem_univ j₁)
  have hv2 : multK (C j₂) ℓ ≤ e := by
    dsimp only [e]; rw [multK_lcmModK hℓm hPr]; exact Finset.le_sup (f := fun i => multK (C i) ℓ) (mem_univ j₂)
  unfold localDensityXCDil
  refine (probModPairK_mono (M := ℓ ^ e)
    (Q₁ := fun r => eventXCDilLocal c a ℓ r ∧ eventACLocal F C ℓ r)
    (Q₂ := fun r => ℓ ^ multK (C j₁) ℓ ∣ (F j₁).evalPair r ∧
      ℓ ^ multK (C j₂) ℓ ∣ (F j₂).evalPair r)
    (fun r hr => ⟨hr.2 j₁, hr.2 j₂⟩)).trans_eq ?_
  rw [probModPairK_eq_div (M := ℓ ^ e), card_two_affine_forms_dvd_pow_eq hℓm hℓ hv1 hv2 (F j₁) (F j₂) hdet,
    Nat.cast_pow, hℓm.natDegree_pow e, zpow_neg, zpow_natCast]
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  rw [div_eq_iff (pow_ne_zero _ hqpos.ne'), eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hqpos.ne'), ← pow_add]
  congr 1
  have h1 : (multK (C j₁) ℓ + multK (C j₂) ℓ) * ℓ.natDegree = multK (C j₁) ℓ * ℓ.natDegree + multK (C j₂) ℓ * ℓ.natDegree := add_mul _ _ _
  have h2 : multK (C j₁) ℓ * ℓ.natDegree ≤ e * ℓ.natDegree := Nat.mul_le_mul_right _ hv1
  have h3 : multK (C j₂) ℓ * ℓ.natDegree ≤ e * ℓ.natDegree := Nat.mul_le_mul_right _ hv2
  have h2e : 2 * e * ℓ.natDegree = e * ℓ.natDegree + e * ℓ.natDegree := by ring
  omega

theorem localDensityXCDil_le_one_form {L d : ℕ} (c a : Fin L → K[X]) (F : Fin d → AffineForm2K K)
    (C : Fin d → K[X]) {ℓ : K[X]} (hℓm : ℓ.Monic) (hℓ : Irreducible ℓ)
    {j₁ : Fin d} (hprim : ¬ (ℓ ∣ (F j₁).α₁) ∨ ¬ (ℓ ∣ (F j₁).α₀)) :
    localDensityXCDil c a F C ℓ ≤
      (qK K : ℝ) ^ (-((multK (C j₁) ℓ * ℓ.natDegree : ℕ) : ℤ)) := by
  have hPr : Prime ℓ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hℓ
  set e := multK (lcmModK C) ℓ
  have hv1 : multK (C j₁) ℓ ≤ e := by
    dsimp only [e]; rw [multK_lcmModK hℓm hPr]; exact Finset.le_sup (f := fun i => multK (C i) ℓ) (mem_univ j₁)
  refine (probModPairK_mono (fun r ⟨_, hA⟩ => hA j₁)).trans_eq ?_
  rw [probModPairK_eq_div (M := ℓ ^ e), card_affine_form_dvd_pow_eq hℓm hℓ hv1 (F j₁) hprim,
    Nat.cast_pow, hℓm.natDegree_pow e, zpow_neg, zpow_natCast]
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  rw [div_eq_iff (pow_ne_zero _ hqpos.ne'), eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hqpos.ne'), ← pow_add]
  congr 1
  have h2 : multK (C j₁) ℓ * ℓ.natDegree ≤ e * ℓ.natDegree := Nat.mul_le_mul_right _ hv1
  have h2e : 2 * e * ℓ.natDegree = e * ℓ.natDegree + e * ℓ.natDegree := by ring
  omega

/-- **Dilated `3×3` + `X_C^{dil}` Exclusion** (via Lemma 1.2):
If three distinct forms `j₁, j₂, j₃` satisfy `1 ≤ multK (C j) ℓ` and `ℓ` divides none of `D`,
`axisDet (π a) (π b)`, or `axis3x3Det (π a) (π b) (π c) (h ia) (h ib) (h ic)`, then `localDensityXCDil = 0`! -/
theorem localDensityXCDil_eq_zero_of_three_dvd {L d : ℕ}
    (h d_tup c a : Fin L → K[X]) {D r₀ : K[X]}
    (hdc : ∀ i, d_tup i * c i = D) (hda : ∀ i, (d_tup i) ^ 2 * a i = r₀ + h i)
    (π : Fin d → K[X]) (idx : Fin d → Fin L) (C : Fin d → K[X])
    {ℓ : K[X]} (hℓ : Irreducible ℓ) (hℓD : ¬ (ℓ ∣ D))
    (hdet2 : ∀ a' b' : Fin d, a' ≠ b' → ¬ (ℓ ∣ axisDet (π a') (π b')))
    (hdet3 : ∀ a' b' c' : Fin d, a' ≠ b' → a' ≠ c' → b' ≠ c' →
      idx a' ≠ idx b' → idx a' ≠ idx c' → idx b' ≠ idx c' →
      ¬ (ℓ ∣ axis3x3Det (π a') (π b') (π c') (h (idx a')) (h (idx b')) (h (idx c'))))
    {j₁ j₂ j₃ : Fin d} (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃)
    (hv1 : 1 ≤ multK (C j₁) ℓ) (hv2 : 1 ≤ multK (C j₂) ℓ) (hv3 : 1 ≤ multK (C j₃) ℓ) :
    localDensityXCDil c a (fun j => dilForm2K (π j) (c (idx j)) (a (idx j))) C ℓ = 0 := by
  have hPr : Prime ℓ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hℓ
  unfold localDensityXCDil
  apply probModPairK_eq_zero_of_forall_not
  intro r ⟨hX, hA⟩
  let G : K[X] := r.1.1 ^ 2 + Polynomial.X * r.2.1 ^ 2
  have hsp0 : split0K G = r.1.1 := split0K_frob r.1.1 r.2.1
  have hsp1 : split1K G = r.2.1 := split1K_frob r.1.1 r.2.1
  have hdvd : ∀ j ∈ ({j₁, j₂, j₃} : Finset (Fin d)), ℓ ∣ axisD (π j) ((c (idx j)) ^ 2 * G + a (idx j)) := by
    intro j hj
    have hv : 1 ≤ multK (C j) ℓ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> assumption
    have h1 := dvd_trans (dvd_pow_self ℓ (by omega)) (hA j)
    have hev : (dilForm2K (π j) (c (idx j)) (a (idx j))).evalPair (r.1.1, r.2.1) =
        axisD (π j) ((c (idx j)) ^ 2 * G + a (idx j)) := by
      rw [← hsp0, ← hsp1]; exact dilForm2K_evalPoly (π j) (c (idx j)) (a (idx j)) G
    rwa [← hev]
  have hpair_contra : ∀ a' b' : Fin d, a' ≠ b' → idx a' = idx b' →
      ℓ ∣ axisD (π a') ((c (idx a')) ^ 2 * G + a (idx a')) →
      ℓ ∣ axisD (π b') ((c (idx b')) ^ 2 * G + a (idx b')) → False := by
    intro a' b' hab hidx ha hb
    rw [← hidx] at hb
    set i := idx a'
    have htwo : (2 : K[X]) = 0 := two_eq_zero_polyK
    have hD_form : ∀ π' : K[X], axisD π' ((c i) ^ 2 * G + a i) =
        split0K π' * (c i * split1K G + split1K (a i)) + split1K π' * (c i * split0K G + split0K (a i)) := fun π' => by
      rw [axisD_eq, split0K_add, split1K_add, split0K_mul_sq, split1K_mul_sq]
    have heq0 : axisDet (π a') (π b') * (c i * split0K G + split0K (a i)) =
        split0K (π b') * axisD (π a') ((c i) ^ 2 * G + a i) +
        split0K (π a') * axisD (π b') ((c i) ^ 2 * G + a i) -
        (2 : K[X]) * (split0K (π a') * split0K (π b') * (c i * split1K G + split1K (a i))) := by
      unfold axisDet; rw [hD_form (π a'), hD_form (π b')]; ring
    have heq1 : axisDet (π a') (π b') * (c i * split1K G + split1K (a i)) =
        split1K (π b') * axisD (π a') ((c i) ^ 2 * G + a i) +
        split1K (π a') * axisD (π b') ((c i) ^ 2 * G + a i) -
        (2 : K[X]) * (split1K (π a') * split1K (π b') * (c i * split0K G + split0K (a i))) := by
      unfold axisDet; rw [hD_form (π a'), hD_form (π b')]; ring
    rw [htwo, zero_mul, sub_zero] at heq0 heq1
    have hℓ0 : ℓ ∣ c i * split0K G + split0K (a i) :=
      (hPr.dvd_or_dvd (by rw [heq0]; exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _))).resolve_left (hdet2 a' b' hab)
    have hℓ1 : ℓ ∣ c i * split1K G + split1K (a i) :=
      (hPr.dvd_or_dvd (by rw [heq1]; exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _))).resolve_left (hdet2 a' b' hab)
    rw [hsp0] at hℓ0; rw [hsp1] at hℓ1
    exact hX i ⟨hℓ0, hℓ1⟩
  have hd1 := hdvd j₁ (by simp)
  have hd2 := hdvd j₂ (by simp)
  have hd3 := hdvd j₃ (by simp)
  by_cases hi12 : idx j₁ = idx j₂
  · exact hpair_contra j₁ j₂ h12 hi12 hd1 hd2
  · by_cases hi13 : idx j₁ = idx j₃
    · exact hpair_contra j₁ j₃ h13 hi13 hd1 hd3
    · by_cases hi23 : idx j₂ = idx j₃
      · exact hpair_contra j₂ j₃ h23 hi23 hd2 hd3
      · have hℓ_dil : ℓ ∣ dil3x3Det (π j₁) (π j₂) (π j₃) (c (idx j₁)) (c (idx j₂)) (c (idx j₃))
            (a (idx j₁)) (a (idx j₂)) (a (idx j₃)) := by
          rw [dil3x3Det_eq_linear_comb _ _ _ _ _ _ _ _ _ G]
          exact dvd_add (dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _))
            (dvd_mul_of_dvd_right hd3 _)
        have hℓ_prod : ℓ ∣ D ^ 2 * axis3x3Det (π j₁) (π j₂) (π j₃) (h (idx j₁)) (h (idx j₂)) (h (idx j₃)) := by
          rw [← mul_dil3x3Det_eq_sq_mul_axis3x3Det (hdc (idx j₁)) (hdc (idx j₂)) (hdc (idx j₃))
            (hda (idx j₁)) (hda (idx j₂)) (hda (idx j₃))]
          exact dvd_mul_of_dvd_right hℓ_dil _
        have hndD2 : ¬ (ℓ ∣ D ^ 2) := fun hD2 => hℓD (hPr.dvd_of_dvd_pow hD2)
        exact hdet3 j₁ j₂ j₃ h12 h13 h23 hi12 hi13 hi23 ((hPr.dvd_or_dvd hℓ_prod).resolve_left hndD2)

private theorem finset_prod_zpow_qK_34 {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, (qK K : ℝ) ^ (f i)) = (qK K : ℝ) ^ (∑ i ∈ s, f i) := by
  have hq0 : (qK K : ℝ) ≠ 0 := (qK_cast_pos (K := K)).ne'
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hq0]

theorem prob_eventXCDil_and_eventAC_le_inv_prod_3x3 {n L d : ℕ}
    (h d_tup c a : Fin L → K[X]) {D r₀ : K[X]}
    (hdc : ∀ i, d_tup i * c i = D) (hda : ∀ i, (d_tup i) ^ 2 * a i = r₀ + h i)
    (π : Fin d → K[X]) (idx : Fin d → Fin L) (C : Fin d → K[X])
    (hCm : ∀ j, (C j).Monic) (hπirr : ∀ j, Irreducible (π j))
    (h2M : 2 * (lcmModK C).natDegree ≤ n)
    (hndD : ∀ ℓ ∈ irredSuppK (lcmModK C), ¬ (ℓ ∣ D))
    (hdet2 : ∀ ℓ ∈ irredSuppK (lcmModK C), ∀ a' b' : Fin d, a' ≠ b' → ¬ (ℓ ∣ axisDet (π a') (π b')))
    (hdet3 : ∀ ℓ ∈ irredSuppK (lcmModK C), ∀ a' b' c' : Fin d, a' ≠ b' → a' ≠ c' → b' ≠ c' →
      idx a' ≠ idx b' → idx a' ≠ idx c' → idx b' ≠ idx c' →
      ¬ (ℓ ∣ axis3x3Det (π a') (π b') (π c') (h (idx a')) (h (idx b')) (h (idx c')))) :
    probMonicDegK K n (fun G => eventXCDil c a (lcmModK C) G ∧
        eventAC (fun j => (dilForm2K (π j) (c (idx j)) (a (idx j))).evalPoly) C G) ≤
      ∏ j : Fin d, (qK K : ℝ) ^ (-((C j).natDegree : ℤ)) := by
  set F : Fin d → AffineForm2K K := fun j => dilForm2K (π j) (c (idx j)) (a (idx j))
  rw [prob_eventXCDil_and_eventAC_eq_crt_prod c a F C hCm h2M]
  have hloc : ∀ ℓ ∈ irredSuppK (lcmModK C),
      localDensityXCDil c a F C ℓ ≤
        (qK K : ℝ) ^ (-(((∑ j : Fin d, multK (C j) ℓ) * ℓ.natDegree : ℕ) : ℤ)) := by
    intro ℓ hℓ
    have hℓm := monic_of_mem_irredSuppK hℓ
    have hℓi := irreducible_of_mem_irredSuppK hℓ
    have hℓPr : Prime ℓ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hℓi
    have hnd_c : ∀ i : Fin L, ¬ (ℓ ∣ c i) := fun i hc => hndD ℓ hℓ (dvd_trans hc ⟨d_tup i, by rw [mul_comm, hdc i]⟩)
    set Pos := (univ : Finset (Fin d)).filter (fun j => 1 ≤ multK (C j) ℓ)
    have hsum_eq : (∑ j : Fin d, multK (C j) ℓ) = ∑ j ∈ Pos, multK (C j) ℓ := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hnot => ?_)
      have : ¬ (1 ≤ multK (C j) ℓ) := fun h1 => hnot (Finset.mem_filter.mpr ⟨mem_univ j, h1⟩)
      omega
    by_cases h3 : 3 ≤ Pos.card
    · obtain ⟨j₁, h1⟩ := Finset.card_pos.mp (by omega : 0 < Pos.card)
      obtain ⟨j₂, h2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h1]; omega : 0 < (Pos.erase j₁).card)
      obtain ⟨j₃, h3'⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1]; omega : 0 < ((Pos.erase j₁).erase j₂).card)
      have h12 : j₁ ≠ j₂ := (Finset.ne_of_mem_erase h2).symm
      have h23 : j₂ ≠ j₃ := (Finset.ne_of_mem_erase h3').symm
      have h13 : j₁ ≠ j₃ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h3')).symm
      have h0 := localDensityXCDil_eq_zero_of_three_dvd h d_tup c a hdc hda π idx C hℓi
        (hndD ℓ hℓ) (hdet2 ℓ hℓ) (hdet3 ℓ hℓ) h12 h13 h23
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase h2)).2
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h3'))).2
      rw [h0]; exact zpow_nonneg (qK_cast_pos (K := K)).le _
    · push Not at h3
      have hcard_le2 : Pos.card ≤ 2 := by omega
      rcases Nat.le_succ_iff.mp hcard_le2 with hle1 | hcard2
      · rcases Nat.le_succ_iff.mp hle1 with hcard0 | hcard1
        · have hemp : Pos = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0)
          rw [hsum_eq, hemp, Finset.sum_empty, zero_mul, Nat.cast_zero, neg_zero, zpow_zero]
          exact probModPairK_le_one _ _
        · obtain ⟨j₁, hPos⟩ := Finset.card_eq_one.mp hcard1
          rw [hsum_eq, hPos, Finset.sum_singleton]
          refine localDensityXCDil_le_one_form c a F C hℓm hℓi (j₁ := j₁) ?_
          by_contra hboth; push Not at hboth
          have h1 : ℓ ∣ split1K (π j₁) := (hℓPr.dvd_or_dvd hboth.1).resolve_left (hnd_c (idx j₁))
          have h0 : ℓ ∣ split0K (π j₁) := (hℓPr.dvd_or_dvd hboth.2).resolve_left (hnd_c (idx j₁))
          have hsq : ℓ ^ 2 ∣ π j₁ := (irred_sq_dvd_iff_splits hℓi).mpr ⟨h0, h1⟩
          exact hℓi.not_isUnit ((hπirr j₁).squarefree ℓ (by rwa [← sq]))
      · obtain ⟨j₁, j₂, h12, hPos⟩ := Finset.card_eq_two.mp hcard2
        rw [hsum_eq, hPos, Finset.sum_pair h12]
        refine localDensityXCDil_le_two_form c a F C hℓm hℓi (j₁ := j₁) (j₂ := j₂) ?_
        dsimp only [F]; rw [dilForm2K_det2]
        intro hdvd
        rcases hℓPr.dvd_or_dvd hdvd with hcc | hdet
        · rcases hℓPr.dvd_or_dvd hcc with hc1 | hc2
          · exact hnd_c (idx j₁) hc1
          · exact hnd_c (idx j₂) hc2
        · exact hdet2 ℓ hℓ j₁ j₂ h12 hdet
  have hprod_le : (∏ ℓ ∈ irredSuppK (lcmModK C), localDensityXCDil c a F C ℓ) ≤
      ∏ ℓ ∈ irredSuppK (lcmModK C),
        (qK K : ℝ) ^ (-(((∑ j : Fin d, multK (C j) ℓ) * ℓ.natDegree : ℕ) : ℤ)) :=
    Finset.prod_le_prod₀ (fun ℓ _ => by unfold localDensityXCDil probModPairK; positivity) hloc
  refine hprod_le.trans_eq ?_
  rw [finset_prod_zpow_qK_34, finset_prod_zpow_qK_34]
  congr 1
  have hCdeg : ∀ j : Fin d, ((C j).natDegree : ℤ) =
      ∑ ℓ ∈ irredSuppK (lcmModK C), ((multK (C j) ℓ * ℓ.natDegree : ℕ) : ℤ) := fun j => by
    have hnat : (C j).natDegree = ∑ ℓ ∈ irredSuppK (lcmModK C), multK (C j) ℓ * ℓ.natDegree := by
      have h1 : (C j).natDegree = ∑ ℓ ∈ irredSuppK (C j), multK (C j) ℓ * ℓ.natDegree := by
        conv_lhs => rw [monic_eq_prod_irredSuppK (hCm j)]
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun ℓ hℓ => (monic_of_mem_irredSuppK hℓ).pow _)]
        exact Finset.sum_congr rfl (fun ℓ hℓ => (monic_of_mem_irredSuppK hℓ).natDegree_pow _)
      rw [h1]
      refine Finset.sum_subset (fun ℓ hℓ => mem_irredSuppK_lcmModK_iff.mpr ⟨j, hℓ⟩) (fun ℓ _ hnot => ?_)
      have h0 : multK (C j) ℓ = 0 := Multiset.count_eq_zero.mpr (fun hm => hnot (Multiset.mem_toFinset.mpr hm))
      simp [h0]
    rw [hnat, Nat.cast_sum]
  simp_rw [hCdeg, Finset.sum_neg_distrib]; congr 1
  simp_rw [Finset.sum_mul, Nat.cast_sum]; exact Finset.sum_comm

/-! ## Section 2: Dilated Zero-Remainder 2-Var Selberg Sieve Wrapper & Cofactor-Sum Closure -/

private theorem exp_le_one_add_two_mul_34 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  rw [Real.exp_neg] at h1
  have h2 : Real.exp x ≤ (1 - x)⁻¹ := by have := inv_anti₀ hpos h1; rwa [inv_inv] at this
  exact h2.trans ((inv_le_iff_one_le_mul₀ hpos).mpr (by nlinarith))

/-- **Dilated Zero-Remainder 2-Variable `d`-Form Selberg Upper Bound** (Referee MF-1 wrapper). -/
theorem prob_eventXCDil_and_eventAC_and_sifted_le {n L d Dsieve z jMin : ℕ}
    (hd : 1 ≤ d) (hDpos : 1 ≤ Dsieve) (hjMin1 : 1 ≤ jMin) (hjz : jMin ≤ z)
    (hdz : 2 * d * z ≤ Dsieve)
    (c a : Fin L → K[X]) (F : Fin d → AffineForm2K K) (C : Fin d → K[X])
    (hCm : ∀ j, (C j).Monic) {Dbad : K[X]} (hDbad0 : Dbad ≠ 0)
    (hbudget : 2 * ((lcmModK C).natDegree + 2 * Dsieve) ≤ n)
    (hjMin_gt : 2 * d < qK K ^ jMin)
    (hprim : ∀ P ∈ smoothPrimesK K z, jMin ≤ P.natDegree → ¬ (P ∣ Dbad) →
      ∀ j : Fin d, ¬ (P ∣ (F j).α₁) ∨ ¬ (P ∣ (F j).α₀))
    (hdet : ∀ P ∈ smoothPrimesK K z, jMin ≤ P.natDegree → ¬ (P ∣ Dbad) →
      ∀ a' b' : Fin d, a' ≠ b' → ¬ (P ∣ (F a').det2 (F b'))) :
    let Pset := (smoothPrimesK K z).filter
      (fun P => jMin ≤ P.natDegree ∧ ¬ (P ∣ Dbad) ∧ ¬ (P ∣ lcmModK C))
    probMonicDegK K n (fun G =>
      eventXCDil c a (lcmModK C) G ∧
      eventAC (fun j => (F j).evalPoly) C G ∧
      (∀ P ∈ Pset, ∀ j : Fin d, ¬ (P ∣ (F j).evalPoly G))) ≤
      probMonicDegK K n (fun G => eventXCDil c a (lcmModK C) G ∧ eventAC (fun j => (F j).evalPoly) C G) *
        (2 * (Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
          Real.exp (detMertensSum K d jMin Dbad) *
          cofactorWeight K d jMin (lcmModK C)) := by
  intro Pset
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hq2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  set ν : K[X] → ℝ := twoVarLocalNu F
  have hPset_props : ∀ P ∈ Pset, P.Monic ∧ Irreducible P ∧ jMin ≤ P.natDegree ∧ P.natDegree ≤ z ∧
      ¬ (P ∣ Dbad) ∧ ¬ (P ∣ lcmModK C) := fun P hP => by
    have hf := Finset.mem_filter.mp hP; have hs := mem_smoothPrimesK.mp hf.1
    exact ⟨hs.1, hs.2.2.2, hf.2.1, hs.2.2.1, hf.2.2.1, hf.2.2.2⟩
  have hν_bounds : ∀ P ∈ Pset,
      (d : ℝ) / (qK K : ℝ) ^ P.natDegree - ((d : ℝ) ^ 2) / (2 * ((qK K : ℝ) ^ P.natDegree) ^ 2) ≤ ν P ∧
      ν P ≤ (d : ℝ) / (qK K : ℝ) ^ P.natDegree ∧ 0 < ν P ∧ ν P < 1 / 2 := by
    intro P hP
    obtain ⟨hPm, hPi, hjP, _, hndD, _⟩ := hPset_props P hP
    have hsm : P ∈ smoothPrimesK K z := (Finset.mem_filter.mp hP).1
    obtain ⟨hlo, hhi⟩ := twoVar_dform_local_nu_bounds F hPm hPi (hprim P hsm hjP hndD) (hdet P hsm hjP hndD)
    have h2d_lt : (2 * d : ℝ) < (qK K : ℝ) ^ P.natDegree := by
      exact_mod_cast lt_of_lt_of_le hjMin_gt (Nat.pow_le_pow_right (le_trans (by decide) (two_le_qK (K := K))) hjP)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hqP_pos : (0 : ℝ) < (qK K : ℝ) ^ P.natDegree := by positivity
    have hlt_half : (d : ℝ) / (qK K : ℝ) ^ P.natDegree < 1 / 2 := by rw [div_lt_div_iff₀ hqP_pos (by norm_num)]; linarith
    have hlo_pos : 0 < (d : ℝ) / (qK K : ℝ) ^ P.natDegree - ((d : ℝ) ^ 2) / (2 * ((qK K : ℝ) ^ P.natDegree) ^ 2) := by
      rw [sub_pos, div_lt_div_iff₀ (by positivity) hqP_pos]
      have hm1 : (d : ℝ) * (2 * (d : ℝ)) < (d : ℝ) * (qK K : ℝ) ^ P.natDegree := mul_lt_mul_of_pos_left h2d_lt hd_pos
      nlinarith [hqP_pos]
    exact ⟨hlo, hhi, lt_of_lt_of_le hlo_pos hlo, lt_of_le_of_lt hhi hlt_half⟩
  set U := Pset.powerset.filter (fun S => (∑ P ∈ S, P.natDegree) ≤ Dsieve)
  set g : Finset K[X] → ℝ := fun S => ∏ P ∈ S, ν P
  set hsel : Finset K[X] → ℝ := fun S => ∏ P ∈ S, ((ν P)⁻¹ - 1)
  set J := ∑ E ∈ U, (hsel E)⁻¹
  obtain ⟨hJpos, lam, hlam0, hquad⟩ :=
    genSelberg_optimal_form Pset Dsieve ν (fun P hP => ⟨(hν_bounds P hP).2.2.1, by linarith [(hν_bounds P hP).2.2.2]⟩)
  set M_C := lcmModK C
  have hsel_le : probMonicDegK K n (fun G =>
      eventXCDil c a M_C G ∧ eventAC (fun j => (F j).evalPoly) C G ∧
      (∀ P ∈ Pset, ∀ j : Fin d, ¬ (P ∣ (F j).evalPoly G))) ≤
      probMonicDegK K n (fun G => eventXCDil c a M_C G ∧ eventAC (fun j => (F j).evalPoly) C G) * J⁻¹ := by
    let Zev : Finset K[X] → K[X] → Prop := fun S G => ∀ P ∈ S, ∃ j : Fin d, P ∣ (F j).evalPoly G
    have hZ_union : ∀ S₁ S₂ G, Zev (S₁ ∪ S₂) G ↔ (Zev S₁ G ∧ Zev S₂ G) := fun S₁ S₂ G => by
      dsimp only [Zev]; simp only [Finset.mem_union]
      exact ⟨fun h' => ⟨fun P hP => h' P (Or.inl hP), fun P hP => h' P (Or.inr hP)⟩,
        fun ⟨h1, h2⟩ P hP => hP.elim (h1 P) (h2 P)⟩
    have hZ_prob : ∀ S₁ ∈ U, ∀ S₂ ∈ U,
        probMonicDegK K n (fun G => eventXCDil c a M_C G ∧ eventAC (fun j => (F j).evalPoly) C G ∧ Zev (S₁ ∪ S₂) G) =
        probMonicDegK K n (fun G => eventXCDil c a M_C G ∧ eventAC (fun j => (F j).evalPoly) C G) * g (S₁ ∪ S₂) := by
      intro S₁ hS₁ S₂ hS₂
      set T := S₁ ∪ S₂
      have hTsub : T ⊆ Pset := Finset.union_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1)
      have hTmon : ∀ P ∈ T, P.Monic := fun P hP => (hPset_props P (hTsub hP)).1
      have hTirr : ∀ P ∈ T, Irreducible P := fun P hP => (hPset_props P (hTsub hP)).2.1
      have hTpr : ∀ P ∈ T, Prime P := fun P hP => UniqueFactorizationMonoid.irreducible_iff_prime.mp (hTirr P hP)
      set u := ∏ P ∈ T, P
      have hum : u.Monic := Polynomial.monic_prod_of_monic T _ hTmon
      have hudeg : u.natDegree ≤ 2 * Dsieve := by
        rw [Polynomial.natDegree_prod_of_monic T _ hTmon]
        have h1 := (Finset.mem_filter.mp hS₁).2; have h2 := (Finset.mem_filter.mp hS₂).2
        have hui := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := Polynomial.natDegree)
        have hTsum : (∑ P ∈ T, P.natDegree) = ∑ P ∈ S₁ ∪ S₂, P.natDegree := rfl; omega
      have hcop : IsCoprime M_C u := IsCoprime.prod_right (fun P hP =>
        ((hTirr P hP).coprime_iff_not_dvd.mpr (hPset_props P (hTsub hP)).2.2.2.2.2).symm)
      let QT : K[X] × K[X] → Prop := fun r => ∀ P ∈ T, ∃ j : Fin d, P ∣ (F j).evalPair (r.1 %ₘ P, r.2 %ₘ P)
      have hZmeas : ∀ G : K[X], Zev T G ↔ QT (split0K G %ₘ u, split1K G %ₘ u) := by
        intro G; dsimp only [Zev, QT]
        refine forall₂_congr (fun P hP => exists_congr (fun j => ?_))
        have hPu : P ∣ u := Finset.dvd_prod_of_mem id hP
        have hmodP : ∀ p : K[X], (p %ₘ u) %ₘ P = p %ₘ P := fun p =>
          modByMonic_eq_of_dvd_sub_K (hTmon P hP)
            (dvd_trans hPu (by simpa [neg_sub] using dvd_neg.mpr (dvd_sub_modByMonic_K p u)))
        rw [hmodP, hmodP]
        have hdiff : (F j).evalPoly G - (F j).evalPair (split0K G %ₘ P, split1K G %ₘ P) =
            (F j).α₁ * (split0K G - split0K G %ₘ P) + (F j).α₀ * (split1K G - split1K G %ₘ P) := by
          unfold AffineForm2K.evalPoly AffineForm2K.evalPair; ring
        have hd : P ∣ (F j).evalPoly G - (F j).evalPair (split0K G %ₘ P, split1K G %ₘ P) := by
          rw [hdiff]; exact dvd_add (dvd_mul_of_dvd_right (dvd_sub_modByMonic_K (split0K G) P) _)
            (dvd_mul_of_dvd_right (dvd_sub_modByMonic_K (split1K G) P) _)
        constructor
        · intro h1; rw [show (F j).evalPair (split0K G %ₘ P, split1K G %ₘ P) =
            (F j).evalPoly G - ((F j).evalPoly G - (F j).evalPair (split0K G %ₘ P, split1K G %ₘ P)) by ring]
          exact dvd_sub h1 hd
        · intro h1; rw [show (F j).evalPoly G =
            (F j).evalPair (split0K G %ₘ P, split1K G %ₘ P) + ((F j).evalPoly G - (F j).evalPair (split0K G %ₘ P, split1K G %ₘ P)) by ring]
          exact dvd_add h1 hd
      rw [prob_eventXCDil_and_eventAC_and_coprime_eq c a F C hCm hum hcop (by dsimp only [M_C] at hbudget; omega) (Zev T) QT hZmeas]
      congr 1
      rw [prob_monicDegK_of_modByMonic hum (by dsimp only [M_C] at hbudget; omega) (Zev T) QT hZmeas]
      have hTcop : ∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → IsCoprime P Q := fun P hP Q hQ hne =>
        (hTirr P hP).coprime_iff_not_dvd.mpr (fun hd =>
          hne (monic_prime_dvd_prime_eq (hTmon P hP) (hTmon Q hQ) (hTpr P hP) (hTpr Q hQ) hd))
      exact probModPairK_finset_prod T id hTmon hTcop (fun P r => ∃ j : Fin d, P ∣ (F j).evalPair r)
    set E_sift := (univ : Finset (MonicDegK K n)).filter (fun G =>
      eventXCDil c a M_C G.1 ∧ eventAC (fun j => (F j).evalPoly) C G.1 ∧
      (∀ P ∈ Pset, ∀ j : Fin d, ¬ (P ∣ (F j).evalPoly G.1)))
    have hcard_le : (E_sift.card : ℝ) ≤
        ∑ G : MonicDegK K n,
          (if eventXCDil c a M_C G.1 ∧ eventAC (fun j => (F j).evalPoly) C G.1 then (1 : ℝ) else 0) *
          (∑ S ∈ U, if Zev S G.1 then lam S else 0) ^ 2 := by
      have h1 : (E_sift.card : ℝ) = ∑ _G ∈ E_sift, (1 : ℝ) := by simp
      rw [h1]
      refine (Finset.sum_le_sum (fun G hG => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E_sift)
          (fun _ _ _ => mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)))
      obtain ⟨hX, hA, hns⟩ := (Finset.mem_filter.mp hG).2
      rw [ite_eq_left ⟨hX, hA⟩, one_mul]
      have hsum1 : (∑ S ∈ U, if Zev S G.1 then lam S else 0) = 1 := by
        rw [Finset.sum_eq_single ∅]
        · simp [Zev, hlam0]
        · intro S hS hne; rw [ite_eq_right]; intro hZ
          obtain ⟨P, hPS⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          obtain ⟨j, hPj⟩ := hZ P hPS
          exact hns P ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hPS) j hPj
        · intro hnot; exact absurd (by simp [U]) hnot
      rw [hsum1]; norm_num
    rw [probMonicDegK_eq_div]
    refine (div_le_div_of_nonneg_right hcard_le (by positivity)).trans_eq ?_
    have hexp_sq : (∑ G : MonicDegK K n,
        (if eventXCDil c a M_C G.1 ∧ eventAC (fun j => (F j).evalPoly) C G.1 then (1 : ℝ) else 0) *
        (∑ S ∈ U, if Zev S G.1 then lam S else 0) ^ 2) / (qK K : ℝ) ^ n =
        ∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ *
          probMonicDegK K n (fun G => eventXCDil c a M_C G ∧ eventAC (fun j => (F j).evalPoly) C G ∧ Zev (S₁ ∪ S₂) G) := by
      have hinner : ∀ G : MonicDegK K n,
          (if eventXCDil c a M_C G.1 ∧ eventAC (fun j => (F j).evalPoly) C G.1 then (1 : ℝ) else 0) *
          (∑ S ∈ U, if Zev S G.1 then lam S else 0) ^ 2 =
          ∑ S₁ ∈ U, ∑ S₂ ∈ U,
            if eventXCDil c a M_C G.1 ∧ eventAC (fun j => (F j).evalPoly) C G.1 ∧ Zev (S₁ ∪ S₂) G.1
            then lam S₁ * lam S₂ else 0 := fun G => by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun S₁ _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun S₂ _ => ?_)
        simp only [hZ_union]
        by_cases hX : eventXCDil c a M_C G.1 <;> by_cases hA : eventAC (fun j => (F j).evalPoly) C G.1 <;>
          by_cases h1 : Zev S₁ G.1 <;> by_cases h2 : Zev S₂ G.1 <;> simp [hX, hA, h1, h2]
      simp_rw [hinner]; rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun S₁ _ => ?_)
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun S₂ _ => ?_)
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, probMonicDegK_eq_div]; ring
    rw [hexp_sq]
    have hrew : (∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ *
        probMonicDegK K n (fun G => eventXCDil c a M_C G ∧ eventAC (fun j => (F j).evalPoly) C G ∧ Zev (S₁ ∪ S₂) G)) =
        probMonicDegK K n (fun G => eventXCDil c a M_C G ∧ eventAC (fun j => (F j).evalPoly) C G) *
        ∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * g (S₁ ∪ S₂) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S₂ hS₂ => ?_)
      rw [hZ_prob S₁ hS₁ S₂ hS₂]; ring
    rw [hrew, hquad]
  -- Standard Markov + Mertens lower bound on `J` (identical to `Part32c2`)
  have hmean : (∑ P ∈ Pset, (P.natDegree : ℝ) * ν P) ≤ (Dsieve : ℝ) / 2 := by
    have hPsub : Pset ⊆ (Finset.Icc 1 z).biUnion (monicIrredFinsetK K) := fun P hP => by
      have hm := mem_smoothPrimesK.mp (Finset.mem_filter.mp hP).1
      exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr ⟨hm.2.1, hm.2.2.1⟩,
        mem_monicIrredFinsetK.mpr ⟨hm.1, rfl, hm.2.2.2⟩⟩
    calc ∑ P ∈ Pset, (P.natDegree : ℝ) * ν P
        ≤ ∑ P ∈ Pset, (P.natDegree : ℝ) * ((d : ℝ) / (qK K : ℝ) ^ P.natDegree) :=
          Finset.sum_le_sum (fun P hP => mul_le_mul_of_nonneg_left (hν_bounds P hP).2.1 (Nat.cast_nonneg _))
      _ ≤ ∑ P ∈ (Finset.Icc 1 z).biUnion (monicIrredFinsetK K),
            (P.natDegree : ℝ) * ((d : ℝ) / (qK K : ℝ) ^ P.natDegree) :=
          Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun _ _ _ => by positivity)
      _ = ∑ j ∈ Finset.Icc 1 z, ∑ P ∈ monicIrredFinsetK K j,
            (P.natDegree : ℝ) * ((d : ℝ) / (qK K : ℝ) ^ P.natDegree) := by
          rw [Finset.sum_biUnion]; intro a' _ b' _ hab; rw [Function.onFun, Finset.disjoint_left]; intro P ha hb
          exact hab ((mem_monicIrredFinsetK.mp ha).2.1.symm.trans (mem_monicIrredFinsetK.mp hb).2.1)
      _ ≤ ∑ _j ∈ Finset.Icc 1 z, (d : ℝ) := Finset.sum_le_sum (fun j hj => by
          have hj1 := (Finset.mem_Icc.mp hj).1
          have hcongr : (∑ P ∈ monicIrredFinsetK K j, (P.natDegree : ℝ) * ((d : ℝ) / (qK K : ℝ) ^ P.natDegree)) =
              ((j * Iq K j : ℕ) : ℝ) / (qK K : ℝ) ^ j * (d : ℝ) := by
            rw [Finset.sum_congr rfl (fun P hP => by rw [(mem_monicIrredFinsetK.mp hP).2.1]),
              Finset.sum_const, nsmul_eq_mul]; change (Iq K j : ℝ) * ((j : ℝ) * ((d : ℝ) / (qK K : ℝ) ^ j)) = _; push_cast; ring
          rw [hcongr]
          have hup : ((j * Iq K j : ℕ) : ℝ) / (qK K : ℝ) ^ j ≤ 1 := by
            rw [div_le_one (by positivity)]; exact_mod_cast Iq_upper_bound (K := K) hj1
          nlinarith [show (0 : ℝ) ≤ (d : ℝ) by positivity])
      _ = (z : ℝ) * (d : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ ≤ (Dsieve : ℝ) / 2 := by
          have hR : (2 : ℝ) * (d : ℝ) * (z : ℝ) ≤ (Dsieve : ℝ) := by exact_mod_cast hdz
          linarith
  have hmarkov := genSelberg_markov_J_ge Pset Dsieve ν
    (fun P hP => ⟨(hν_bounds P hP).2.2.1, by linarith [(hν_bounds P hP).2.2.2]⟩) hDpos hmean
  set Pi := ∏ P ∈ Pset, (1 - ν P)⁻¹
  have hPi_pos : 0 < Pi := Finset.prod_pos (fun P hP => inv_pos.mpr (by linarith [(hν_bounds P hP).2.2.2]))
  have hJinv_le : J⁻¹ ≤ 2 / Pi := by rw [inv_eq_one_div, div_le_div_iff₀ hJpos hPi_pos]; linarith
  have hlogPi_ge : Real.log Pi ≥
      (d : ℝ) * Real.log (((z + 1 : ℕ) : ℝ) / (jMin : ℝ)) - 5 * (d : ℝ) -
        detMertensSum K d jMin Dbad - detMertensSum K d jMin M_C := by
    have hlog_ge_sum : ∑ P ∈ Pset, ν P ≤ Real.log Pi := by
      dsimp only [Pi]
      rw [Real.log_prod (fun P hP => (inv_pos.mpr (by linarith [(hν_bounds P hP).2.2.2])).ne')]
      refine Finset.sum_le_sum (fun P hP => ?_)
      rw [Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos (by linarith [(hν_bounds P hP).2.2.2] : 0 < 1 - ν P)]
    set AllP := (Finset.Icc jMin z).biUnion (monicIrredFinsetK K)
    have hAllP_split : ∑ P ∈ AllP, (d : ℝ) / (qK K : ℝ) ^ P.natDegree ≤
        (∑ P ∈ Pset, (d : ℝ) / (qK K : ℝ) ^ P.natDegree) + detMertensSum K d jMin Dbad + detMertensSum K d jMin M_C := by
      have hcov : AllP ⊆ Pset ∪ (irredSuppK Dbad).filter (fun P => jMin ≤ P.natDegree) ∪
          (irredSuppK M_C).filter (fun P => jMin ≤ P.natDegree) := by
        intro P hP; obtain ⟨j, hj, hPj⟩ := Finset.mem_biUnion.mp hP
        obtain ⟨hPm, rfl, hPi⟩ := mem_monicIrredFinsetK.mp hPj; obtain ⟨hjlo, hjhi⟩ := Finset.mem_Icc.mp hj
        by_cases hD : P ∣ Dbad
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨(mem_irredSuppK_iff hDbad0).mpr ⟨hPm, hPi, hD⟩, hjlo⟩))
        · by_cases hM : P ∣ M_C
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨(mem_irredSuppK_iff (lcmModK_monic C).ne_zero).mpr ⟨hPm, hPi, hM⟩, hjlo⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨mem_smoothPrimesK.mpr ⟨hPm, le_trans hjMin1 hjlo, hjhi, hPi⟩, hjlo, hD, hM⟩))
      unfold detMertensSum
      calc _ ≤ ∑ P ∈ Pset ∪ (irredSuppK Dbad).filter (fun P => jMin ≤ P.natDegree) ∪
                (irredSuppK M_C).filter (fun P => jMin ≤ P.natDegree), (d : ℝ) / (qK K : ℝ) ^ P.natDegree :=
              Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
        _ ≤ _ := by
            have h1 := sum_union_le_of_nonneg (s₁ := Pset ∪ (irredSuppK Dbad).filter (fun P => jMin ≤ P.natDegree))
              (s₂ := (irredSuppK M_C).filter (fun P => jMin ≤ P.natDegree))
              (f := fun P => (d : ℝ) / (qK K : ℝ) ^ P.natDegree) (fun _ _ => by positivity)
            have h2 := sum_union_le_of_nonneg (s₁ := Pset)
              (s₂ := (irredSuppK Dbad).filter (fun P => jMin ≤ P.natDegree))
              (f := fun P => (d : ℝ) / (qK K : ℝ) ^ P.natDegree) (fun _ _ => by positivity)
            linarith
    have hAllP_eq : ∑ P ∈ AllP, (d : ℝ) / (qK K : ℝ) ^ P.natDegree =
        (d : ℝ) * ∑ j ∈ Finset.Icc jMin z, (Iq K j : ℝ) / (qK K : ℝ) ^ j := by
      dsimp only [AllP]; rw [Finset.sum_biUnion, Finset.mul_sum]
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_congr rfl (fun P hP => by rw [(mem_monicIrredFinsetK.mp hP).2.1]),
          Finset.sum_const, nsmul_eq_mul]; change (Iq K j : ℝ) * _ = _; ring
      · intro a' _ b' _ hab; rw [Function.onFun, Finset.disjoint_left]; intro P ha hb
        exact hab ((mem_monicIrredFinsetK.mp ha).2.1.symm.trans (mem_monicIrredFinsetK.mp hb).2.1)
    have hquad_tail : ∑ P ∈ Pset, ((d : ℝ) ^ 2) / (2 * ((qK K : ℝ) ^ P.natDegree) ^ 2) ≤ (d : ℝ) := by
      have hPsubAll : Pset ⊆ AllP := fun P hP => by
        obtain ⟨hPm, hPi, hjlo, hjhi, _, _⟩ := hPset_props P hP
        exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr ⟨hjlo, hjhi⟩, mem_monicIrredFinsetK.mpr ⟨hPm, rfl, hPi⟩⟩
      calc _ ≤ ∑ P ∈ AllP, ((d : ℝ) ^ 2) / (2 * ((qK K : ℝ) ^ P.natDegree) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hPsubAll (fun _ _ _ => by positivity)
        _ = ((d : ℝ) ^ 2 / 2) * ∑ j ∈ Finset.Icc jMin z, (Iq K j : ℝ) / ((qK K : ℝ) ^ j) ^ 2 := by
            dsimp only [AllP]; rw [Finset.sum_biUnion, Finset.mul_sum]
            · refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [Finset.sum_congr rfl (fun P hP => by rw [(mem_monicIrredFinsetK.mp hP).2.1]),
                Finset.sum_const, nsmul_eq_mul]; change (Iq K j : ℝ) * _ = _; ring
            · intro a' _ b' _ hab; rw [Function.onFun, Finset.disjoint_left]; intro P ha hb
              exact hab ((mem_monicIrredFinsetK.mp ha).2.1.symm.trans (mem_monicIrredFinsetK.mp hb).2.1)
        _ ≤ ((d : ℝ) ^ 2 / 2) * (2 / ((jMin : ℝ) * (qK K : ℝ) ^ jMin)) :=
            mul_le_mul_of_nonneg_left (sum_Iq_div_qpow_sq_le hjMin1) (by positivity)
        _ ≤ (d : ℝ) := by
            have h2dR : (2 : ℝ) * (d : ℝ) ≤ (qK K : ℝ) ^ jMin := by exact_mod_cast le_of_lt hjMin_gt
            have hj1R : (1 : ℝ) ≤ (jMin : ℝ) := by exact_mod_cast hjMin1
            have hden : (d : ℝ) ≤ (jMin : ℝ) * (qK K : ℝ) ^ jMin := by nlinarith [show (0 : ℝ) < (qK K : ℝ) ^ jMin by positivity]
            rw [show ((d : ℝ) ^ 2 / 2) * (2 / ((jMin : ℝ) * (qK K : ℝ) ^ jMin)) =
              (d : ℝ) * ((d : ℝ) / ((jMin : ℝ) * (qK K : ℝ) ^ jMin)) by ring]
            have hdiv1 : (d : ℝ) / ((jMin : ℝ) * (qK K : ℝ) ^ jMin) ≤ 1 := (div_le_one (by positivity)).mpr hden
            nlinarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
    have hsum_nu : ∑ P ∈ Pset, ((d : ℝ) / (qK K : ℝ) ^ P.natDegree) -
        ∑ P ∈ Pset, ((d : ℝ) ^ 2) / (2 * ((qK K : ℝ) ^ P.natDegree) ^ 2) ≤ ∑ P ∈ Pset, ν P := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum (fun P hP => (hν_bounds P hP).1)
    have hmert := mul_le_mul_of_nonneg_left (sum_Iq_div_qpow_ge (K := K) hjMin1 hjz) (Nat.cast_nonneg d)
    linarith
  have hPi_inv_le : 2 / Pi ≤
      2 * (Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
        Real.exp (detMertensSum K d jMin Dbad) * cofactorWeight K d jMin M_C := by
    have hMC_prod : Real.exp (detMertensSum K d jMin M_C) ≤ cofactorWeight K d jMin M_C := by
      unfold detMertensSum cofactorWeight; rw [Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun P hP => ?_)
      have hjP : jMin ≤ P.natDegree := (Finset.mem_filter.mp hP).2
      have h2d_le : (2 * d : ℝ) ≤ (qK K : ℝ) ^ P.natDegree := by
        exact_mod_cast le_of_lt (lt_of_lt_of_le hjMin_gt (Nat.pow_le_pow_right (le_trans (by decide) (two_le_qK (K := K))) hjP))
      have hx_le : (d : ℝ) / (qK K : ℝ) ^ P.natDegree ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      simpa only [mul_div_assoc] using exp_le_one_add_two_mul_34 (by positivity) hx_le
    have hexp_main : Real.exp (-((d : ℝ) * Real.log (((z + 1 : ℕ) : ℝ) / (jMin : ℝ)) - 5 * (d : ℝ))) =
        (Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d := by
      have hjpos : (0 : ℝ) < (jMin : ℝ) := by exact_mod_cast (by omega : 0 < jMin)
      have hzpos : (0 : ℝ) < ((z + 1 : ℕ) : ℝ) := by positivity
      rw [show -((d : ℝ) * Real.log (((z + 1 : ℕ) : ℝ) / (jMin : ℝ)) - 5 * (d : ℝ)) =
        (d : ℝ) * (5 - Real.log (((z + 1 : ℕ) : ℝ) / (jMin : ℝ))) by ring,
        Real.exp_nat_mul, Real.exp_sub, Real.exp_log (div_pos hzpos hjpos)]
      congr 1; field_simp
    have h1 : Pi⁻¹ ≤ Real.exp (-((d : ℝ) * Real.log (((z + 1 : ℕ) : ℝ) / (jMin : ℝ)) - 5 * (d : ℝ))) *
        Real.exp (detMertensSum K d jMin Dbad) * Real.exp (detMertensSum K d jMin M_C) := by
      rw [← Real.exp_add, ← Real.exp_add, show Pi⁻¹ = Real.exp (-Real.log Pi) by rw [Real.exp_neg, Real.exp_log hPi_pos]]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [hexp_main] at h1; rw [div_eq_mul_inv]
    calc 2 * Pi⁻¹
        ≤ 2 * ((Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
            Real.exp (detMertensSum K d jMin Dbad) * Real.exp (detMertensSum K d jMin M_C)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 2 * ((Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
            Real.exp (detMertensSum K d jMin Dbad) * cofactorWeight K d jMin M_C) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMC_prod (by positivity)) (by norm_num)
      _ = _ := by ring
  have hprob_nn : 0 ≤ probMonicDegK K n (fun G => eventXCDil c a M_C G ∧ eventAC (fun j => (F j).evalPoly) C G) := by
    unfold probMonicDegK; exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg hqpos.le n)
  exact hsel_le.trans (mul_le_mul_of_nonneg_left (hJinv_le.trans hPi_inv_le) hprob_nn)

omit [Fintype K] [CharP K 2] in
private theorem exists_coprime_part_of_monic_34 {A Dbad : K[X]} (hAm : A.Monic) :
    ∃ C : K[X], C.Monic ∧ C ∣ A ∧ C.natDegree ≤ A.natDegree ∧
      IsCoprime C Dbad ∧ (∀ P : K[X], Irreducible P → P ∣ A → ¬ (P ∣ Dbad) → P ∣ C) := by
  set S := (irredSuppK A).filter (fun P => ¬ (P ∣ Dbad))
  set C := ∏ P ∈ S, P ^ multK A P
  have hCm : C.Monic := Polynomial.monic_prod_of_monic S _ (fun P hP => (monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1).pow _)
  have hCA : C ∣ A := by
    conv_rhs => rw [monic_eq_prod_irredSuppK hAm]
    exact Finset.prod_dvd_prod_of_subset S (irredSuppK A) (fun P => P ^ multK A P) (Finset.filter_subset _ _)
  have hcop : IsCoprime C Dbad := IsCoprime.prod_left (fun P hP =>
    ((irreducible_of_mem_irredSuppK (Finset.mem_filter.mp hP).1).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hP).2).pow_left)
  refine ⟨C, hCm, hCA, Polynomial.natDegree_le_of_dvd hCA hAm.ne_zero, hcop, fun P hPi hPA hPnd => ?_⟩
  set P' := monicizeNonzeroK P
  have hP'm : P'.Monic := monicizeNonzeroK_monic P
  have hP'u : Associated P' P := by
    dsimp only [P']; unfold monicizeNonzeroK; rw [ite_eq_right hPi.ne_zero]
    obtain ⟨u, hu⟩ := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPi.ne_zero))
    exact ⟨u, by
      rw [hu]; change Polynomial.C P.leadingCoeff⁻¹ * P * Polynomial.C P.leadingCoeff = P
      rw [mul_comm _ P, mul_assoc, ← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hPi.ne_zero), map_one, mul_one]⟩
  have hP'mem : P' ∈ S := Finset.mem_filter.mpr ⟨(mem_irredSuppK_iff hAm.ne_zero).mpr ⟨hP'm, hP'u.symm.irreducible hPi, dvd_trans hP'u.dvd hPA⟩,
    fun h => hPnd (dvd_trans hP'u.symm.dvd h)⟩
  have hpos : 1 ≤ multK A P' := multK_pos_of_mem_irredSuppK (Finset.mem_filter.mp hP'mem).1
  exact dvd_trans hP'u.symm.dvd (dvd_trans (dvd_pow_self P' (by omega)) (Finset.dvd_prod_of_mem _ hP'mem))

/-- **Dilated Cofactor-Sum Closure (Fixed Shift Assignment `idx`)**. -/
theorem prob_eventSDil_and_all_rough_fixed_idx_le {n' L d Wstar y_min Dsieve z jMin : ℕ}
    (hd : 1 ≤ d) (hDpos : 1 ≤ Dsieve) (hjMin1 : 1 ≤ jMin) (hjz : jMin ≤ z)
    (hdz : 2 * d * z ≤ Dsieve) (hzy : z < y_min)
    (hbudget : 2 * (d * Wstar + 2 * Dsieve) ≤ n')
    (hjMin_gt : 2 * d < qK K ^ jMin)
    (h d_tup c a : Fin L → K[X]) {D r₀ : K[X]} (hDm : D.Monic)
    (hdc : ∀ i, d_tup i * c i = D) (hda : ∀ i, (d_tup i) ^ 2 * a i = r₀ + h i)
    (π : Fin d → K[X]) (idx : Fin d → Fin L)
    (hπi : ∀ j, Irreducible (π j))
    (hdet2_ne : ∀ a' b' : Fin d, a' ≠ b' → axisDet (π a') (π b') ≠ 0)
    (hdet3_ne : ∀ a' b' c' : Fin d, a' ≠ b' → a' ≠ c' → b' ≠ c' →
      ∀ ia ib ic : Fin L, ia ≠ ib → ia ≠ ic → ib ≠ ic →
        axis3x3Det (π a') (π b') (π c') (h ia) (h ib) (h ic) ≠ 0)
    (hDpos_deg : ∀ G : MonicDegK K n', ∀ j : Fin d, axisD (π j) ((c (idx j)) ^ 2 * G.1 + a (idx j)) ≠ 0) :
    probMonicDegK K n' (fun G =>
      eventSDil c a G ∧ ∀ j : Fin d, isRoughEventK Wstar y_min (axisD (π j) ((c (idx j)) ^ 2 * G + a (idx j)))) ≤
      2 * (Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
        Real.exp (detMertensSum K d jMin (D * axisDbad h π)) := by
  set Dbad := D * axisDbad h π
  have hDbad0 : Dbad ≠ 0 := mul_ne_zero hDm.ne_zero (axisDbad_ne_zero h π)
  set F : Fin d → AffineForm2K K := fun j => dilForm2K (π j) (c (idx j)) (a (idx j))
  set Cset := (monicDegLEFinset K Wstar).filter (fun C => IsCoprime C Dbad)
  let Cbox : Finset (Fin d → K[X]) := Fintype.piFinset (fun _ : Fin d => Cset)
  let PsetOf : (Fin d → K[X]) → Finset K[X] := fun C =>
    (smoothPrimesK K z).filter (fun P => jMin ≤ P.natDegree ∧ ¬ (P ∣ Dbad) ∧ ¬ (P ∣ lcmModK C))
  have hcover : (univ : Finset (MonicDegK K n')).filter (fun G =>
      eventSDil c a G.1 ∧ ∀ j : Fin d, isRoughEventK Wstar y_min (axisD (π j) ((c (idx j)) ^ 2 * G.1 + a (idx j)))) ⊆
      Cbox.biUnion (fun C =>
        (univ : Finset (MonicDegK K n')).filter (fun G =>
          eventXCDil c a (lcmModK C) G.1 ∧
          eventAC (fun j => (F j).evalPoly) C G.1 ∧
          (∀ P ∈ PsetOf C, ∀ j : Fin d, ¬ (P ∣ (F j).evalPoly G.1)))) := by
    intro G hG
    obtain ⟨hS, hrough⟩ := (Finset.mem_filter.mp hG).2
    have hCex : ∀ j : Fin d, ∃ Cj ∈ Cset, Cj ∣ (F j).evalPoly G.1 ∧
        ∀ P : K[X], Irreducible P → P.natDegree ≤ z → ¬ (P ∣ Dbad) → P ∣ (F j).evalPoly G.1 → P ∣ Cj := by
      intro j
      obtain ⟨Aj, hAjm, hAjD, hAjdeg, hAjrough⟩ := hrough j
      obtain ⟨Cj, hCjm, hCjA, hCjdeg, hCjcop, hCjpr⟩ := exists_coprime_part_of_monic_34 (Dbad := Dbad) hAjm
      have hev : (F j).evalPoly G.1 = axisD (π j) ((c (idx j)) ^ 2 * G.1 + a (idx j)) :=
        dilForm2K_evalPoly (π j) (c (idx j)) (a (idx j)) G.1
      refine ⟨Cj, Finset.mem_filter.mpr ⟨mem_monicDegLEFinset.mpr ⟨hCjm, hCjdeg.trans hAjdeg⟩, hCjcop⟩,
        hev ▸ dvd_trans hCjA hAjD, fun P hPi hPz hPnd hPD => ?_⟩
      rw [hev] at hPD
      set Dval := axisD (π j) ((c (idx j)) ^ 2 * G.1 + a (idx j))
      have hD0 : Dval ≠ 0 := hDpos_deg G j
      have hAQ : Aj * (Dval /ₘ Aj) = Dval := by
        have h1 := Polynomial.modByMonic_add_div Dval Aj
        rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hAjm).mpr hAjD, zero_add] at h1
      have hQ0 : Dval /ₘ Aj ≠ 0 := fun h0 => hD0 (by rw [← hAQ, h0, mul_zero])
      have hPr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi
      rw [← hAQ] at hPD
      rcases hPr.dvd_or_dvd hPD with hPA | hPQ
      · exact hCjpr P hPi hPA hPnd
      · exfalso
        set P' := monicizeNonzeroK P
        have hP'u : Associated P' P := by
          dsimp only [P']; unfold monicizeNonzeroK; rw [ite_eq_right hPi.ne_zero]
          obtain ⟨u, hu⟩ := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hPi.ne_zero))
          exact ⟨u, by
            rw [hu]; change Polynomial.C P.leadingCoeff⁻¹ * P * Polynomial.C P.leadingCoeff = P
            rw [mul_comm _ P, mul_assoc, ← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hPi.ne_zero), map_one, mul_one]⟩
        have hy := hAjrough P' ((mem_irredSuppK_iff hQ0).mpr ⟨monicizeNonzeroK_monic P, hP'u.symm.irreducible hPi, dvd_trans hP'u.dvd hPQ⟩)
        have hdeg_le : P'.natDegree ≤ P.natDegree := monicizeNonzeroK_natDegree_le P
        omega
    choose C hC using hCex
    refine Finset.mem_biUnion.mpr ⟨C, Fintype.mem_piFinset.mpr (fun j => (hC j).1),
      Finset.mem_filter.mpr ⟨Finset.mem_univ G, eventSDil_imp_eventXCDil c a (lcmModK C) G.1 hS,
        fun j => (hC j).2.1, fun P hP j hPD => ?_⟩⟩
    have hf := Finset.mem_filter.mp hP; have hs := mem_smoothPrimesK.mp hf.1
    have hPCj : P ∣ C j := (hC j).2.2 P hs.2.2.2 hs.2.2.1 hf.2.2.1 hPD
    have hCjm : (C j).Monic := (mem_monicDegLEFinset.mp (Finset.mem_filter.mp (hC j).1).1).1
    exact hf.2.2.2 (dvd_trans hPCj (dvd_lcmModK hCjm))
  have hprob_sum : probMonicDegK K n' (fun G =>
      eventSDil c a G ∧ ∀ j : Fin d, isRoughEventK Wstar y_min (axisD (π j) ((c (idx j)) ^ 2 * G + a (idx j)))) ≤
      ∑ C ∈ Cbox, probMonicDegK K n' (fun G =>
        eventXCDil c a (lcmModK C) G ∧ eventAC (fun j => (F j).evalPoly) C G ∧
        (∀ P ∈ PsetOf C, ∀ j : Fin d, ¬ (P ∣ (F j).evalPoly G))) := by
    rw [probMonicDegK_eq_div]; simp_rw [probMonicDegK_eq_div, div_eq_mul_inv]; rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (pow_nonneg (qK_cast_pos (K := K)).le n'))
    exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hprim : ∀ P ∈ smoothPrimesK K z, jMin ≤ P.natDegree → ¬ (P ∣ Dbad) →
      ∀ j : Fin d, ¬ (P ∣ (F j).α₁) ∨ ¬ (P ∣ (F j).α₀) := by
    intro P hP _ hPnd j
    have hPi := (mem_smoothPrimesK.mp hP).2.2.2
    have hPr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi
    have hPndD : ¬ (P ∣ D) := fun hd' => hPnd (dvd_mul_of_dvd_left hd' _)
    have hPndc : ¬ (P ∣ c (idx j)) := fun hc => hPndD (dvd_trans hc ⟨d_tup (idx j), by rw [mul_comm, hdc (idx j)]⟩)
    by_contra hboth; push Not at hboth
    have h1 : P ∣ split1K (π j) := (hPr.dvd_or_dvd hboth.1).resolve_left hPndc
    have h0 : P ∣ split0K (π j) := (hPr.dvd_or_dvd hboth.2).resolve_left hPndc
    have hsq : P ^ 2 ∣ π j := (irred_sq_dvd_iff_splits hPi).mpr ⟨h0, h1⟩
    exact hPi.not_isUnit ((hπi j).squarefree P (by rwa [← sq]))
  have hdet : ∀ P ∈ smoothPrimesK K z, jMin ≤ P.natDegree → ¬ (P ∣ Dbad) →
      ∀ a' b' : Fin d, a' ≠ b' → ¬ (P ∣ (F a').det2 (F b')) := by
    intro P hP _ hPnd a' b' hab
    have hPr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp (mem_smoothPrimesK.mp hP).2.2.2
    have hPndD : ¬ (P ∣ D) := fun hd' => hPnd (dvd_mul_of_dvd_left hd' _)
    have hPndA : ¬ (P ∣ axisDbad h π) := fun hd' => hPnd (dvd_mul_of_dvd_right hd' _)
    dsimp only [F]; rw [dilForm2K_det2]; intro hdvd
    rcases hPr.dvd_or_dvd hdvd with hcc | hdet'
    · rcases hPr.dvd_or_dvd hcc with hc1 | hc2
      · exact hPndD (dvd_trans hc1 ⟨d_tup (idx a'), by rw [mul_comm, hdc (idx a')]⟩)
      · exact hPndD (dvd_trans hc2 ⟨d_tup (idx b'), by rw [mul_comm, hdc (idx b')]⟩)
    · exact not_dvd_axisDet_of_not_dvd_axisDbad hPndA hab (hdet2_ne a' b' hab) hdet'
  have hterm : ∀ C ∈ Cbox,
      probMonicDegK K n' (fun G =>
        eventXCDil c a (lcmModK C) G ∧ eventAC (fun j => (F j).evalPoly) C G ∧
        (∀ P ∈ PsetOf C, ∀ j : Fin d, ¬ (P ∣ (F j).evalPoly G))) ≤
      (2 * (Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d * Real.exp (detMertensSum K d jMin Dbad)) *
        ∏ j : Fin d, ((qK K : ℝ) ^ (-((C j).natDegree : ℤ)) * cofactorWeight K d jMin (C j)) := by
    intro C hC
    have hCmem : ∀ j : Fin d, C j ∈ Cset := fun j => Fintype.mem_piFinset.mp hC j
    have hCm : ∀ j : Fin d, (C j).Monic := fun j => (mem_monicDegLEFinset.mp (Finset.mem_filter.mp (hCmem j)).1).1
    have hCdeg : ∀ j : Fin d, (C j).natDegree ≤ Wstar := fun j =>
      (mem_monicDegLEFinset.mp (Finset.mem_filter.mp (hCmem j)).1).2
    have hCcop : ∀ j : Fin d, IsCoprime (C j) Dbad := fun j => (Finset.mem_filter.mp (hCmem j)).2
    have hMdeg : (lcmModK C).natDegree ≤ d * Wstar :=
      (natDegree_lcmModK_le_sum hCm).trans ((Finset.sum_le_sum (fun j _ => hCdeg j)).trans_eq (by simp))
    have hcopM : IsCoprime (lcmModK C) Dbad := lcmModK_isCoprime hCcop
    have hndDbad : ∀ ℓ ∈ irredSuppK (lcmModK C), ¬ (ℓ ∣ Dbad) := fun ℓ hℓ hdvd =>
      (prime_of_mem_irredSuppK hℓ).not_isUnit (hcopM.isUnit_of_dvd' ((mem_irredSuppK_iff (lcmModK_monic C).ne_zero).mp hℓ).2.2 hdvd)
    have hsel := prob_eventXCDil_and_eventAC_and_sifted_le (n := n') hd hDpos hjMin1 hjz hdz c a F C hCm
      hDbad0 (by omega) hjMin_gt hprim hdet
    have h3x3 := prob_eventXCDil_and_eventAC_le_inv_prod_3x3 (n := n') h d_tup c a hdc hda π idx C hCm hπi (by omega)
      (fun ℓ hℓ hd' => hndDbad ℓ hℓ (dvd_mul_of_dvd_left hd' _))
      (fun ℓ hℓ a' b' hab => not_dvd_axisDet_of_not_dvd_axisDbad (fun hd' => hndDbad ℓ hℓ (dvd_mul_of_dvd_right hd' _)) hab (hdet2_ne a' b' hab))
      (fun ℓ hℓ a' b' c' hab hac hbc h12 h13 h23 =>
        not_dvd_axis3x3Det_of_not_dvd_axisDbad (fun hd' => hndDbad ℓ hℓ (dvd_mul_of_dvd_right hd' _)) hab hac hbc h12 h13 h23
          (hdet3_ne a' b' c' hab hac hbc (idx a') (idx b') (idx c') h12 h13 h23))
    have hcw : cofactorWeight K d jMin (lcmModK C) ≤ ∏ j : Fin d, cofactorWeight K d jMin (C j) :=
      cofactorWeight_lcmModK_le jMin C
    have hnn_sel : 0 ≤ 2 * (Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d * Real.exp (detMertensSum K d jMin Dbad) := by positivity
    calc _ ≤ (∏ j : Fin d, (qK K : ℝ) ^ (-((C j).natDegree : ℤ))) *
            (2 * (Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
              Real.exp (detMertensSum K d jMin Dbad) * cofactorWeight K d jMin (lcmModK C)) :=
          hsel.trans (mul_le_mul_of_nonneg_right h3x3 (mul_nonneg hnn_sel (cofactorWeight_nonneg d jMin (lcmModK C))))
      _ ≤ (∏ j : Fin d, (qK K : ℝ) ^ (-((C j).natDegree : ℤ))) *
            (2 * (Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
              Real.exp (detMertensSum K d jMin Dbad) * ∏ j : Fin d, cofactorWeight K d jMin (C j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcw hnn_sel)
            (Finset.prod_nonneg (fun _ _ => zpow_nonneg (qK_cast_pos (K := K)).le _))
      _ = _ := by rw [Finset.prod_mul_distrib]; ring
  have hsum_Cbox : (∑ C ∈ Cbox, ∏ j : Fin d, ((qK K : ℝ) ^ (-((C j).natDegree : ℤ)) * cofactorWeight K d jMin (C j))) ≤
      (((Wstar + 1 : ℕ) : ℝ) * Real.exp 2) ^ d := by
    have hfac : (∑ C ∈ Cbox, ∏ j : Fin d, ((qK K : ℝ) ^ (-((C j).natDegree : ℤ)) * cofactorWeight K d jMin (C j))) =
        ∏ _j : Fin d, ∑ C ∈ Cset, (qK K : ℝ) ^ (-(C.natDegree : ℤ)) * cofactorWeight K d jMin C := by
      dsimp only [Cbox]
      exact (Finset.prod_univ_sum (fun _ : Fin d => Cset)
        (fun _ C => (qK K : ℝ) ^ (-(C.natDegree : ℤ)) * cofactorWeight K d jMin C)).symm
    rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine pow_le_pow_left₀ (Finset.sum_nonneg (fun C _ => mul_nonneg (zpow_nonneg (qK_cast_pos (K := K)).le _)
      (cofactorWeight_nonneg d jMin C))) ?_ d
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun C _ _ =>
      mul_nonneg (zpow_nonneg (qK_cast_pos (K := K)).le _) (cofactorWeight_nonneg d jMin C))).trans
      (sum_monicDegLE_cofactorWeight_le hjMin1 hjMin_gt Wstar)
  calc _ ≤ (2 * (Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d * Real.exp (detMertensSum K d jMin Dbad)) *
          ∑ C ∈ Cbox, ∏ j : Fin d, ((qK K : ℝ) ^ (-((C j).natDegree : ℤ)) * cofactorWeight K d jMin (C j)) := by
        rw [Finset.mul_sum]; exact hprob_sum.trans (Finset.sum_le_sum hterm)
    _ ≤ (2 * (Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d * Real.exp (detMertensSum K d jMin Dbad)) *
          (((Wstar + 1 : ℕ) : ℝ) * Real.exp 2) ^ d := mul_le_mul_of_nonneg_left hsum_Cbox (by positivity)
    _ = 2 * (Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
          Real.exp (detMertensSum K d jMin Dbad) := by
        have hexp7 : Real.exp 5 * Real.exp 2 = Real.exp 7 := by rw [← Real.exp_add]; norm_num
        rw [show (2 * (Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d * Real.exp (detMertensSum K d jMin Dbad)) *
            (((Wstar + 1 : ℕ) : ℝ) * Real.exp 2) ^ d =
            2 * ((Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ)) * (((Wstar + 1 : ℕ) : ℝ) * Real.exp 2)) ^ d *
            Real.exp (detMertensSum K d jMin Dbad) by rw [mul_pow]; ring]
        congr 2; congr 1
        rw [show Real.exp 5 * (jMin : ℝ) / ((z + 1 : ℕ) : ℝ) * (((Wstar + 1 : ℕ) : ℝ) * Real.exp 2) =
          (Real.exp 5 * Real.exp 2) * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ) by ring, hexp7]

/-- **Dilated Cofactor-Sum Closure (Full Union Bound over `L^d` Shift Assignments)**. -/
theorem prob_eventSDil_and_all_rough_le {n' L d Wstar y_min Dsieve z jMin : ℕ}
    (hd : 1 ≤ d) (hDpos : 1 ≤ Dsieve) (hjMin1 : 1 ≤ jMin) (hjz : jMin ≤ z)
    (hdz : 2 * d * z ≤ Dsieve) (hzy : z < y_min)
    (hbudget : 2 * (d * Wstar + 2 * Dsieve) ≤ n')
    (hjMin_gt : 2 * d < qK K ^ jMin)
    (h d_tup c a : Fin L → K[X]) {D r₀ : K[X]} (hDm : D.Monic)
    (hdc : ∀ i, d_tup i * c i = D) (hda : ∀ i, (d_tup i) ^ 2 * a i = r₀ + h i)
    (π : Fin d → K[X]) (hπi : ∀ j, Irreducible (π j))
    (hdet2_ne : ∀ a' b' : Fin d, a' ≠ b' → axisDet (π a') (π b') ≠ 0)
    (hdet3_ne : ∀ a' b' c' : Fin d, a' ≠ b' → a' ≠ c' → b' ≠ c' →
      ∀ ia ib ic : Fin L, ia ≠ ib → ia ≠ ic → ib ≠ ic →
        axis3x3Det (π a') (π b') (π c') (h ia) (h ib) (h ic) ≠ 0)
    (hDpos_deg : ∀ G : MonicDegK K n', ∀ j : Fin d, ∀ i : Fin L, axisD (π j) ((c i) ^ 2 * G.1 + a i) ≠ 0) :
    probMonicDegK K n' (fun G =>
      eventSDil c a G ∧ ∀ j : Fin d, ∃ i : Fin L, isRoughEventK Wstar y_min (axisD (π j) ((c i) ^ 2 * G + a i))) ≤
      2 * ((L : ℝ) * Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
        Real.exp (detMertensSum K d jMin (D * axisDbad h π)) := by
  have hcov : (univ : Finset (MonicDegK K n')).filter (fun G =>
      eventSDil c a G.1 ∧ ∀ j : Fin d, ∃ i : Fin L, isRoughEventK Wstar y_min (axisD (π j) ((c i) ^ 2 * G.1 + a i))) ⊆
      (univ : Finset (Fin d → Fin L)).biUnion (fun idx =>
        (univ : Finset (MonicDegK K n')).filter (fun G =>
          eventSDil c a G.1 ∧ ∀ j : Fin d, isRoughEventK Wstar y_min (axisD (π j) ((c (idx j)) ^ 2 * G.1 + a (idx j))))) := by
    intro G hG; obtain ⟨hS, hall⟩ := (Finset.mem_filter.mp hG).2; choose idx hidx using hall
    exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, Finset.mem_filter.mpr ⟨Finset.mem_univ G, hS, hidx⟩⟩
  have hsum : probMonicDegK K n' (fun G =>
      eventSDil c a G ∧ ∀ j : Fin d, ∃ i : Fin L, isRoughEventK Wstar y_min (axisD (π j) ((c i) ^ 2 * G + a i))) ≤
      ∑ idx : Fin d → Fin L, probMonicDegK K n' (fun G =>
        eventSDil c a G ∧ ∀ j : Fin d, isRoughEventK Wstar y_min (axisD (π j) ((c (idx j)) ^ 2 * G + a (idx j)))) := by
    rw [probMonicDegK_eq_div]; simp_rw [probMonicDegK_eq_div, div_eq_mul_inv]; rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (pow_nonneg (qK_cast_pos (K := K)).le n'))
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  calc _ ≤ ∑ _idx : Fin d → Fin L,
          (2 * (Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
            Real.exp (detMertensSum K d jMin (D * axisDbad h π))) :=
        hsum.trans (Finset.sum_le_sum (fun idx _ =>
          prob_eventSDil_and_all_rough_fixed_idx_le hd hDpos hjMin1 hjz hdz hzy hbudget hjMin_gt
            h d_tup c a hDm hdc hda π idx hπi hdet2_ne hdet3_ne (fun G j => hDpos_deg G j (idx j))))
    _ = ((Fintype.card (Fin d → Fin L) : ℕ) : ℝ) *
          (2 * (Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
            Real.exp (detMertensSum K d jMin (D * axisDbad h π))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 2 * ((L : ℝ) * Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
          Real.exp (detMertensSum K d jMin (D * axisDbad h π)) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
        rw [show (L : ℝ) ^ d * (2 * (Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ)) ^ d *
            Real.exp (detMertensSum K d jMin (D * axisDbad h π))) =
            2 * ((L : ℝ) * (Real.exp 7 * (jMin : ℝ) * ((Wstar + 1 : ℕ) : ℝ) / ((z + 1 : ℕ) : ℝ))) ^ d *
            Real.exp (detMertensSum K d jMin (D * axisDbad h π)) by rw [mul_pow]; ring]
        congr 2; congr 1; ring


end SuperPolyChar2.Part34
