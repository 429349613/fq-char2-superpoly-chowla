import Char2Chowla.Part27a3ALocalPhaseAnd3StepFq
import Char2Chowla.Part27b1ACauchySchwarzAndCongrFq
import Char2Chowla.Part27b2ABinPackAndRankinFq

/-!
# Frontier 4A — Part 32a: π-Twisted Frobenius Axis Decomposition & Patched Lemma 2.5 (Bug B3 Fix)

This module builds the algebraic and zero-remainder CRT foundations for Frontier 4A
(arbitrary-polynomial and super-polynomial Chowla collapse over `K[X]`, `char K = 2`,
zero Weil RH):

1. **Char-2 square-divisibility equivalence**: for any irreducible `ℓ ∈ K[X]`,
   `ℓ^2 ∣ (F + h) ↔ ℓ ∣ (split0K F + split0K h) ∧ ℓ ∣ (split1K F + split1K h)`.
2. **π-Twisted Frobenius Axis Decomposition (Lemma 2.3(1–2))**:
   - `axisE π F`, `axisD π F`, `axisDet π₁ π₂`, `axis3x3Det`.
   - Exact Case 1 (`¬ (π ∣ axisD π F)`) and Case 2 (`π ∣ axisD π F`) division-by-`π^2`
     identities for `muK (F + π * W^2)` and strict `π`-periodicity of `1[π ∤ ...]`.
3. **Zero-Remainder CRT & Patched Lemma 2.5 (Bug B3 Exact Fix)**:
   - Exact uniformity of `(split0K F %ₘ M, split1K F %ₘ M)` on `MonicDegK K n` whenever
     `2 * M.natDegree ≤ n` (unified for both even and odd `n`).
   - Finite-modulus squarefree relaxation `eventXC h M_C` (strictly `(F₀, F₁) mod M_C`-measurable),
     exact independence `P(X_C ∧ A_C ∧ Z) = P(X_C ∧ A_C) * P(Z)` for coprime moduli,
     exact CRT product factorization `P(X_C ∧ A_C) = ∏ ℓ, ρ_ℓ(C)`, and both local density
     bounds (2-form Cramer `M_2`-bound and `3×3` + `X_C` exclusion bound `∏ q^(-deg C_j)`).
-/

namespace SuperPolyChar2.Part32a

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (degreeLT F n) := fintypeDegreeLTK F n

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n

/-! ## Section 1: Char-2 Square-Divisibility & π-Axis Frobenius Algebra -/

theorem irred_sq_dvd_frob_iff {ℓ A B : K[X]} (hℓ : Irreducible ℓ) :
    ℓ ^ 2 ∣ (A ^ 2 + Polynomial.X * B ^ 2) ↔ ℓ ∣ A ∧ ℓ ∣ B := by
  have hPr : Prime ℓ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hℓ
  constructor
  · intro hd
    obtain ⟨Q, hQ⟩ := hd
    have hder : (A ^ 2 + Polynomial.X * B ^ 2).derivative = B ^ 2 := by
      have h1 := derivative_eq_split1K_sq (A ^ 2 + Polynomial.X * B ^ 2)
      rwa [split1K_frob] at h1
    have hder2 : (ℓ ^ 2 * Q).derivative = ℓ ^ 2 * Q.derivative := by
      rw [Polynomial.derivative_mul, sq ℓ, Polynomial.derivative_mul,
        mul_comm ℓ.derivative ℓ, add_self_polyK, zero_mul, zero_add]
    have hBsq : ℓ ^ 2 ∣ B ^ 2 := by
      refine ⟨Q.derivative, ?_⟩
      rw [← hder, hQ, hder2]
    have hℓB : ℓ ∣ B := hPr.dvd_of_dvd_pow (dvd_trans ⟨ℓ, sq ℓ⟩ hBsq)
    have hAsq : ℓ ^ 2 ∣ A ^ 2 := by
      have hXB : ℓ ^ 2 ∣ Polynomial.X * B ^ 2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hℓB 2) _
      have heq : A ^ 2 = (A ^ 2 + Polynomial.X * B ^ 2) - Polynomial.X * B ^ 2 := by ring
      rw [heq]; exact dvd_sub ⟨Q, hQ⟩ hXB
    have hℓA : ℓ ∣ A := hPr.dvd_of_dvd_pow (dvd_trans ⟨ℓ, sq ℓ⟩ hAsq)
    exact ⟨hℓA, hℓB⟩
  · rintro ⟨hA, hB⟩
    exact dvd_add (pow_dvd_pow_of_dvd hA 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hB 2) _)

theorem irred_sq_dvd_iff_splits {ℓ F : K[X]} (hℓ : Irreducible ℓ) :
    ℓ ^ 2 ∣ F ↔ ℓ ∣ split0K F ∧ ℓ ∣ split1K F := by
  conv_lhs => rw [frobenius_split_exists_K F]
  exact irred_sq_dvd_frob_iff hℓ

theorem irred_sq_dvd_add_iff {ℓ F h : K[X]} (hℓ : Irreducible ℓ) :
    ℓ ^ 2 ∣ (F + h) ↔ ℓ ∣ (split0K F + split0K h) ∧ ℓ ∣ (split1K F + split1K h) := by
  rw [irred_sq_dvd_iff_splits hℓ, split0K_add, split1K_add]

noncomputable def axisE (π F : K[X]) : K[X] := split0K (π * F)

noncomputable def axisD (π F : K[X]) : K[X] := split1K (π * F)

noncomputable def axisDet (π₁ π₂ : K[X]) : K[X] :=
  split0K π₁ * split1K π₂ + split1K π₁ * split0K π₂

noncomputable def axis3x3Det (π₁ π₂ π₃ h₁ h₂ h₃ : K[X]) : K[X] :=
  axisDet π₁ π₂ * axisD π₃ (h₃ + h₁) + axisDet π₁ π₃ * axisD π₂ (h₂ + h₁)

theorem axis_frob_identity (π F : K[X]) :
    π * F = (axisE π F) ^ 2 + Polynomial.X * (axisD π F) ^ 2 :=
  frobenius_split_exists_K (π * F)

theorem axis_mul_split (π F : K[X]) :
    π * F = (split0K π * split0K F + Polynomial.X * split1K π * split1K F) ^ 2 +
      Polynomial.X * (split0K π * split1K F + split1K π * split0K F) ^ 2 := by
  conv_lhs => rw [frobenius_split_exists_K π, frobenius_split_exists_K F]
  rw [CharTwo.add_sq, CharTwo.add_sq]
  ring

theorem axisE_eq (π F : K[X]) :
    axisE π F = split0K π * split0K F + Polynomial.X * split1K π * split1K F := by
  unfold axisE; rw [axis_mul_split π F, split0K_frob]

theorem axisD_eq (π F : K[X]) :
    axisD π F = split0K π * split1K F + split1K π * split0K F := by
  unfold axisD; rw [axis_mul_split π F, split1K_frob]

theorem axisE_add (π F G : K[X]) : axisE π (F + G) = axisE π F + axisE π G := by
  unfold axisE; rw [mul_add, split0K_add]

theorem axisD_add (π F G : K[X]) : axisD π (F + G) = axisD π F + axisD π G := by
  unfold axisD; rw [mul_add, split1K_add]

theorem axisD_add_pi_mul_sq (π F W : K[X]) :
    axisD π (F + π * W ^ 2) = axisD π F := by
  rw [axisD_add]; unfold axisD
  have hsq : π * (π * W ^ 2) = (π * W) ^ 2 + Polynomial.X * 0 ^ 2 := by ring
  rw [hsq, split1K_frob, add_zero]

theorem axisE_add_pi_mul_sq (π F W : K[X]) :
    axisE π (F + π * W ^ 2) = axisE π F + π * W := by
  rw [axisE_add]; unfold axisE
  have hsq : π * (π * W ^ 2) = (π * W) ^ 2 + Polynomial.X * 0 ^ 2 := by ring
  rw [hsq, split0K_frob]

theorem axisD_add_other_pi_mul_sq (π π' F W : K[X]) :
    axisD π (F + π' * W ^ 2) = axisD π F + axisDet π π' * W := by
  rw [axisD_add]; unfold axisD axisDet
  have hmul : π * (π' * W ^ 2) =
      ((split0K π * split0K π' + Polynomial.X * split1K π * split1K π') * W) ^ 2 +
      Polynomial.X * ((split0K π * split1K π' + split1K π * split0K π') * W) ^ 2 := by
    have h1 := axis_mul_split π π'
    calc π * (π' * W ^ 2) = (π * π') * W ^ 2 := by ring
      _ = ((split0K π * split0K π' + Polynomial.X * split1K π * split1K π') ^ 2 +
            Polynomial.X * (split0K π * split1K π' + split1K π * split0K π') ^ 2) * W ^ 2 := by
          rw [← h1]
      _ = _ := by ring
  rw [hmul, split1K_frob]

theorem axisDet_symm (π₁ π₂ : K[X]) : axisDet π₁ π₂ = axisDet π₂ π₁ := by
  unfold axisDet; ring

theorem axisDet_self (π : K[X]) : axisDet π π = 0 := by
  unfold axisDet
  rw [mul_comm (split1K π) (split0K π), add_self_polyK]

theorem axisDet_ne_zero_of_monic_irred_ne {π₁ π₂ : K[X]}
    (hm1 : π₁.Monic) (hi1 : Irreducible π₁) (hm2 : π₂.Monic) (hi2 : Irreducible π₂)
    (hne : π₁ ≠ π₂) : axisDet π₁ π₂ ≠ 0 := by
  intro h0
  have hsqf1 : Squarefree π₁ := hi1.squarefree
  have hcop1 : IsCoprime (split0K π₁) (split1K π₁) := by
    have hsp := frobenius_split_exists_K π₁
    exact (frobenius_split_squarefree_iff_isCoprime_K (split0K π₁) (split1K π₁)).mp (hsp ▸ hsqf1)
  have heq : split0K π₁ * split1K π₂ = split1K π₁ * split0K π₂ :=
    add_eq_zero_iff_eq_polyK.mp h0
  have hd0 : split0K π₁ ∣ split0K π₂ :=
    hcop1.dvd_of_dvd_mul_left ⟨split1K π₂, heq.symm⟩
  obtain ⟨Q, hQ0⟩ := hd0
  have hQ1 : split1K π₂ = split1K π₁ * Q := by
    by_cases h01 : split0K π₁ = 0
    · rw [h01] at hcop1
      have hπ1 : π₁ = Polynomial.X * (split1K π₁) ^ 2 := by
        conv_lhs => rw [frobenius_split_exists_K π₁]
        rw [h01]; ring
      have hX1 : Polynomial.X ∣ π₁ := ⟨(split1K π₁) ^ 2, hπ1⟩
      have hPr1 : Prime π₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hi1
      have hPrX : Prime (Polynomial.X : K[X]) :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mp Polynomial.irreducible_X
      have hπ1X : π₁ = Polynomial.X :=
        (monic_prime_dvd_prime_eq Polynomial.monic_X hm1 hPrX hPr1 hX1).symm
      rw [h01, zero_mul] at hQ0
      have hπ2 : π₂ = Polynomial.X * (split1K π₂) ^ 2 := by
        conv_lhs => rw [frobenius_split_exists_K π₂]
        rw [hQ0]; ring
      have hX2 : Polynomial.X ∣ π₂ := ⟨(split1K π₂) ^ 2, hπ2⟩
      have hPr2 : Prime π₂ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hi2
      have hπ2X : π₂ = Polynomial.X :=
        (monic_prime_dvd_prime_eq Polynomial.monic_X hm2 hPrX hPr2 hX2).symm
      exact absurd (hπ1X.trans hπ2X.symm) hne
    · apply mul_left_cancel₀ h01
      calc split0K π₁ * split1K π₂ = split1K π₁ * split0K π₂ := heq
        _ = split1K π₁ * (split0K π₁ * Q) := by rw [hQ0]
        _ = split0K π₁ * (split1K π₁ * Q) := by ring
  have hdvd : π₁ ∣ π₂ := by
    refine ⟨Q ^ 2, ?_⟩
    conv_lhs => rw [frobenius_split_exists_K π₂]
    conv_rhs => rw [frobenius_split_exists_K π₁]
    rw [hQ0, hQ1]; ring
  have hPr1 : Prime π₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hi1
  have hPr2 : Prime π₂ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hi2
  exact hne (monic_prime_dvd_prime_eq hm1 hm2 hPr1 hPr2 hdvd)

theorem axisPlucker_zero (π₁ π₂ π₃ G : K[X]) :
    axisDet π₂ π₃ * axisD π₁ G + axisDet π₁ π₃ * axisD π₂ G + axisDet π₁ π₂ * axisD π₃ G = 0 := by
  unfold axisDet; simp only [axisD_eq]
  have hchar : (2 : K[X]) = 0 := two_eq_zero_polyK
  calc (split0K π₂ * split1K π₃ + split1K π₂ * split0K π₃) * (split0K π₁ * split1K G + split1K π₁ * split0K G) +
        (split0K π₁ * split1K π₃ + split1K π₁ * split0K π₃) * (split0K π₂ * split1K G + split1K π₂ * split0K G) +
        (split0K π₁ * split1K π₂ + split1K π₁ * split0K π₂) * (split0K π₃ * split1K G + split1K π₃ * split0K G)
      = (2 : K[X]) * (split0K π₁ * split0K π₂ * split1K π₃ * split1K G +
          split0K π₁ * split1K π₂ * split0K π₃ * split1K G +
          split1K π₁ * split0K π₂ * split0K π₃ * split1K G +
          split1K π₁ * split1K π₂ * split0K π₃ * split0K G +
          split1K π₁ * split0K π₂ * split1K π₃ * split0K G +
          split0K π₁ * split1K π₂ * split1K π₃ * split0K G) := by ring
    _ = 0 := by rw [hchar, zero_mul]

theorem axis3x3Det_eq_linear_comb (π₁ π₂ π₃ F h₁ h₂ h₃ : K[X]) :
    axis3x3Det π₁ π₂ π₃ h₁ h₂ h₃ =
      axisDet π₂ π₃ * axisD π₁ (F + h₁) +
      axisDet π₁ π₃ * axisD π₂ (F + h₂) +
      axisDet π₁ π₂ * axisD π₃ (F + h₃) := by
  have hp := axisPlucker_zero π₁ π₂ π₃ (F + h₁)
  have hh2 : F + h₂ = (F + h₁) + (h₂ + h₁) := by
    calc F + h₂ = F + h₂ + (h₁ + h₁) := by rw [add_self_polyK, add_zero]
      _ = _ := by ring
  have hh3 : F + h₃ = (F + h₁) + (h₃ + h₁) := by
    calc F + h₃ = F + h₃ + (h₁ + h₁) := by rw [add_self_polyK, add_zero]
      _ = _ := by ring
  rw [hh2, hh3, axisD_add π₂, axisD_add π₃]
  unfold axis3x3Det
  linear_combination -hp

theorem axisD_monic_and_deg_of_odd_prod {π F : K[X]} {M : ℕ}
    (hπm : π.Monic) (hFm : F.Monic) (hdeg : (π * F).natDegree = 2 * M + 1) :
    (axisD π F).Monic ∧ (axisD π F).natDegree = M ∧ (axisE π F).natDegree ≤ M := by
  let P : MonicDegK K (2 * M + 1) := ⟨π * F, hπm.mul hFm, hdeg⟩
  let hsp := frobSplitEquivOddK (K := K) M P
  refine ⟨hsp.2.2.1, hsp.2.2.2, ?_⟩
  by_cases h0 : axisE π F = 0
  · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le M
  · have hlt : (axisE π F).natDegree < M + 1 := natDegree_lt_of_mem_degreeLTK hsp.1.2 h0
    omega

theorem axisD_monic_and_deg_even {π F : K[X]} {m s₀ : ℕ}
    (hπm : π.Monic) (hπd : π.natDegree = 2 * s₀ + 1)
    (hFm : F.Monic) (hFd : F.natDegree = 2 * m) :
    (axisD π F).Monic ∧ (axisD π F).natDegree = m + s₀ ∧ (axisE π F).natDegree ≤ m + s₀ := by
  apply axisD_monic_and_deg_of_odd_prod hπm hFm
  rw [Polynomial.natDegree_mul hπm.ne_zero hFm.ne_zero, hπd, hFd]; ring

theorem axisD_monic_and_deg_odd {π F : K[X]} {m s₀ : ℕ}
    (hπm : π.Monic) (hπd : π.natDegree = 2 * s₀)
    (hFm : F.Monic) (hFd : F.natDegree = 2 * m + 1) :
    (axisD π F).Monic ∧ (axisD π F).natDegree = m + s₀ ∧ (axisE π F).natDegree ≤ m + s₀ := by
  apply axisD_monic_and_deg_of_odd_prod hπm hFm
  rw [Polynomial.natDegree_mul hπm.ne_zero hFm.ne_zero, hπd, hFd]; ring

/-! ### Lemma 2.3(1–2): Case 1 (`π ∤ D`) and Case 2 (`π ∣ D`) Division-by-`π²` Reduction -/

theorem muK_axis_case1 {π F : K[X]} (hπ : Irreducible π) (hnd : ¬ (π ∣ axisD π F)) (W : K[X]) :
    muK (F + π * W ^ 2) =
      -muK ((axisE π F + π * W) ^ 2 + Polynomial.X * (axisD π F) ^ 2) := by
  have hid : π * (F + π * W ^ 2) =
      (axisE π F + π * W) ^ 2 + Polynomial.X * (axisD π F) ^ 2 := by
    rw [← axisE_add_pi_mul_sq π F W, ← axisD_add_pi_mul_sq π F W]
    exact axis_frob_identity π (F + π * W ^ 2)
  have hndF : ¬ (π ∣ F + π * W ^ 2) := by
    intro hd
    have hsq : π ^ 2 ∣ π * (F + π * W ^ 2) := by
      obtain ⟨Q, hQ⟩ := hd; exact ⟨Q, by rw [hQ]; ring⟩
    rw [hid] at hsq
    exact hnd ((irred_sq_dvd_frob_iff hπ).mp hsq).2
  have hcop : IsCoprime π (F + π * W ^ 2) := hπ.coprime_iff_not_dvd.mpr hndF
  rw [← hid, muK_mul_coprime hcop, muK_irreducible hπ]
  ring

theorem axis_case2_dvd_E {π F : K[X]} (hπ : Irreducible π) (hd : π ∣ axisD π F) :
    π ∣ axisE π F := by
  have hPr : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
  have hid := axis_frob_identity π F
  have h1 : π ∣ (axisE π F) ^ 2 + Polynomial.X * (axisD π F) ^ 2 := ⟨F, hid.symm⟩
  have h2 : π ∣ Polynomial.X * (axisD π F) ^ 2 :=
    dvd_mul_of_dvd_right (dvd_trans hd ⟨axisD π F, sq _⟩) _
  have h3 : π ∣ (axisE π F) ^ 2 := by
    have heq : (axisE π F) ^ 2 = ((axisE π F) ^ 2 + Polynomial.X * (axisD π F) ^ 2) -
        Polynomial.X * (axisD π F) ^ 2 := by ring
    rw [heq]; exact dvd_sub h1 h2
  exact hPr.dvd_of_dvd_pow h3

theorem axis_case2_factor {π F : K[X]} (hπm : π.Monic) (hπ : Irreducible π)
    (hd : π ∣ axisD π F) (W : K[X]) :
    F + π * W ^ 2 =
      π * ((axisE π F /ₘ π + W) ^ 2 + Polynomial.X * (axisD π F /ₘ π) ^ 2) := by
  have hE : π * (axisE π F /ₘ π) = axisE π F := by
    have h1 := Polynomial.modByMonic_add_div (axisE π F) π
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hπm).mpr (axis_case2_dvd_E hπ hd), zero_add] at h1
    exact h1
  have hD : π * (axisD π F /ₘ π) = axisD π F := by
    have h1 := Polynomial.modByMonic_add_div (axisD π F) π
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hπm).mpr hd, zero_add] at h1
    exact h1
  apply mul_left_cancel₀ hπm.ne_zero
  calc π * (F + π * W ^ 2)
      = (axisE π F + π * W) ^ 2 + Polynomial.X * (axisD π F) ^ 2 := by
          rw [← axisE_add_pi_mul_sq π F W, ← axisD_add_pi_mul_sq π F W]
          exact axis_frob_identity π (F + π * W ^ 2)
    _ = (π * (axisE π F /ₘ π) + π * W) ^ 2 + Polynomial.X * (π * (axisD π F /ₘ π)) ^ 2 := by
          rw [hE, hD]
    _ = π * (π * ((axisE π F /ₘ π + W) ^ 2 + Polynomial.X * (axisD π F /ₘ π) ^ 2)) := by ring

noncomputable def case2IndicatorK (π Etilde Dtilde W : K[X]) : ℤ :=
  if π ∣ ((Etilde + W) ^ 2 + Polynomial.X * Dtilde ^ 2) then 0 else 1

omit [Fintype K] [CharP K 2] in
theorem abs_case2IndicatorK_le_one (π Etilde Dtilde W : K[X]) :
    |case2IndicatorK π Etilde Dtilde W| ≤ 1 := by
  unfold case2IndicatorK; split_ifs <;> decide

theorem muK_axis_case2 {π F : K[X]} (hπm : π.Monic) (hπ : Irreducible π)
    (hd : π ∣ axisD π F) (W : K[X]) :
    muK (F + π * W ^ 2) =
      -case2IndicatorK π (axisE π F /ₘ π) (axisD π F /ₘ π) W *
        muK ((axisE π F /ₘ π + W) ^ 2 + Polynomial.X * (axisD π F /ₘ π) ^ 2) := by
  rw [axis_case2_factor hπm hπ hd W]
  set G := (axisE π F /ₘ π + W) ^ 2 + Polynomial.X * (axisD π F /ₘ π) ^ 2
  unfold case2IndicatorK
  by_cases hG : π ∣ G
  · rw [ite_eq_left hG, neg_zero, zero_mul]
    apply muK_of_not_squarefree
    intro hsqf
    obtain ⟨Q, hQ⟩ := hG
    have hsq : π * π ∣ π * G := ⟨Q, by rw [hQ]; ring⟩
    exact hπ.not_isUnit (hsqf π hsq)
  · rw [ite_eq_right hG]
    have hcop : IsCoprime π G := hπ.coprime_iff_not_dvd.mpr hG
    rw [muK_mul_coprime hcop, muK_irreducible hπ]

omit [Fintype K] [CharP K 2] in
theorem case2IndicatorK_periodic (π Etilde Dtilde W t : K[X]) :
    case2IndicatorK π Etilde Dtilde (W + π * t) = case2IndicatorK π Etilde Dtilde W := by
  unfold case2IndicatorK
  have hiff : (π ∣ (Etilde + (W + π * t)) ^ 2 + Polynomial.X * Dtilde ^ 2) ↔
      (π ∣ (Etilde + W) ^ 2 + Polynomial.X * Dtilde ^ 2) := by
    have hdiff : ((Etilde + (W + π * t)) ^ 2 + Polynomial.X * Dtilde ^ 2) -
        ((Etilde + W) ^ 2 + Polynomial.X * Dtilde ^ 2) =
        π * (π * t ^ 2 + 2 * (Etilde + W) * t) := by ring
    constructor
    · intro h
      have heq : (Etilde + W) ^ 2 + Polynomial.X * Dtilde ^ 2 =
          ((Etilde + (W + π * t)) ^ 2 + Polynomial.X * Dtilde ^ 2) -
          π * (π * t ^ 2 + 2 * (Etilde + W) * t) := by linear_combination -hdiff
      rw [heq]; exact dvd_sub h (dvd_mul_right π _)
    · intro h
      have heq : (Etilde + (W + π * t)) ^ 2 + Polynomial.X * Dtilde ^ 2 =
          ((Etilde + W) ^ 2 + Polynomial.X * Dtilde ^ 2) +
          π * (π * t ^ 2 + 2 * (Etilde + W) * t) := by linear_combination hdiff
      rw [heq]; exact dvd_add h (dvd_mul_right π _)
  simp only [hiff]

omit [Fintype K] in
theorem case2IndicatorK_frobNorm_inv (π Etilde Dtilde : K[X])
    (x : K[X] × K[X]) (t₁ t₂ : K[X]) :
    case2IndicatorK π Etilde Dtilde (frobNormMapK (x.1 + π * t₁, x.2 + π * t₂)) =
      case2IndicatorK π Etilde Dtilde (frobNormMapK x) := by
  have heq : frobNormMapK (x.1 + π * t₁, x.2 + π * t₂) =
      frobNormMapK x + π * (π * (t₁ ^ 2 + Polynomial.X * t₂ ^ 2)) := by
    have h1 : (x.1 + π * t₁, x.2 + π * t₂) = x + (π * t₁, π * t₂) := rfl
    rw [h1, frobNormMapK_add]; unfold frobNormMapK; ring
  rw [heq, case2IndicatorK_periodic]

/-! ## Section 2: `lcmModK` and Exact Uniformity of `(split0K F %ₘ M, split1K F %ₘ M)` -/

noncomputable def lcmModK {d : ℕ} (C : Fin d → K[X]) : K[X] :=
  ∏ P ∈ univ.biUnion (fun j : Fin d => irredSuppK (C j)),
    P ^ (univ.sup (fun j : Fin d => multK (C j) P))

omit [Fintype K] [CharP K 2] in
theorem lcmModK_monic {d : ℕ} (C : Fin d → K[X]) : (lcmModK C).Monic := by
  unfold lcmModK
  refine Polynomial.monic_prod_of_monic _ _ (fun P hP => ?_)
  obtain ⟨j, _, hPj⟩ := Finset.mem_biUnion.mp hP
  exact (monic_of_mem_irredSuppK hPj).pow _

omit [Fintype K] [CharP K 2] in
theorem dvd_lcmModK {d : ℕ} {C : Fin d → K[X]} {j : Fin d} (hCm : (C j).Monic) :
    C j ∣ lcmModK C := by
  have hCeq : C j = ∏ P ∈ irredSuppK (C j), P ^ multK (C j) P :=
    monic_eq_prod_irredSuppK hCm
  rw [hCeq]; unfold lcmModK
  have hsub : irredSuppK (C j) ⊆ univ.biUnion (fun i : Fin d => irredSuppK (C i)) :=
    Finset.subset_biUnion_of_mem (fun i : Fin d => irredSuppK (C i)) (mem_univ j)
  calc (∏ P ∈ irredSuppK (C j), P ^ multK (C j) P)
      ∣ ∏ P ∈ irredSuppK (C j), P ^ (univ.sup (fun i : Fin d => multK (C i) P)) := by
        refine Finset.prod_dvd_prod_of_dvd _ _ (fun P _ => ?_)
        exact pow_dvd_pow P (Finset.le_sup (f := fun i : Fin d => multK (C i) P) (mem_univ j))
    _ ∣ ∏ P ∈ univ.biUnion (fun i : Fin d => irredSuppK (C i)),
          P ^ (univ.sup (fun i : Fin d => multK (C i) P)) :=
        Finset.prod_dvd_prod_of_subset _ _ _ hsub

omit [Fintype K] [CharP K 2] in
theorem mem_irredSuppK_lcmModK_iff {d : ℕ} {C : Fin d → K[X]} {P : K[X]} :
    P ∈ irredSuppK (lcmModK C) ↔ ∃ j : Fin d, P ∈ irredSuppK (C j) := by
  set S := univ.biUnion (fun i : Fin d => irredSuppK (C i))
  have hP_supp : ∀ Q ∈ S, Q.Monic ∧ Prime Q ∧ 1 ≤ univ.sup (fun i : Fin d => multK (C i) Q) := by
    intro Q hQ
    obtain ⟨j, _, hQj⟩ := Finset.mem_biUnion.mp hQ
    exact ⟨monic_of_mem_irredSuppK hQj, prime_of_mem_irredSuppK hQj,
      le_trans (multK_pos_of_mem_irredSuppK hQj)
        (Finset.le_sup (f := fun i : Fin d => multK (C i) Q) (mem_univ j))⟩
  rw [mem_irredSuppK_iff (lcmModK_monic C).ne_zero]
  constructor
  · rintro ⟨hPm, hIrr, hPdvd⟩
    have hPr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
    unfold lcmModK at hPdvd
    obtain ⟨Q, hQS, hPQ⟩ := hPr.exists_mem_finset_dvd hPdvd
    have hPQ1 : P ∣ Q := hPr.dvd_of_dvd_pow hPQ
    obtain ⟨hQm, hQpr, _⟩ := hP_supp Q hQS
    have heq : P = Q := monic_prime_dvd_prime_eq hPm hQm hPr hQpr hPQ1
    subst heq
    obtain ⟨j, _, hPj⟩ := Finset.mem_biUnion.mp hQS
    exact ⟨j, hPj⟩
  · rintro ⟨j, hPj⟩
    have hPS : P ∈ S := Finset.mem_biUnion.mpr ⟨j, mem_univ j, hPj⟩
    obtain ⟨hPm, hPr, hsup⟩ := hP_supp P hPS
    refine ⟨hPm, hPr.irreducible, ?_⟩
    unfold lcmModK
    have hPpow : P ∣ P ^ (univ.sup (fun i : Fin d => multK (C i) P)) :=
      dvd_pow_self P (by omega)
    exact dvd_trans hPpow (Finset.dvd_prod_of_mem _ hPS)

omit [Fintype K] [CharP K 2] in
theorem multK_lcmModK {d : ℕ} {C : Fin d → K[X]} {P : K[X]} (hPm : P.Monic) (hPr : Prime P) :
    multK (lcmModK C) P = univ.sup (fun j : Fin d => multK (C j) P) := by
  set S := univ.biUnion (fun i : Fin d => irredSuppK (C i))
  set e := univ.sup (fun i : Fin d => multK (C i) P)
  by_cases hPS : P ∈ S
  · apply le_antisymm
    · by_contra hgt; push Not at hgt
      have hdvd : P ^ (e + 1) ∣ lcmModK C :=
        (pow_dvd_iff_multK_le hPm hPr (lcmModK_monic C).ne_zero (e + 1)).mpr hgt
      have hsplit : lcmModK C = P ^ e * ∏ Q ∈ S.erase P,
          Q ^ (univ.sup (fun i : Fin d => multK (C i) Q)) := by
        unfold lcmModK; exact (Finset.mul_prod_erase S _ hPS).symm
      rw [hsplit, pow_succ] at hdvd
      have hdvd1 : P ∣ ∏ Q ∈ S.erase P, Q ^ (univ.sup (fun i : Fin d => multK (C i) Q)) :=
        (mul_dvd_mul_iff_left (pow_ne_zero e hPm.ne_zero)).mp hdvd
      obtain ⟨Q, hQ, hPQ⟩ := hPr.exists_mem_finset_dvd hdvd1
      have hPQ1 : P ∣ Q := hPr.dvd_of_dvd_pow hPQ
      have hQS : Q ∈ S := Finset.mem_of_mem_erase hQ
      obtain ⟨j, _, hQj⟩ := Finset.mem_biUnion.mp hQS
      exact (Finset.ne_of_mem_erase hQ)
        (monic_prime_dvd_prime_eq hPm (monic_of_mem_irredSuppK hQj) hPr
          (prime_of_mem_irredSuppK hQj) hPQ1).symm
    · refine (pow_dvd_iff_multK_le hPm hPr (lcmModK_monic C).ne_zero e).mp ?_
      unfold lcmModK
      exact Finset.dvd_prod_of_mem (fun Q => Q ^ (univ.sup (fun i : Fin d => multK (C i) Q))) hPS
  · have he0 : e = 0 := by
      apply Nat.le_zero.mp
      refine Finset.sup_le (fun j _ => ?_)
      by_contra hpos; push Not at hpos
      have hPj : P ∈ irredSuppK (C j) := by
        unfold multK at hpos
        exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
      exact hPS (Finset.mem_biUnion.mpr ⟨j, mem_univ j, hPj⟩)
    rw [he0]
    by_contra hne
    have hPmem : P ∈ irredSuppK (lcmModK C) := by
      unfold multK at hne
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hne))
    obtain ⟨j, hPj⟩ := mem_irredSuppK_lcmModK_iff.mp hPmem
    exact hPS (Finset.mem_biUnion.mpr ⟨j, mem_univ j, hPj⟩)

omit [Fintype K] [CharP K 2] in
theorem natDegree_lcmModK_le_sum {d : ℕ} {C : Fin d → K[X]} (hCm : ∀ j, (C j).Monic) :
    (lcmModK C).natDegree ≤ ∑ j : Fin d, (C j).natDegree := by
  have hdvd : lcmModK C ∣ ∏ j : Fin d, C j := by
    unfold lcmModK
    refine Finset.prod_dvd_of_coprime ?_ (fun P hP => ?_)
    · intro P hP Q hQ hne
      obtain ⟨i, _, hPi⟩ := Finset.mem_biUnion.mp hP
      obtain ⟨j, _, hQj⟩ := Finset.mem_biUnion.mp hQ
      have hcop : IsCoprime P Q := (irreducible_of_mem_irredSuppK hPi).coprime_iff_not_dvd.mpr
        (fun hd => hne (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hPi)
          (monic_of_mem_irredSuppK hQj) (prime_of_mem_irredSuppK hPi)
          (prime_of_mem_irredSuppK hQj) hd))
      exact (hcop.pow_left).pow_right
    · obtain ⟨j₀, _, hPj₀⟩ := Finset.mem_biUnion.mp hP
      have hne : (univ : Finset (Fin d)).Nonempty := ⟨j₀, mem_univ j₀⟩
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup _ hne (fun i : Fin d => multK (C i) P)
      rw [hj]
      have hPj_dvd : P ^ multK (C j) P ∣ C j :=
        (pow_dvd_iff_multK_le (monic_of_mem_irredSuppK hPj₀) (prime_of_mem_irredSuppK hPj₀)
          (hCm j).ne_zero (multK (C j) P)).mpr le_rfl
      exact dvd_trans hPj_dvd (Finset.dvd_prod_of_mem C (mem_univ j))
  have hprod_m : (∏ j : Fin d, C j).Monic := Polynomial.monic_prod_of_monic _ _ (fun j _ => hCm j)
  calc (lcmModK C).natDegree
      ≤ (∏ j : Fin d, C j).natDegree := Polynomial.natDegree_le_of_dvd hdvd hprod_m.ne_zero
    _ = ∑ j : Fin d, (C j).natDegree := Polynomial.natDegree_prod_of_monic _ _ (fun j _ => hCm j)

omit [Fintype K] [CharP K 2] in
theorem lcmModK_isCoprime {d : ℕ} {C : Fin d → K[X]} {U : K[X]}
    (hcop : ∀ j, IsCoprime (C j) U) : IsCoprime (lcmModK C) U := by
  unfold lcmModK
  refine IsCoprime.prod_left (fun P hP => ?_)
  obtain ⟨j, _, hPj⟩ := Finset.mem_biUnion.mp hP
  have hPm := monic_of_mem_irredSuppK hPj
  have hPr := prime_of_mem_irredSuppK hPj
  have hCj0 : C j ≠ 0 := by
    intro h0; rw [h0] at hPj; simp [irredSuppK] at hPj
  have hPdvd : P ∣ C j := (dvd_iff_multK_pos hPm hPr hCj0).mpr (multK_pos_of_mem_irredSuppK hPj)
  obtain ⟨a, b, hab⟩ := hcop j
  obtain ⟨q, hq⟩ := hPdvd
  have hcopP : IsCoprime P U := ⟨a * q, b, by rw [hq] at hab; linear_combination hab⟩
  exact hcopP.pow_left

/-! ### Exact Uniformity of Polynomial Remainder mod `M` -/

omit [Fintype K] [CharP K 2] in
theorem modByMonic_mem_degreeLTK {M : K[X]} (hMm : M.Monic) (p : K[X]) :
    p %ₘ M ∈ degreeLT K M.natDegree := by
  rw [Polynomial.mem_degreeLT]
  by_cases hM1 : M = 1
  · rw [show p %ₘ M = 0 by simp [hM1], Polynomial.degree_zero, hM1, Polynomial.natDegree_one]
    exact WithBot.bot_lt_coe 0
  · by_cases h0 : p %ₘ M = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree h0]
      exact WithBot.coe_lt_coe.mpr (Polynomial.natDegree_modByMonic_lt p hMm hM1)

omit [Fintype K] [CharP K 2] in
theorem modByMonic_eq_self_of_mem_degreeLTK {M p : K[X]} (hMm : M.Monic)
    (hp : p ∈ degreeLT K M.natDegree) : p %ₘ M = p :=
  (Polynomial.modByMonic_eq_self_iff hMm).mpr (by
    rw [Polynomial.degree_eq_natDegree hMm.ne_zero]; exact Polynomial.mem_degreeLT.mp hp)

omit [Fintype K] [CharP K 2] in
theorem modByMonic_eq_of_dvd_sub_K {P a b : K[X]} (hPm : P.Monic) (hdvd : P ∣ a - b) :
    a %ₘ P = b %ₘ P := by
  have h0 : (a - b) %ₘ P = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hdvd
  rw [Polynomial.sub_modByMonic] at h0
  exact sub_eq_zero.mp h0

omit [Fintype K] [CharP K 2] in
theorem dvd_sub_modByMonic_K (p M : K[X]) : M ∣ p - p %ₘ M :=
  ⟨p /ₘ M, by linear_combination (Polynomial.modByMonic_add_div p M).symm⟩

omit [CharP K 2] in
theorem card_degreeLTK_modByMonic_eq {N : ℕ} {M : K[X]} (hMm : M.Monic) (hMN : M.natDegree ≤ N)
    (r : degreeLT K M.natDegree) :
    ((univ : Finset (degreeLT K N)).filter (fun w => w.1 %ₘ M = r.1)).card =
      qK K ^ (N - M.natDegree) := by
  have hrN : r.1 ∈ degreeLT K N := by
    rw [Polynomial.mem_degreeLT]
    exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp r.2) (WithBot.coe_le_coe.mpr hMN)
  have hrmod : r.1 %ₘ M = r.1 := modByMonic_eq_self_of_mem_degreeLTK hMm r.2
  have hmem : ∀ q : degreeLT K (N - M.natDegree),
      M * q.1 + r.1 ∈ degreeLT K N := fun q => by
    refine add_mem ?_ hrN
    rw [Polynomial.mem_degreeLT]
    by_cases hq0 : q.1 = 0
    · rw [hq0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hqlt : q.1.natDegree < N - M.natDegree := natDegree_lt_of_mem_degreeLTK q.2 hq0
      have hdeg_lt : M.natDegree + q.1.natDegree < N := by omega
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hMm.ne_zero hq0),
        Polynomial.natDegree_mul hMm.ne_zero hq0]
      exact WithBot.coe_lt_coe.mpr hdeg_lt
  have hcard : (univ : Finset (degreeLT K (N - M.natDegree))).card =
      ((univ : Finset (degreeLT K N)).filter (fun w => w.1 %ₘ M = r.1)).card := by
    refine card_bij (fun q _ => ⟨M * q.1 + r.1, hmem q⟩) ?_ ?_ ?_
    · intro q _
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change (M * q.1 + r.1) %ₘ M = r.1
      conv_rhs => rw [← hrmod]
      exact modByMonic_eq_of_dvd_sub_K hMm ⟨q.1, by ring⟩
    · intro q₁ _ q₂ _ heq
      have hval : M * q₁.1 + r.1 = M * q₂.1 + r.1 := congrArg Subtype.val heq
      exact Subtype.ext (mul_left_cancel₀ hMm.ne_zero (add_right_cancel hval))
    · intro w hw
      have hwm : w.1 %ₘ M = r.1 := (mem_filter.mp hw).2
      have hdiv : M * (w.1 /ₘ M) = w.1 - r.1 := by
        have h1 := Polynomial.modByMonic_add_div w.1 M
        rw [hwm] at h1; linear_combination h1
      have hqmem : w.1 /ₘ M ∈ degreeLT K (N - M.natDegree) := by
        rw [Polynomial.mem_degreeLT]
        by_cases hq0 : w.1 /ₘ M = 0
        · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hne : w.1 - r.1 ≠ 0 := by rw [← hdiv]; exact mul_ne_zero hMm.ne_zero hq0
          have hlt : (w.1 - r.1).natDegree < N := natDegree_lt_of_mem_degreeLTK (sub_mem w.2 hrN) hne
          rw [← hdiv, Polynomial.natDegree_mul hMm.ne_zero hq0] at hlt
          have hqlt : (w.1 /ₘ M).natDegree < N - M.natDegree := by omega
          rw [Polynomial.degree_eq_natDegree hq0]
          exact WithBot.coe_lt_coe.mpr hqlt
      refine ⟨⟨w.1 /ₘ M, hqmem⟩, mem_univ _, Subtype.ext ?_⟩
      change M * (w.1 /ₘ M) + r.1 = w.1
      linear_combination hdiv
  rw [← hcard, card_univ, card_degreeLTK]

omit [CharP K 2] in
theorem card_monicDegK_modByMonic_eq {N : ℕ} {M : K[X]} (hMm : M.Monic) (hMN : M.natDegree ≤ N)
    (r : degreeLT K M.natDegree) :
    ((univ : Finset (MonicDegK K N)).filter (fun w => w.1 %ₘ M = r.1)).card =
      qK K ^ (N - M.natDegree) := by
  let r' : degreeLT K M.natDegree := ⟨(r.1 - Polynomial.X ^ N) %ₘ M, modByMonic_mem_degreeLTK hMm _⟩
  have hrmod : r.1 %ₘ M = r.1 := modByMonic_eq_self_of_mem_degreeLTK hMm r.2
  have hbij : ((univ : Finset (MonicDegK K N)).filter (fun w => w.1 %ₘ M = r.1)).card =
      ((univ : Finset (degreeLT K N)).filter (fun u => u.1 %ₘ M = r'.1)).card := by
    refine card_bij (fun w _ => (degreeLTEquivMonicDegK K N).symm w) ?_ ?_ ?_
    · intro w hw
      have hwm : w.1 %ₘ M = r.1 := (mem_filter.mp hw).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hweq : ((degreeLTEquivMonicDegK K N).symm w).1 = w.1 - Polynomial.X ^ N := rfl
      rw [hweq]; dsimp only [r']
      exact modByMonic_eq_of_dvd_sub_K hMm (by
        have h1 : (w.1 - Polynomial.X ^ N) - (r.1 - Polynomial.X ^ N) = w.1 - r.1 := by ring
        rw [h1, ← hwm]; exact dvd_sub_modByMonic_K w.1 M)
    · intro w₁ _ w₂ _ heq
      exact (degreeLTEquivMonicDegK K N).symm.injective heq
    · intro u hu
      have hum : u.1 %ₘ M = r'.1 := (mem_filter.mp hu).2
      refine ⟨degreeLTEquivMonicDegK K N u, mem_filter.mpr ⟨mem_univ _, ?_⟩,
        (degreeLTEquivMonicDegK K N).symm_apply_apply u⟩
      have hval : (degreeLTEquivMonicDegK K N u).1 = Polynomial.X ^ N + u.1 := rfl
      rw [hval]; conv_rhs => rw [← hrmod]
      apply modByMonic_eq_of_dvd_sub_K hMm
      have hd1 : M ∣ u.1 - r'.1 := by rw [← hum]; exact dvd_sub_modByMonic_K u.1 M
      have hd2 : M ∣ (r.1 - Polynomial.X ^ N) - r'.1 := dvd_sub_modByMonic_K (r.1 - Polynomial.X ^ N) M
      have heq : Polynomial.X ^ N + u.1 - r.1 = (u.1 - r'.1) - ((r.1 - Polynomial.X ^ N) - r'.1) := by ring
      rw [heq]; exact dvd_sub hd1 hd2
  rw [hbij, card_degreeLTK_modByMonic_eq hMm hMN r']

theorem card_monicDegK_split_modByMonic_eq {n : ℕ} {M : K[X]} (hMm : M.Monic)
    (h2M : 2 * M.natDegree ≤ n) (r₀ r₁ : degreeLT K M.natDegree) :
    ((univ : Finset (MonicDegK K n)).filter
      (fun F => split0K F.1 %ₘ M = r₀.1 ∧ split1K F.1 %ₘ M = r₁.1)).card =
      qK K ^ (n - 2 * M.natDegree) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hMm_le : M.natDegree ≤ m := by omega
    have hbij : ((univ : Finset (MonicDegK K (2 * m))).filter
        (fun F => split0K F.1 %ₘ M = r₀.1 ∧ split1K F.1 %ₘ M = r₁.1)).card =
        (((univ : Finset (MonicDegK K m)).filter (fun w => w.1 %ₘ M = r₀.1)) ×ˢ
         ((univ : Finset (degreeLT K m)).filter (fun w => w.1 %ₘ M = r₁.1))).card := by
      refine card_bij (fun F _ => frobSplitEquivEvenK m F) ?_ ?_ ?_
      · intro F hF
        obtain ⟨h0, h1⟩ := (mem_filter.mp hF).2
        exact Finset.mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h0⟩,
          mem_filter.mpr ⟨mem_univ _, h1⟩⟩
      · intro F₁ _ F₂ _ heq; exact (frobSplitEquivEvenK m).injective heq
      · intro p hp
        obtain ⟨hp0, hp1⟩ := Finset.mem_product.mp hp
        refine ⟨(frobSplitEquivEvenK m).symm p, mem_filter.mpr ⟨mem_univ _, ?_⟩,
          (frobSplitEquivEvenK m).apply_symm_apply p⟩
        have h0 := (mem_filter.mp hp0).2
        have h1 := (mem_filter.mp hp1).2
        have hs0 : split0K ((frobSplitEquivEvenK m).symm p).1 = p.1.1 := split0K_frob p.1.1 p.2.1
        have hs1 : split1K ((frobSplitEquivEvenK m).symm p).1 = p.2.1 := split1K_frob p.1.1 p.2.1
        exact ⟨hs0.symm ▸ h0, hs1.symm ▸ h1⟩
    rw [hbij, card_product, card_monicDegK_modByMonic_eq hMm hMm_le r₀,
      card_degreeLTK_modByMonic_eq hMm hMm_le r₁, ← pow_add]
    congr 1; omega
  · have hMm_le : M.natDegree ≤ m := by omega
    have hMm_le1 : M.natDegree ≤ m + 1 := by omega
    have hbij : ((univ : Finset (MonicDegK K (2 * m + 1))).filter
        (fun F => split0K F.1 %ₘ M = r₀.1 ∧ split1K F.1 %ₘ M = r₁.1)).card =
        (((univ : Finset (degreeLT K (m + 1))).filter (fun w => w.1 %ₘ M = r₀.1)) ×ˢ
         ((univ : Finset (MonicDegK K m)).filter (fun w => w.1 %ₘ M = r₁.1))).card := by
      refine card_bij (fun F _ => frobSplitEquivOddK m F) ?_ ?_ ?_
      · intro F hF
        obtain ⟨h0, h1⟩ := (mem_filter.mp hF).2
        exact Finset.mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h0⟩,
          mem_filter.mpr ⟨mem_univ _, h1⟩⟩
      · intro F₁ _ F₂ _ heq; exact (frobSplitEquivOddK m).injective heq
      · intro p hp
        obtain ⟨hp0, hp1⟩ := Finset.mem_product.mp hp
        refine ⟨(frobSplitEquivOddK m).symm p, mem_filter.mpr ⟨mem_univ _, ?_⟩,
          (frobSplitEquivOddK m).apply_symm_apply p⟩
        have h0 := (mem_filter.mp hp0).2
        have h1 := (mem_filter.mp hp1).2
        have hs0 : split0K ((frobSplitEquivOddK m).symm p).1 = p.1.1 := split0K_frob p.1.1 p.2.1
        have hs1 : split1K ((frobSplitEquivOddK m).symm p).1 = p.2.1 := split1K_frob p.1.1 p.2.1
        exact ⟨hs0.symm ▸ h0, hs1.symm ▸ h1⟩
    rw [hbij, card_product, card_degreeLTK_modByMonic_eq hMm hMm_le1 r₀,
      card_monicDegK_modByMonic_eq hMm hMm_le r₁, ← pow_add]
    congr 1; omega

/-- Exact density of an event `P : K[X] → Prop` on `MonicDegK K n`. -/
noncomputable def probMonicDegK (K : Type*) [Field K] [Fintype K] (n : ℕ) (P : K[X] → Prop) : ℝ :=
  (((univ : Finset (MonicDegK K n)).filter (fun F => P F.1)).card : ℝ) / (qK K : ℝ) ^ n

/-- Exact residue-box density of a predicate `Q : K[X] × K[X] → Prop` modulo a monic `M`. -/
noncomputable def probModPairK (K : Type*) [Field K] [Fintype K] (M : K[X])
    (Q : K[X] × K[X] → Prop) : ℝ :=
  (((univ : Finset (degreeLT K M.natDegree × degreeLT K M.natDegree)).filter
    (fun r => Q (r.1.1, r.2.1))).card : ℝ) / (qK K : ℝ) ^ (2 * M.natDegree)

omit [CharP K 2] in
theorem probMonicDegK_mono {n : ℕ} {P₁ P₂ : K[X] → Prop} (h : ∀ F, P₁ F → P₂ F) :
    probMonicDegK K n P₁ ≤ probMonicDegK K n P₂ := by
  unfold probMonicDegK
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Nat.cast_le.mpr (card_le_card (fun F hF => ?_))
  exact mem_filter.mpr ⟨mem_univ _, h F.1 (mem_filter.mp hF).2⟩

omit [CharP K 2] in
theorem probModPairK_congr {M : K[X]} {Q₁ Q₂ : K[X] × K[X] → Prop} (h : ∀ r, Q₁ r ↔ Q₂ r) :
    probModPairK K M Q₁ = probModPairK K M Q₂ := by
  unfold probModPairK; congr 2
  exact congrArg Finset.card (Finset.filter_congr (fun r _ => h (r.1.1, r.2.1)))

omit [CharP K 2] in
theorem probModPairK_mono {M : K[X]} {Q₁ Q₂ : K[X] × K[X] → Prop} (h : ∀ r, Q₁ r → Q₂ r) :
    probModPairK K M Q₁ ≤ probModPairK K M Q₂ := by
  unfold probModPairK
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Nat.cast_le.mpr (card_le_card (fun r hr => ?_))
  exact mem_filter.mpr ⟨mem_univ _, h (r.1.1, r.2.1) (mem_filter.mp hr).2⟩

theorem probModPairK_le_one (M : K[X]) (Q : K[X] × K[X] → Prop) :
    probModPairK K M Q ≤ 1 := by
  unfold probModPairK
  rw [div_le_one (pow_pos (qK_cast_pos (K := K)) _)]
  have hcard : ((univ : Finset (degreeLT K M.natDegree × degreeLT K M.natDegree)).filter
      (fun r => Q (r.1.1, r.2.1))).card ≤ qK K ^ (2 * M.natDegree) := by
    calc _ ≤ (univ : Finset (degreeLT K M.natDegree × degreeLT K M.natDegree)).card :=
          card_le_card (Finset.filter_subset _ _)
      _ = qK K ^ (2 * M.natDegree) := by
          rw [card_univ, Fintype.card_prod, card_degreeLTK, ← pow_two, ← pow_mul, mul_comm]
  exact_mod_cast hcard

omit [CharP K 2] in
theorem probModPairK_eq_div {M : K[X]} {Q : K[X] × K[X] → Prop}
    [DecidablePred (fun r : degreeLT K M.natDegree × degreeLT K M.natDegree => Q (r.1.1, r.2.1))] :
    probModPairK K M Q =
      (((univ : Finset (degreeLT K M.natDegree × degreeLT K M.natDegree)).filter
        (fun r => Q (r.1.1, r.2.1))).card : ℝ) / (qK K : ℝ) ^ (2 * M.natDegree) := by
  unfold probModPairK; congr 2
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

omit [CharP K 2] in
theorem probModPairK_eq_zero_of_forall_not {M : K[X]} {Q : K[X] × K[X] → Prop}
    (h : ∀ r : degreeLT K M.natDegree × degreeLT K M.natDegree, ¬ Q (r.1.1, r.2.1)) :
    probModPairK K M Q = 0 := by
  unfold probModPairK
  have hemp : (univ : Finset (degreeLT K M.natDegree × degreeLT K M.natDegree)).filter
      (fun r => Q (r.1.1, r.2.1)) = ∅ := Finset.filter_eq_empty_iff.mpr (fun r _ => h r)
  rw [hemp, card_empty, Nat.cast_zero, zero_div]

theorem card_monicDegK_of_modByMonic {n : ℕ} {M : K[X]} (hMm : M.Monic) (h2M : 2 * M.natDegree ≤ n)
    (Q : K[X] × K[X] → Prop) :
    ((univ : Finset (MonicDegK K n)).filter
      (fun F => Q (split0K F.1 %ₘ M, split1K F.1 %ₘ M))).card =
      ((univ : Finset (degreeLT K M.natDegree × degreeLT K M.natDegree)).filter
        (fun r => Q (r.1.1, r.2.1))).card * qK K ^ (n - 2 * M.natDegree) := by
  let f : MonicDegK K n → degreeLT K M.natDegree × degreeLT K M.natDegree :=
    fun F => (⟨split0K F.1 %ₘ M, modByMonic_mem_degreeLTK hMm _⟩,
              ⟨split1K F.1 %ₘ M, modByMonic_mem_degreeLTK hMm _⟩)
  have hmaps : ∀ F ∈ (univ : Finset (MonicDegK K n)).filter
      (fun F => Q (split0K F.1 %ₘ M, split1K F.1 %ₘ M)),
      f F ∈ (univ : Finset (degreeLT K M.natDegree × degreeLT K M.natDegree)).filter
        (fun r => Q (r.1.1, r.2.1)) := fun F hF =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hF).2⟩
  rw [card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ r ∈ (univ : Finset (degreeLT K M.natDegree × degreeLT K M.natDegree)).filter
      (fun r => Q (r.1.1, r.2.1)),
      (∑ _F ∈ ((univ : Finset (MonicDegK K n)).filter
        (fun F => Q (split0K F.1 %ₘ M, split1K F.1 %ₘ M))).filter (fun F => f F = r), 1) =
        qK K ^ (n - 2 * M.natDegree) := by
    intro r hr
    have hQr : Q (r.1.1, r.2.1) := (mem_filter.mp hr).2
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hset : ((univ : Finset (MonicDegK K n)).filter
        (fun F => Q (split0K F.1 %ₘ M, split1K F.1 %ₘ M))).filter (fun F => f F = r) =
        (univ : Finset (MonicDegK K n)).filter
          (fun F => split0K F.1 %ₘ M = r.1.1 ∧ split1K F.1 %ₘ M = r.2.1) := by
      ext F; simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨_, hfr⟩
        exact ⟨congrArg (fun p => p.1.1) hfr, congrArg (fun p => p.2.1) hfr⟩
      · rintro ⟨h0, h1⟩
        refine ⟨by rwa [h0, h1], Prod.ext (Subtype.ext h0) (Subtype.ext h1)⟩
    rw [hset]
    exact card_monicDegK_split_modByMonic_eq hMm h2M r.1 r.2
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

theorem prob_monicDegK_of_modByMonic {n : ℕ} {M : K[X]} (hMm : M.Monic) (h2M : 2 * M.natDegree ≤ n)
    (P : K[X] → Prop) (Q : K[X] × K[X] → Prop)
    (hmeas : ∀ F : K[X], P F ↔ Q (split0K F %ₘ M, split1K F %ₘ M)) :
    probMonicDegK K n P = probModPairK K M Q := by
  unfold probMonicDegK probModPairK
  have hfilt : (univ : Finset (MonicDegK K n)).filter (fun F => P F.1) =
      (univ : Finset (MonicDegK K n)).filter
        (fun F => Q (split0K F.1 %ₘ M, split1K F.1 %ₘ M)) := by
    ext F; simp only [mem_filter, mem_univ, true_and]; exact hmeas F.1
  rw [hfilt, card_monicDegK_of_modByMonic hMm h2M Q, Nat.cast_mul, Nat.cast_pow]
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hpow : (qK K : ℝ) ^ n = (qK K : ℝ) ^ (2 * M.natDegree) * (qK K : ℝ) ^ (n - 2 * M.natDegree) := by
    rw [← pow_add, Nat.add_sub_of_le h2M]
  rw [hpow, mul_div_mul_right _ _ (pow_ne_zero _ hqpos.ne')]

/-! ### Exact CRT Bijection for Coprime Monic Moduli -/

omit [Fintype K] [CharP K 2] in
noncomputable def crtEquivDegreeLTK {M U : K[X]} (hMm : M.Monic) (hUm : U.Monic)
    (hcop : IsCoprime M U) :
    degreeLT K (M * U).natDegree ≃
      degreeLT K M.natDegree × degreeLT K U.natDegree :=
  have hMUm : (M * U).Monic := hMm.mul hUm
  let eM := bezoutCofK U M
  let eU := bezoutCofK M U
  have h1 : M ∣ U * eM - 1 := bezoutCofK_spec hcop.symm
  have h2 : U ∣ M * eU - 1 := bezoutCofK_spec hcop
  { toFun := fun w =>
      (⟨w.1 %ₘ M, modByMonic_mem_degreeLTK hMm w.1⟩,
       ⟨w.1 %ₘ U, modByMonic_mem_degreeLTK hUm w.1⟩)
    invFun := fun p =>
      ⟨(p.1.1 * (U * eM) + p.2.1 * (M * eU)) %ₘ (M * U), modByMonic_mem_degreeLTK hMUm _⟩
    left_inv := fun w => by
      apply Subtype.ext; dsimp only
      conv_rhs => rw [← modByMonic_eq_self_of_mem_degreeLTK hMUm w.2]
      apply modByMonic_eq_of_dvd_sub_K hMUm
      refine hcop.mul_dvd ?_ ?_
      · have hd1 : M ∣ (w.1 %ₘ M) - w.1 := by
          have h := dvd_sub_modByMonic_K w.1 M
          simpa [neg_sub] using dvd_neg.mpr h
        have heq : (w.1 %ₘ M) * (U * eM) + (w.1 %ₘ U) * (M * eU) - w.1 =
            ((w.1 %ₘ M) - w.1) * (U * eM) + w.1 * (U * eM - 1) + M * ((w.1 %ₘ U) * eU) := by ring
        rw [heq]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_right h1 _))
          (dvd_mul_right M _)
      · have hd2 : U ∣ (w.1 %ₘ U) - w.1 := by
          have h := dvd_sub_modByMonic_K w.1 U
          simpa [neg_sub] using dvd_neg.mpr h
        have heq : (w.1 %ₘ M) * (U * eM) + (w.1 %ₘ U) * (M * eU) - w.1 =
            ((w.1 %ₘ U) - w.1) * (M * eU) + w.1 * (M * eU - 1) + U * ((w.1 %ₘ M) * eM) := by ring
        rw [heq]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_left hd2 _) (dvd_mul_of_dvd_right h2 _))
          (dvd_mul_right U _)
    right_inv := fun ⟨a, b⟩ => by
      set s := a.1 * (U * eM) + b.1 * (M * eU)
      have hs : M * U ∣ s %ₘ (M * U) - s := by
        simpa [neg_sub] using dvd_neg.mpr (dvd_sub_modByMonic_K s (M * U))
      apply Prod.ext <;> apply Subtype.ext <;> dsimp only
      · conv_rhs => rw [← modByMonic_eq_self_of_mem_degreeLTK hMm a.2]
        apply modByMonic_eq_of_dvd_sub_K hMm
        have heq : s %ₘ (M * U) - a.1 =
            (s %ₘ (M * U) - s) + a.1 * (U * eM - 1) + M * (b.1 * eU) := by dsimp only [s]; ring
        rw [heq]
        exact dvd_add (dvd_add (dvd_trans (dvd_mul_right M U) hs) (dvd_mul_of_dvd_right h1 _))
          (dvd_mul_right M _)
      · conv_rhs => rw [← modByMonic_eq_self_of_mem_degreeLTK hUm b.2]
        apply modByMonic_eq_of_dvd_sub_K hUm
        have heq : s %ₘ (M * U) - b.1 =
            (s %ₘ (M * U) - s) + b.1 * (M * eU - 1) + U * (a.1 * eM) := by dsimp only [s]; ring
        rw [heq]
        exact dvd_add (dvd_add (dvd_trans (dvd_mul_left U M) hs) (dvd_mul_of_dvd_right h2 _))
          (dvd_mul_right U _) }

omit [CharP K 2] in
theorem probModPairK_mul_coprime {M U : K[X]} (hMm : M.Monic) (hUm : U.Monic) (hcop : IsCoprime M U)
    (Q₁ Q₂ : K[X] × K[X] → Prop) :
    probModPairK K (M * U) (fun r => Q₁ (r.1 %ₘ M, r.2 %ₘ M) ∧ Q₂ (r.1 %ₘ U, r.2 %ₘ U)) =
      probModPairK K M Q₁ * probModPairK K U Q₂ := by
  let e := crtEquivDegreeLTK hMm hUm hcop
  let e2 : (degreeLT K (M * U).natDegree × degreeLT K (M * U).natDegree) ≃
      (degreeLT K M.natDegree × degreeLT K M.natDegree) ×
      (degreeLT K U.natDegree × degreeLT K U.natDegree) :=
    { toFun := fun p => (((e p.1).1, (e p.2).1), ((e p.1).2, (e p.2).2))
      invFun := fun q => (e.symm (q.1.1, q.2.1), e.symm (q.1.2, q.2.2))
      left_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (by simp)
      right_inv := fun ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ => by simp }
  have hcard : ((univ : Finset (degreeLT K (M * U).natDegree × degreeLT K (M * U).natDegree)).filter
      (fun r => Q₁ (r.1.1 %ₘ M, r.2.1 %ₘ M) ∧ Q₂ (r.1.1 %ₘ U, r.2.1 %ₘ U))).card =
      ((univ : Finset (degreeLT K M.natDegree × degreeLT K M.natDegree)).filter
        (fun r => Q₁ (r.1.1, r.2.1))).card *
      ((univ : Finset (degreeLT K U.natDegree × degreeLT K U.natDegree)).filter
        (fun r => Q₂ (r.1.1, r.2.1))).card := by
    rw [← card_product]
    refine card_bij (fun r _ => e2 r) ?_ ?_ ?_
    · intro r hr
      obtain ⟨h1, h2⟩ := (mem_filter.mp hr).2
      exact Finset.mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩,
        mem_filter.mpr ⟨mem_univ _, h2⟩⟩
    · intro r₁ _ r₂ _ heq; exact e2.injective heq
    · intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
      refine ⟨e2.symm q, mem_filter.mpr ⟨mem_univ _, ?_⟩, e2.apply_symm_apply q⟩
      have happly := e2.apply_symm_apply q
      have h1 : (e2 (e2.symm q)).1 = q.1 := congrArg Prod.fst happly
      have h2 : (e2 (e2.symm q)).2 = q.2 := congrArg Prod.snd happly
      have hm1 : ((e2.symm q).1.1 %ₘ M, (e2.symm q).2.1 %ₘ M) = (q.1.1.1, q.1.2.1) :=
        Prod.ext (congrArg (fun p => p.1.1) h1) (congrArg (fun p => p.2.1) h1)
      have hm2 : ((e2.symm q).1.1 %ₘ U, (e2.symm q).2.1 %ₘ U) = (q.2.1.1, q.2.2.1) :=
        Prod.ext (congrArg (fun p => p.1.1) h2) (congrArg (fun p => p.2.1) h2)
      rw [hm1, hm2]
      exact ⟨(mem_filter.mp hq1).2, (mem_filter.mp hq2).2⟩
  rw [probModPairK_eq_div (M := M * U), probModPairK_eq_div (M := M), probModPairK_eq_div (M := U),
    hcard, Nat.cast_mul, Polynomial.natDegree_mul hMm.ne_zero hUm.ne_zero, mul_add, pow_add,
    ← mul_div_mul_comm]

theorem prob_monicDegK_coprime_indep {n : ℕ} {M U : K[X]} (hMm : M.Monic) (hUm : U.Monic)
    (hcop : IsCoprime M U) (h2MU : 2 * (M.natDegree + U.natDegree) ≤ n)
    (P₁ P₂ : K[X] → Prop) (Q₁ Q₂ : K[X] × K[X] → Prop)
    (hm1 : ∀ F, P₁ F ↔ Q₁ (split0K F %ₘ M, split1K F %ₘ M))
    (hm2 : ∀ F, P₂ F ↔ Q₂ (split0K F %ₘ U, split1K F %ₘ U)) :
    probMonicDegK K n (fun F => P₁ F ∧ P₂ F) =
      probMonicDegK K n P₁ * probMonicDegK K n P₂ := by
  have hMUm : (M * U).Monic := hMm.mul hUm
  have hdeg : (M * U).natDegree = M.natDegree + U.natDegree :=
    Polynomial.natDegree_mul hMm.ne_zero hUm.ne_zero
  have hmodM : ∀ p : K[X], (p %ₘ (M * U)) %ₘ M = p %ₘ M := fun p =>
    modByMonic_eq_of_dvd_sub_K hMm (dvd_trans (dvd_mul_right M U) (by
      simpa [neg_sub] using dvd_neg.mpr (dvd_sub_modByMonic_K p (M * U))))
  have hmodU : ∀ p : K[X], (p %ₘ (M * U)) %ₘ U = p %ₘ U := fun p =>
    modByMonic_eq_of_dvd_sub_K hUm (dvd_trans (dvd_mul_left U M) (by
      simpa [neg_sub] using dvd_neg.mpr (dvd_sub_modByMonic_K p (M * U))))
  rw [prob_monicDegK_of_modByMonic hMm (by omega) P₁ Q₁ hm1,
    prob_monicDegK_of_modByMonic hUm (by omega) P₂ Q₂ hm2,
    ← probModPairK_mul_coprime hMm hUm hcop Q₁ Q₂]
  refine prob_monicDegK_of_modByMonic hMUm (by omega) (fun F => P₁ F ∧ P₂ F)
    (fun r => Q₁ (r.1 %ₘ M, r.2 %ₘ M) ∧ Q₂ (r.1 %ₘ U, r.2 %ₘ U)) (fun F => ?_)
  rw [hmodM, hmodM, hmodU, hmodU, hm1 F, hm2 F]

omit [CharP K 2] in
theorem probModPairK_finset_prod {ι : Type*} (S : Finset ι) (mOf : ι → K[X])
    (hmon : ∀ i ∈ S, (mOf i).Monic)
    (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (mOf i) (mOf j))
    (Q : ι → K[X] × K[X] → Prop) :
    probModPairK K (∏ i ∈ S, mOf i)
      (fun r => ∀ i ∈ S, Q i (r.1 %ₘ mOf i, r.2 %ₘ mOf i)) =
      ∏ i ∈ S, probModPairK K (mOf i) (Q i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true]
    unfold probModPairK
    rw [Finset.filter_true, card_univ, Fintype.card_prod, card_degreeLTK,
      Polynomial.natDegree_one, pow_zero, mul_zero, pow_zero]
    simp
  | insert a s ha ih =>
    have hma : (mOf a).Monic := hmon a (Finset.mem_insert_self a s)
    have hms : (∏ i ∈ s, mOf i).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun i hi => hmon i (Finset.mem_insert_of_mem hi))
    have hcop_as : IsCoprime (mOf a) (∏ i ∈ s, mOf i) :=
      IsCoprime.prod_right (fun i hi =>
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi)))
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hmod_s : ∀ i ∈ s, ∀ p : K[X], (p %ₘ ∏ j ∈ s, mOf j) %ₘ mOf i = p %ₘ mOf i := fun i hi p =>
      modByMonic_eq_of_dvd_sub_K (hmon i (Finset.mem_insert_of_mem hi))
        (dvd_trans (Finset.dvd_prod_of_mem mOf hi) (by
          simpa [neg_sub] using dvd_neg.mpr (dvd_sub_modByMonic_K p (∏ j ∈ s, mOf j))))
    have hiff : ∀ r : K[X] × K[X],
        (∀ i ∈ insert a s, Q i (r.1 %ₘ mOf i, r.2 %ₘ mOf i)) ↔
        (Q a (r.1 %ₘ mOf a, r.2 %ₘ mOf a) ∧
          ∀ i ∈ s, Q i ((r.1 %ₘ ∏ j ∈ s, mOf j) %ₘ mOf i, (r.2 %ₘ ∏ j ∈ s, mOf j) %ₘ mOf i)) := by
      intro r; simp only [Finset.mem_insert, forall_eq_or_imp]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun i hi => by rw [hmod_s i hi, hmod_s i hi]; exact h2 i hi⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun i hi => by have := h2 i hi; rwa [hmod_s i hi, hmod_s i hi] at this⟩
    have heq : probModPairK K (mOf a * ∏ i ∈ s, mOf i)
        (fun r => ∀ i ∈ insert a s, Q i (r.1 %ₘ mOf i, r.2 %ₘ mOf i)) =
        probModPairK K (mOf a * ∏ i ∈ s, mOf i)
          (fun r => Q a (r.1 %ₘ mOf a, r.2 %ₘ mOf a) ∧
            ∀ i ∈ s, Q i ((r.1 %ₘ ∏ j ∈ s, mOf j) %ₘ mOf i,
              (r.2 %ₘ ∏ j ∈ s, mOf j) %ₘ mOf i)) := by
      unfold probModPairK; dsimp only; congr 3; ext r
      simp only [mem_filter, mem_univ, true_and]
      exact hiff (r.1.1, r.2.1)
    have hmul := probModPairK_mul_coprime hma hms hcop_as (Q a)
      (fun r => ∀ i ∈ s, Q i (r.1 %ₘ mOf i, r.2 %ₘ mOf i))
    rw [heq, hmul,
      ih (fun i hi => hmon i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))]

/-! ## Section 3: Patched Lemma 2.5 (Bug B3 Exact Fix — `X_C`, `A_C`, CRT Factorization & Local Bounds) -/

/-- Full squarefree event `S`: `F + h_i` is squarefree for every shift `i`. -/
def eventS {k : ℕ} (h : Fin k → K[X]) (F : K[X]) : Prop :=
  ∀ i : Fin k, Squarefree (F + h i)

/-- Finite-modulus Bug-B3 relaxation `X_C`: no prime `ℓ ∣ M` satisfies `ℓ² ∣ (F + h_i)`. -/
def eventXC {k : ℕ} (h : Fin k → K[X]) (M : K[X]) (F : K[X]) : Prop :=
  ∀ ℓ ∈ irredSuppK M, ∀ i : Fin k, ¬ (ℓ ^ 2 ∣ F + h i)

/-- Divisibility event `A_C`: `C_j ∣ D_j(F)` for all `1 ≤ j ≤ d`. -/
def eventAC {d : ℕ} (D : Fin d → K[X] → K[X]) (C : Fin d → K[X]) (F : K[X]) : Prop :=
  ∀ j : Fin d, C j ∣ D j F

/-- General 2-variable affine form `α₁ * F₀ + α₀ * F₁ + c` in the Frobenius split `(F₀, F₁)`. -/
structure AffineForm2K (K : Type*) [Field K] where
  α₁ : K[X]
  α₀ : K[X]
  c : K[X]

namespace AffineForm2K

noncomputable def evalPair (L : AffineForm2K K) (r : K[X] × K[X]) : K[X] :=
  L.α₁ * r.1 + L.α₀ * r.2 + L.c

noncomputable def evalPoly (L : AffineForm2K K) (F : K[X]) : K[X] :=
  L.evalPair (split0K F, split1K F)

noncomputable def det2 (L₁ L₂ : AffineForm2K K) : K[X] :=
  L₁.α₁ * L₂.α₀ + L₁.α₀ * L₂.α₁

end AffineForm2K

/-- The axis conductor `axisD π (F + h)` as an `AffineForm2K`. -/
noncomputable def axisForm2K (π h : K[X]) : AffineForm2K K :=
  ⟨split1K π, split0K π, axisD π h⟩

theorem axisForm2K_evalPoly (π h F : K[X]) :
    (axisForm2K π h).evalPoly F = axisD π (F + h) := by
  unfold axisForm2K AffineForm2K.evalPoly AffineForm2K.evalPair; dsimp only
  rw [axisD_add, axisD_eq π F]; ring

theorem axisForm2K_det2 (π₁ π₂ h₁ h₂ : K[X]) :
    (axisForm2K π₁ h₁).det2 (axisForm2K π₂ h₂) = axisDet π₁ π₂ := by
  unfold axisForm2K AffineForm2K.det2 axisDet; ring

omit [Fintype K] [CharP K 2] in
theorem eventS_imp_eventXC {k : ℕ} (h : Fin k → K[X]) (M F : K[X]) :
    eventS h F → eventXC h M F := by
  intro hS ℓ hℓ i hsq
  have hIrr := irreducible_of_mem_irredSuppK hℓ
  exact hIrr.not_isUnit (hS i ℓ (by rwa [← sq]))

/-- Residue-box predicate for `eventXC h M` in `(F₀ mod M, F₁ mod M)`. -/
def eventXCMod {k : ℕ} (h : Fin k → K[X]) (M : K[X]) (r : K[X] × K[X]) : Prop :=
  ∀ ℓ ∈ irredSuppK M, ∀ i : Fin k,
    ¬ (ℓ ∣ r.1 + split0K (h i) ∧ ℓ ∣ r.2 + split1K (h i))

/-- Local residue-box predicate at a single prime `ℓ` for `eventXC`. -/
def eventXCLocal {k : ℕ} (h : Fin k → K[X]) (ℓ : K[X]) (r : K[X] × K[X]) : Prop :=
  ∀ i : Fin k, ¬ (ℓ ∣ r.1 + split0K (h i) ∧ ℓ ∣ r.2 + split1K (h i))

/-- Residue-box predicate for `eventAC` of affine forms `L` modulo `C`. -/
def eventACMod {d : ℕ} (L : Fin d → AffineForm2K K) (C : Fin d → K[X]) (r : K[X] × K[X]) : Prop :=
  ∀ j : Fin d, C j ∣ (L j).evalPair r

/-- Local residue-box predicate at a single prime `ℓ` for `eventAC`. -/
def eventACLocal {d : ℕ} (L : Fin d → AffineForm2K K) (C : Fin d → K[X]) (ℓ : K[X])
    (r : K[X] × K[X]) : Prop :=
  ∀ j : Fin d, ℓ ^ multK (C j) ℓ ∣ (L j).evalPair r

theorem eventXC_iff_modByMonic {k : ℕ} {h : Fin k → K[X]} {M : K[X]} (hMm : M.Monic) (F : K[X]) :
    eventXC h M F ↔ eventXCMod h M (split0K F %ₘ M, split1K F %ₘ M) := by
  unfold eventXC eventXCMod
  refine forall₂_congr (fun ℓ hℓ => forall_congr' (fun i => ?_))
  have hIrr := irreducible_of_mem_irredSuppK hℓ
  have hℓM : ℓ ∣ M := ((mem_irredSuppK_iff hMm.ne_zero).mp hℓ).2.2
  rw [irred_sq_dvd_add_iff hIrr]
  have hiff0 : (ℓ ∣ split0K F + split0K (h i)) ↔ (ℓ ∣ split0K F %ₘ M + split0K (h i)) := by
    have hd : ℓ ∣ split0K F - split0K F %ₘ M := dvd_trans hℓM (dvd_sub_modByMonic_K (split0K F) M)
    constructor
    · intro h1
      have heq : split0K F %ₘ M + split0K (h i) =
          (split0K F + split0K (h i)) - (split0K F - split0K F %ₘ M) := by ring
      rw [heq]; exact dvd_sub h1 hd
    · intro h1
      have heq : split0K F + split0K (h i) =
          (split0K F %ₘ M + split0K (h i)) + (split0K F - split0K F %ₘ M) := by ring
      rw [heq]; exact dvd_add h1 hd
  have hiff1 : (ℓ ∣ split1K F + split1K (h i)) ↔ (ℓ ∣ split1K F %ₘ M + split1K (h i)) := by
    have hd : ℓ ∣ split1K F - split1K F %ₘ M := dvd_trans hℓM (dvd_sub_modByMonic_K (split1K F) M)
    constructor
    · intro h1
      have heq : split1K F %ₘ M + split1K (h i) =
          (split1K F + split1K (h i)) - (split1K F - split1K F %ₘ M) := by ring
      rw [heq]; exact dvd_sub h1 hd
    · intro h1
      have heq : split1K F + split1K (h i) =
          (split1K F %ₘ M + split1K (h i)) + (split1K F - split1K F %ₘ M) := by ring
      rw [heq]; exact dvd_add h1 hd
  rw [hiff0, hiff1]

theorem eventAC_iff_modByMonic {d : ℕ} {L : Fin d → AffineForm2K K} {C : Fin d → K[X]} {M : K[X]}
    (hCM : ∀ j, C j ∣ M) (F : K[X]) :
    eventAC (fun j => (L j).evalPoly) C F ↔
      eventACMod L C (split0K F %ₘ M, split1K F %ₘ M) := by
  unfold eventAC eventACMod AffineForm2K.evalPoly AffineForm2K.evalPair; dsimp only
  refine forall_congr' (fun j => ?_)
  have hd0 : C j ∣ split0K F - split0K F %ₘ M := dvd_trans (hCM j) (dvd_sub_modByMonic_K (split0K F) M)
  have hd1 : C j ∣ split1K F - split1K F %ₘ M := dvd_trans (hCM j) (dvd_sub_modByMonic_K (split1K F) M)
  have hdiff : ((L j).α₁ * split0K F + (L j).α₀ * split1K F + (L j).c) -
      ((L j).α₁ * (split0K F %ₘ M) + (L j).α₀ * (split1K F %ₘ M) + (L j).c) =
      (L j).α₁ * (split0K F - split0K F %ₘ M) + (L j).α₀ * (split1K F - split1K F %ₘ M) := by ring
  have hd : C j ∣ ((L j).α₁ * split0K F + (L j).α₀ * split1K F + (L j).c) -
      ((L j).α₁ * (split0K F %ₘ M) + (L j).α₀ * (split1K F %ₘ M) + (L j).c) := by
    rw [hdiff]; exact dvd_add (dvd_mul_of_dvd_right hd0 _) (dvd_mul_of_dvd_right hd1 _)
  constructor
  · intro h1
    have heq : (L j).α₁ * (split0K F %ₘ M) + (L j).α₀ * (split1K F %ₘ M) + (L j).c =
        ((L j).α₁ * split0K F + (L j).α₀ * split1K F + (L j).c) -
        (((L j).α₁ * split0K F + (L j).α₀ * split1K F + (L j).c) -
          ((L j).α₁ * (split0K F %ₘ M) + (L j).α₀ * (split1K F %ₘ M) + (L j).c)) := by ring
    rw [heq]; exact dvd_sub h1 hd
  · intro h1
    have heq : (L j).α₁ * split0K F + (L j).α₀ * split1K F + (L j).c =
        ((L j).α₁ * (split0K F %ₘ M) + (L j).α₀ * (split1K F %ₘ M) + (L j).c) +
        (((L j).α₁ * split0K F + (L j).α₀ * split1K F + (L j).c) -
          ((L j).α₁ * (split0K F %ₘ M) + (L j).α₀ * (split1K F %ₘ M) + (L j).c)) := by ring
    rw [heq]; exact dvd_add h1 hd

/-- **Patched Lemma 2.5 (Bug B3 Exact Independence)**:
For any `U`-measurable event `Z` with `IsCoprime (lcmModK C) U` and
`2 * ((lcmModK C).natDegree + U.natDegree) ≤ n`,
`P(X_C ∧ A_C ∧ Z) = P(X_C ∧ A_C) * P(Z)` identically (zero error), and consequently
`P(S ∧ A_C ∧ Z) ≤ P(X_C ∧ A_C) * P(Z)`. -/
theorem prob_eventXC_and_eventAC_and_coprime_eq {n k d : ℕ}
    (h : Fin k → K[X]) (L : Fin d → AffineForm2K K) (C : Fin d → K[X])
    (hCm : ∀ j, (C j).Monic) {U : K[X]} (hUm : U.Monic)
    (hcop : IsCoprime (lcmModK C) U)
    (h2deg : 2 * ((lcmModK C).natDegree + U.natDegree) ≤ n)
    (Z : K[X] → Prop) (QZ : K[X] × K[X] → Prop)
    (hZmeas : ∀ F, Z F ↔ QZ (split0K F %ₘ U, split1K F %ₘ U)) :
    probMonicDegK K n (fun F => eventXC h (lcmModK C) F ∧ eventAC (fun j => (L j).evalPoly) C F ∧ Z F) =
      probMonicDegK K n (fun F => eventXC h (lcmModK C) F ∧ eventAC (fun j => (L j).evalPoly) C F) *
        probMonicDegK K n Z := by
  have hMm : (lcmModK C).Monic := lcmModK_monic C
  have hCM : ∀ j, C j ∣ lcmModK C := fun j => dvd_lcmModK (hCm j)
  have heq : probMonicDegK K n (fun F => eventXC h (lcmModK C) F ∧ eventAC (fun j => (L j).evalPoly) C F ∧ Z F) =
      probMonicDegK K n (fun F => (eventXC h (lcmModK C) F ∧ eventAC (fun j => (L j).evalPoly) C F) ∧ Z F) := by
    unfold probMonicDegK; congr 3; ext F; simp [and_assoc]
  rw [heq]
  exact prob_monicDegK_coprime_indep hMm hUm hcop h2deg
    (fun F => eventXC h (lcmModK C) F ∧ eventAC (fun j => (L j).evalPoly) C F) Z
    (fun r => eventXCMod h (lcmModK C) r ∧ eventACMod L C r) QZ
    (fun F => and_congr (eventXC_iff_modByMonic hMm F) (eventAC_iff_modByMonic hCM F))
    hZmeas

theorem prob_eventS_and_eventAC_and_coprime_le {n k d : ℕ}
    (h : Fin k → K[X]) (L : Fin d → AffineForm2K K) (C : Fin d → K[X])
    (hCm : ∀ j, (C j).Monic) {U : K[X]} (hUm : U.Monic)
    (hcop : IsCoprime (lcmModK C) U)
    (h2deg : 2 * ((lcmModK C).natDegree + U.natDegree) ≤ n)
    (Z : K[X] → Prop) (QZ : K[X] × K[X] → Prop)
    (hZmeas : ∀ F, Z F ↔ QZ (split0K F %ₘ U, split1K F %ₘ U)) :
    probMonicDegK K n (fun F => eventS h F ∧ eventAC (fun j => (L j).evalPoly) C F ∧ Z F) ≤
      probMonicDegK K n (fun F => eventXC h (lcmModK C) F ∧ eventAC (fun j => (L j).evalPoly) C F) *
        probMonicDegK K n Z := by
  rw [← prob_eventXC_and_eventAC_and_coprime_eq h L C hCm hUm hcop h2deg Z QZ hZmeas]
  exact probMonicDegK_mono (fun F ⟨hS, hA, hZ⟩ => ⟨eventS_imp_eventXC h (lcmModK C) F hS, hA, hZ⟩)

/-- Exact local density `ρ_ℓ(C)` modulo `ℓ ^ multK (lcmModK C) ℓ`. -/
noncomputable def localDensityXC {k d : ℕ} (h : Fin k → K[X]) (L : Fin d → AffineForm2K K)
    (C : Fin d → K[X]) (ℓ : K[X]) : ℝ :=
  probModPairK K (ℓ ^ multK (lcmModK C) ℓ)
    (fun r => eventXCLocal h ℓ r ∧ eventACLocal L C ℓ r)

/-- **Patched Lemma 2.5 (Exact Zero-Remainder CRT Product Factorization)**:
Whenever `2 * (lcmModK C).natDegree ≤ n`,
`P(X_C ∧ A_C) = ∏ ℓ ∈ irredSuppK (lcmModK C), ρ_ℓ(C)` identically with zero error! -/
theorem prob_eventXC_and_eventAC_eq_crt_prod {n k d : ℕ}
    (h : Fin k → K[X]) (L : Fin d → AffineForm2K K) (C : Fin d → K[X])
    (hCm : ∀ j, (C j).Monic) (h2M : 2 * (lcmModK C).natDegree ≤ n) :
    probMonicDegK K n (fun F => eventXC h (lcmModK C) F ∧ eventAC (fun j => (L j).evalPoly) C F) =
      ∏ ℓ ∈ irredSuppK (lcmModK C), localDensityXC h L C ℓ := by
  set M := lcmModK C
  have hMm : M.Monic := lcmModK_monic C
  have hCM : ∀ j, C j ∣ M := fun j => dvd_lcmModK (hCm j)
  rw [prob_monicDegK_of_modByMonic hMm h2M
    (fun F => eventXC h M F ∧ eventAC (fun j => (L j).evalPoly) C F)
    (fun r => eventXCMod h M r ∧ eventACMod L C r)
    (fun F => and_congr (eventXC_iff_modByMonic hMm F) (eventAC_iff_modByMonic hCM F))]
  have hMeq : M = ∏ ℓ ∈ irredSuppK M, ℓ ^ multK M ℓ := monic_eq_prod_irredSuppK hMm
  have hmon : ∀ ℓ ∈ irredSuppK M, (ℓ ^ multK M ℓ).Monic :=
    fun ℓ hℓ => (monic_of_mem_irredSuppK hℓ).pow _
  have hcop : ∀ ℓ₁ ∈ irredSuppK M, ∀ ℓ₂ ∈ irredSuppK M, ℓ₁ ≠ ℓ₂ →
      IsCoprime (ℓ₁ ^ multK M ℓ₁) (ℓ₂ ^ multK M ℓ₂) := fun ℓ₁ h1 ℓ₂ h2 hne =>
    (((irreducible_of_mem_irredSuppK h1).coprime_iff_not_dvd.mpr (fun hd =>
      hne (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK h1) (monic_of_mem_irredSuppK h2)
        (prime_of_mem_irredSuppK h1) (prime_of_mem_irredSuppK h2) hd))).pow_left).pow_right
  have hiff : ∀ r : K[X] × K[X],
      (eventXCMod h M r ∧ eventACMod L C r) ↔
      (∀ ℓ ∈ irredSuppK M,
        (eventXCLocal h ℓ (r.1 %ₘ ℓ ^ multK M ℓ, r.2 %ₘ ℓ ^ multK M ℓ) ∧
         eventACLocal L C ℓ (r.1 %ₘ ℓ ^ multK M ℓ, r.2 %ₘ ℓ ^ multK M ℓ))) := by
    intro r
    have hlocal_mod : ∀ ℓ ∈ irredSuppK M,
        (eventXCLocal h ℓ (r.1 %ₘ ℓ ^ multK M ℓ, r.2 %ₘ ℓ ^ multK M ℓ) ↔ eventXCLocal h ℓ r) ∧
        (eventACLocal L C ℓ (r.1 %ₘ ℓ ^ multK M ℓ, r.2 %ₘ ℓ ^ multK M ℓ) ↔ eventACLocal L C ℓ r) := by
      intro ℓ hℓ
      have hepos : 1 ≤ multK M ℓ := multK_pos_of_mem_irredSuppK hℓ
      have hℓ_pow : ℓ ∣ ℓ ^ multK M ℓ := dvd_pow_self ℓ (by omega)
      have hd0 : ℓ ^ multK M ℓ ∣ r.1 - r.1 %ₘ ℓ ^ multK M ℓ := dvd_sub_modByMonic_K r.1 _
      have hd1 : ℓ ^ multK M ℓ ∣ r.2 - r.2 %ₘ ℓ ^ multK M ℓ := dvd_sub_modByMonic_K r.2 _
      constructor
      · unfold eventXCLocal
        refine forall_congr' (fun i => not_congr (and_congr ?_ ?_))
        · have h0 := dvd_trans hℓ_pow hd0
          constructor
          · intro h1; rw [show r.1 + split0K (h i) = (r.1 %ₘ ℓ ^ multK M ℓ + split0K (h i)) + (r.1 - r.1 %ₘ ℓ ^ multK M ℓ) by ring]
            exact dvd_add h1 h0
          · intro h1; rw [show r.1 %ₘ ℓ ^ multK M ℓ + split0K (h i) = (r.1 + split0K (h i)) - (r.1 - r.1 %ₘ ℓ ^ multK M ℓ) by ring]
            exact dvd_sub h1 h0
        · have h1' := dvd_trans hℓ_pow hd1
          constructor
          · intro h1; rw [show r.2 + split1K (h i) = (r.2 %ₘ ℓ ^ multK M ℓ + split1K (h i)) + (r.2 - r.2 %ₘ ℓ ^ multK M ℓ) by ring]
            exact dvd_add h1 h1'
          · intro h1; rw [show r.2 %ₘ ℓ ^ multK M ℓ + split1K (h i) = (r.2 + split1K (h i)) - (r.2 - r.2 %ₘ ℓ ^ multK M ℓ) by ring]
            exact dvd_sub h1 h1'
      · unfold eventACLocal AffineForm2K.evalPair
        refine forall_congr' (fun j => ?_)
        have hle : multK (C j) ℓ ≤ multK M ℓ := by
          rw [multK_lcmModK (monic_of_mem_irredSuppK hℓ) (prime_of_mem_irredSuppK hℓ)]
          exact Finset.le_sup (f := fun i => multK (C i) ℓ) (mem_univ j)
        have hpow_dvd : ℓ ^ multK (C j) ℓ ∣ ℓ ^ multK M ℓ := pow_dvd_pow ℓ hle
        have hdiff : ((L j).α₁ * r.1 + (L j).α₀ * r.2 + (L j).c) -
            ((L j).α₁ * (r.1 %ₘ ℓ ^ multK M ℓ) + (L j).α₀ * (r.2 %ₘ ℓ ^ multK M ℓ) + (L j).c) =
            (L j).α₁ * (r.1 - r.1 %ₘ ℓ ^ multK M ℓ) + (L j).α₀ * (r.2 - r.2 %ₘ ℓ ^ multK M ℓ) := by ring
        have hdd : ℓ ^ multK (C j) ℓ ∣ ((L j).α₁ * r.1 + (L j).α₀ * r.2 + (L j).c) -
            ((L j).α₁ * (r.1 %ₘ ℓ ^ multK M ℓ) + (L j).α₀ * (r.2 %ₘ ℓ ^ multK M ℓ) + (L j).c) := by
          rw [hdiff]; exact dvd_add (dvd_mul_of_dvd_right (dvd_trans hpow_dvd hd0) _)
            (dvd_mul_of_dvd_right (dvd_trans hpow_dvd hd1) _)
        constructor
        · intro h1
          have heq : (L j).α₁ * r.1 + (L j).α₀ * r.2 + (L j).c =
              ((L j).α₁ * (r.1 %ₘ ℓ ^ multK M ℓ) + (L j).α₀ * (r.2 %ₘ ℓ ^ multK M ℓ) + (L j).c) +
              (((L j).α₁ * r.1 + (L j).α₀ * r.2 + (L j).c) -
                ((L j).α₁ * (r.1 %ₘ ℓ ^ multK M ℓ) + (L j).α₀ * (r.2 %ₘ ℓ ^ multK M ℓ) + (L j).c)) := by ring
          rw [heq]; exact dvd_add h1 hdd
        · intro h1
          have heq : (L j).α₁ * (r.1 %ₘ ℓ ^ multK M ℓ) + (L j).α₀ * (r.2 %ₘ ℓ ^ multK M ℓ) + (L j).c =
              ((L j).α₁ * r.1 + (L j).α₀ * r.2 + (L j).c) -
              (((L j).α₁ * r.1 + (L j).α₀ * r.2 + (L j).c) -
                ((L j).α₁ * (r.1 %ₘ ℓ ^ multK M ℓ) + (L j).α₀ * (r.2 %ₘ ℓ ^ multK M ℓ) + (L j).c)) := by ring
          rw [heq]; exact dvd_sub h1 hdd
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
      · have hℓM : ℓ ∈ irredSuppK M := mem_irredSuppK_lcmModK_iff.mpr ⟨j, hℓ⟩
        exact (hlocal_mod ℓ hℓM).2.mp (hall ℓ hℓM).2 j
  have hrew : probModPairK K M (fun r => eventXCMod h M r ∧ eventACMod L C r) =
      probModPairK K (∏ ℓ ∈ irredSuppK M, ℓ ^ multK M ℓ)
        (fun r => ∀ ℓ ∈ irredSuppK M,
          eventXCLocal h ℓ (r.1 %ₘ ℓ ^ multK M ℓ, r.2 %ₘ ℓ ^ multK M ℓ) ∧
          eventACLocal L C ℓ (r.1 %ₘ ℓ ^ multK M ℓ, r.2 %ₘ ℓ ^ multK M ℓ)) := by
    have h1 : probModPairK K M (fun r => eventXCMod h M r ∧ eventACMod L C r) =
        probModPairK K M (fun r => ∀ ℓ ∈ irredSuppK M,
          eventXCLocal h ℓ (r.1 %ₘ ℓ ^ multK M ℓ, r.2 %ₘ ℓ ^ multK M ℓ) ∧
          eventACLocal L C ℓ (r.1 %ₘ ℓ ^ multK M ℓ, r.2 %ₘ ℓ ^ multK M ℓ)) :=
      probModPairK_congr hiff
    rw [h1]
    exact congrArg (fun P => probModPairK K P (fun r => ∀ ℓ ∈ irredSuppK M,
      eventXCLocal h ℓ (r.1 %ₘ ℓ ^ multK M ℓ, r.2 %ₘ ℓ ^ multK M ℓ) ∧
      eventACLocal L C ℓ (r.1 %ₘ ℓ ^ multK M ℓ, r.2 %ₘ ℓ ^ multK M ℓ))) hMeq
  rw [hrew]
  exact probModPairK_finset_prod (irredSuppK M) (fun ℓ => ℓ ^ multK M ℓ) hmon hcop
    (fun ℓ r => eventXCLocal h ℓ r ∧ eventACLocal L C ℓ r)

/-! ### Local Linear-Algebra Bounds mod `ℓ^e` (1-Form, 2-Form Cramer, & 3×3 + `X_C` Exclusion) -/

omit [CharP K 2] in
theorem card_affine_form_dvd_pow_eq {ℓ : K[X]} (hℓm : ℓ.Monic) (hℓ : Irreducible ℓ)
    {e v : ℕ} (hve : v ≤ e) (L : AffineForm2K K)
    (hprim : ¬ (ℓ ∣ L.α₁) ∨ ¬ (ℓ ∣ L.α₀)) :
    ((univ : Finset (degreeLT K (ℓ ^ e).natDegree × degreeLT K (ℓ ^ e).natDegree)).filter
      (fun r => ℓ ^ v ∣ L.evalPair (r.1.1, r.2.1))).card =
      qK K ^ (2 * e * ℓ.natDegree - v * ℓ.natDegree) := by
  have hMe : (ℓ ^ e).Monic := hℓm.pow e
  have hMv : (ℓ ^ v).Monic := hℓm.pow v
  have hdege : (ℓ ^ e).natDegree = e * ℓ.natDegree := hℓm.natDegree_pow e
  have hdegv : (ℓ ^ v).natDegree = v * ℓ.natDegree := hℓm.natDegree_pow v
  have hle : (ℓ ^ v).natDegree ≤ (ℓ ^ e).natDegree := by
    rw [hdege, hdegv]; exact Nat.mul_le_mul_right _ hve
  have hsolve : ∀ (a : K[X]), ¬ (ℓ ∣ a) → ∀ (b : K[X]),
      ((univ : Finset (degreeLT K (ℓ ^ e).natDegree)).filter
        (fun x => ℓ ^ v ∣ a * x.1 + b)).card = qK K ^ ((ℓ ^ e).natDegree - (ℓ ^ v).natDegree) := by
    intro a ha b
    have hcop : IsCoprime a (ℓ ^ v) :=
      (hℓ.coprime_iff_not_dvd.mpr ha).symm.pow_right
    set ainv := bezoutCofK a (ℓ ^ v)
    have hinv : ℓ ^ v ∣ a * ainv - 1 := bezoutCofK_spec hcop
    let r0 : degreeLT K (ℓ ^ v).natDegree :=
      ⟨(-ainv * b) %ₘ ℓ ^ v, modByMonic_mem_degreeLTK hMv _⟩
    have hiff : ∀ x : degreeLT K (ℓ ^ e).natDegree,
        (ℓ ^ v ∣ a * x.1 + b) ↔ x.1 %ₘ ℓ ^ v = r0.1 := by
      intro x
      constructor
      · intro hd
        apply modByMonic_eq_of_dvd_sub_K hMv
        have heq : x.1 - (-ainv * b) = ainv * (a * x.1 + b) - (a * ainv - 1) * x.1 := by ring
        rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_left hinv _)
      · intro hmod
        have hd1 : ℓ ^ v ∣ x.1 - r0.1 := by rw [← hmod]; exact dvd_sub_modByMonic_K x.1 (ℓ ^ v)
        have hd2 : ℓ ^ v ∣ (-ainv * b) - r0.1 := dvd_sub_modByMonic_K (-ainv * b) (ℓ ^ v)
        have hd3 : ℓ ^ v ∣ x.1 + ainv * b := by
          have heq : x.1 + ainv * b = (x.1 - r0.1) - ((-ainv * b) - r0.1) := by ring
          rw [heq]; exact dvd_sub hd1 hd2
        have heq : a * x.1 + b = a * (x.1 + ainv * b) - (a * ainv - 1) * b := by ring
        rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hd3 a) (dvd_mul_of_dvd_left hinv b)
    have hset : (univ : Finset (degreeLT K (ℓ ^ e).natDegree)).filter
        (fun x => ℓ ^ v ∣ a * x.1 + b) =
        (univ : Finset (degreeLT K (ℓ ^ e).natDegree)).filter
          (fun x => x.1 %ₘ ℓ ^ v = r0.1) := by
      ext x; simp only [mem_filter, mem_univ, true_and]; exact hiff x
    rw [hset]
    exact card_degreeLTK_modByMonic_eq hMv hle r0
  rcases hprim with h1 | h0
  · rw [card_eq_sum_ones]
    have hsum : (∑ r ∈ (univ : Finset (degreeLT K (ℓ ^ e).natDegree × degreeLT K (ℓ ^ e).natDegree)).filter
        (fun r => ℓ ^ v ∣ L.evalPair (r.1.1, r.2.1)), 1) =
        ∑ r₁ : degreeLT K (ℓ ^ e).natDegree,
          ((univ : Finset (degreeLT K (ℓ ^ e).natDegree)).filter
            (fun r₀ => ℓ ^ v ∣ L.α₁ * r₀.1 + (L.α₀ * r₁.1 + L.c))).card := by
      rw [Finset.sum_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl (fun r₁ _ => ?_)
      rw [card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun r₀ _ => ?_)
      simp only [AffineForm2K.evalPair, add_assoc]
    rw [hsum]
    simp_rw [hsolve L.α₁ h1]
    rw [Finset.sum_const, card_univ, card_degreeLTK, smul_eq_mul, ← pow_add]
    congr 1; rw [hdege, hdegv]
    have hle' : v * ℓ.natDegree ≤ e * ℓ.natDegree := Nat.mul_le_mul_right _ hve
    have h2e : 2 * e * ℓ.natDegree = e * ℓ.natDegree + e * ℓ.natDegree := by ring
    omega
  · rw [card_eq_sum_ones]
    have hsum : (∑ r ∈ (univ : Finset (degreeLT K (ℓ ^ e).natDegree × degreeLT K (ℓ ^ e).natDegree)).filter
        (fun r => ℓ ^ v ∣ L.evalPair (r.1.1, r.2.1)), 1) =
        ∑ r₀ : degreeLT K (ℓ ^ e).natDegree,
          ((univ : Finset (degreeLT K (ℓ ^ e).natDegree)).filter
            (fun r₁ => ℓ ^ v ∣ L.α₀ * r₁.1 + (L.α₁ * r₀.1 + L.c))).card := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun r₀ _ => ?_)
      rw [card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun r₁ _ => ?_)
      have hcomm : L.α₁ * r₀.1 + L.α₀ * r₁.1 + L.c = L.α₀ * r₁.1 + (L.α₁ * r₀.1 + L.c) := by ring
      simp only [AffineForm2K.evalPair, hcomm]
    rw [hsum]
    simp_rw [hsolve L.α₀ h0]
    rw [Finset.sum_const, card_univ, card_degreeLTK, smul_eq_mul, ← pow_add]
    congr 1; rw [hdege, hdegv]
    have hle' : v * ℓ.natDegree ≤ e * ℓ.natDegree := Nat.mul_le_mul_right _ hve
    have h2e : 2 * e * ℓ.natDegree = e * ℓ.natDegree + e * ℓ.natDegree := by ring
    omega

theorem card_two_affine_forms_dvd_pow_eq {ℓ : K[X]} (hℓm : ℓ.Monic) (hℓ : Irreducible ℓ)
    {e v₁ v₂ : ℕ} (hv1 : v₁ ≤ e) (hv2 : v₂ ≤ e)
    (L₁ L₂ : AffineForm2K K) (hdet : ¬ (ℓ ∣ L₁.det2 L₂)) :
    ((univ : Finset (degreeLT K (ℓ ^ e).natDegree × degreeLT K (ℓ ^ e).natDegree)).filter
      (fun r => ℓ ^ v₁ ∣ L₁.evalPair (r.1.1, r.2.1) ∧ ℓ ^ v₂ ∣ L₂.evalPair (r.1.1, r.2.1))).card =
      qK K ^ (2 * e * ℓ.natDegree - v₁ * ℓ.natDegree - v₂ * ℓ.natDegree) := by
  set M := ℓ ^ e
  have hMm : M.Monic := hℓm.pow e
  have hdege : M.natDegree = e * ℓ.natDegree := hℓm.natDegree_pow e
  have hMv1 : (ℓ ^ v₁).Monic := hℓm.pow v₁
  have hMv2 : (ℓ ^ v₂).Monic := hℓm.pow v₂
  have hle1 : (ℓ ^ v₁).natDegree ≤ M.natDegree := by
    rw [hdege, hℓm.natDegree_pow]; exact Nat.mul_le_mul_right _ hv1
  have hle2 : (ℓ ^ v₂).natDegree ≤ M.natDegree := by
    rw [hdege, hℓm.natDegree_pow]; exact Nat.mul_le_mul_right _ hv2
  set Δ := L₁.det2 L₂
  have hcop : IsCoprime Δ M := (hℓ.coprime_iff_not_dvd.mpr hdet).symm.pow_right
  set Δinv := bezoutCofK Δ M
  have hΔinv : M ∣ Δ * Δinv - 1 := bezoutCofK_spec hcop
  let fwd : degreeLT K M.natDegree × degreeLT K M.natDegree →
      degreeLT K M.natDegree × degreeLT K M.natDegree :=
    fun r => (⟨L₁.evalPair (r.1.1, r.2.1) %ₘ M, modByMonic_mem_degreeLTK hMm _⟩,
              ⟨L₂.evalPair (r.1.1, r.2.1) %ₘ M, modByMonic_mem_degreeLTK hMm _⟩)
  let bwd : degreeLT K M.natDegree × degreeLT K M.natDegree →
      degreeLT K M.natDegree × degreeLT K M.natDegree :=
    fun y => (⟨(Δinv * (L₂.α₀ * (y.1.1 + L₁.c) + L₁.α₀ * (y.2.1 + L₂.c))) %ₘ M, modByMonic_mem_degreeLTK hMm _⟩,
              ⟨(Δinv * (L₂.α₁ * (y.1.1 + L₁.c) + L₁.α₁ * (y.2.1 + L₂.c))) %ₘ M, modByMonic_mem_degreeLTK hMm _⟩)
  have htwo : (2 : K[X]) = 0 := two_eq_zero_polyK
  have hleft : ∀ r, bwd (fwd r) = r := by
    intro ⟨a, b⟩
    have hd1 : M ∣ L₁.evalPair (a.1, b.1) %ₘ M - L₁.evalPair (a.1, b.1) := by
      simpa [neg_sub] using dvd_neg.mpr (dvd_sub_modByMonic_K (L₁.evalPair (a.1, b.1)) M)
    have hd2 : M ∣ L₂.evalPair (a.1, b.1) %ₘ M - L₂.evalPair (a.1, b.1) := by
      simpa [neg_sub] using dvd_neg.mpr (dvd_sub_modByMonic_K (L₂.evalPair (a.1, b.1)) M)
    apply Prod.ext <;> apply Subtype.ext <;> dsimp only [bwd, fwd]
    · conv_rhs => rw [← modByMonic_eq_self_of_mem_degreeLTK hMm a.2]
      apply modByMonic_eq_of_dvd_sub_K hMm
      have hcalc : Δinv * (L₂.α₀ * (L₁.evalPair (a.1, b.1) %ₘ M + L₁.c) +
            L₁.α₀ * (L₂.evalPair (a.1, b.1) %ₘ M + L₂.c)) - a.1 =
          Δinv * L₂.α₀ * (L₁.evalPair (a.1, b.1) %ₘ M - L₁.evalPair (a.1, b.1)) +
          Δinv * L₁.α₀ * (L₂.evalPair (a.1, b.1) %ₘ M - L₂.evalPair (a.1, b.1)) +
          (Δ * Δinv - 1) * a.1 +
          (2 : K[X]) * (Δinv * (L₁.α₀ * L₂.α₀ * b.1 + L₂.α₀ * L₁.c + L₁.α₀ * L₂.c)) := by
        dsimp only [Δ, AffineForm2K.det2, AffineForm2K.evalPair]; ring
      rw [hcalc, htwo, zero_mul, add_zero]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _))
        (dvd_mul_of_dvd_left hΔinv _)
    · conv_rhs => rw [← modByMonic_eq_self_of_mem_degreeLTK hMm b.2]
      apply modByMonic_eq_of_dvd_sub_K hMm
      have hcalc : Δinv * (L₂.α₁ * (L₁.evalPair (a.1, b.1) %ₘ M + L₁.c) +
            L₁.α₁ * (L₂.evalPair (a.1, b.1) %ₘ M + L₂.c)) - b.1 =
          Δinv * L₂.α₁ * (L₁.evalPair (a.1, b.1) %ₘ M - L₁.evalPair (a.1, b.1)) +
          Δinv * L₁.α₁ * (L₂.evalPair (a.1, b.1) %ₘ M - L₂.evalPair (a.1, b.1)) +
          (Δ * Δinv - 1) * b.1 +
          (2 : K[X]) * (Δinv * (L₁.α₁ * L₂.α₁ * a.1 + L₂.α₁ * L₁.c + L₁.α₁ * L₂.c)) := by
        dsimp only [Δ, AffineForm2K.det2, AffineForm2K.evalPair]; ring
      rw [hcalc, htwo, zero_mul, add_zero]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _))
        (dvd_mul_of_dvd_left hΔinv _)
  have hright : ∀ y, fwd (bwd y) = y := by
    intro ⟨y₁, y₂⟩
    set x₁ := Δinv * (L₂.α₀ * (y₁.1 + L₁.c) + L₁.α₀ * (y₂.1 + L₂.c))
    set x₂ := Δinv * (L₂.α₁ * (y₁.1 + L₁.c) + L₁.α₁ * (y₂.1 + L₂.c))
    have hd1 : M ∣ x₁ %ₘ M - x₁ := by simpa [neg_sub] using dvd_neg.mpr (dvd_sub_modByMonic_K x₁ M)
    have hd2 : M ∣ x₂ %ₘ M - x₂ := by simpa [neg_sub] using dvd_neg.mpr (dvd_sub_modByMonic_K x₂ M)
    apply Prod.ext <;> apply Subtype.ext <;> dsimp only [fwd, bwd]
    · conv_rhs => rw [← modByMonic_eq_self_of_mem_degreeLTK hMm y₁.2]
      apply modByMonic_eq_of_dvd_sub_K hMm
      have hcalc : L₁.evalPair (x₁ %ₘ M, x₂ %ₘ M) - y₁.1 =
          L₁.α₁ * (x₁ %ₘ M - x₁) + L₁.α₀ * (x₂ %ₘ M - x₂) +
          (Δ * Δinv - 1) * (y₁.1 + L₁.c) +
          (2 : K[X]) * (Δinv * L₁.α₁ * L₁.α₀ * (y₂.1 + L₂.c) + L₁.c) := by
        dsimp only [x₁, x₂, Δ, AffineForm2K.det2, AffineForm2K.evalPair]; ring
      rw [hcalc, htwo, zero_mul, add_zero]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _))
        (dvd_mul_of_dvd_left hΔinv _)
    · conv_rhs => rw [← modByMonic_eq_self_of_mem_degreeLTK hMm y₂.2]
      apply modByMonic_eq_of_dvd_sub_K hMm
      have hcalc : L₂.evalPair (x₁ %ₘ M, x₂ %ₘ M) - y₂.1 =
          L₂.α₁ * (x₁ %ₘ M - x₁) + L₂.α₀ * (x₂ %ₘ M - x₂) +
          (Δ * Δinv - 1) * (y₂.1 + L₂.c) +
          (2 : K[X]) * (Δinv * L₂.α₁ * L₂.α₀ * (y₁.1 + L₁.c) + L₂.c) := by
        dsimp only [x₁, x₂, Δ, AffineForm2K.det2, AffineForm2K.evalPair]; ring
      rw [hcalc, htwo, zero_mul, add_zero]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _))
        (dvd_mul_of_dvd_left hΔinv _)
  have hmod_dvd : ∀ {v : ℕ}, v ≤ e → ∀ p : K[X], (ℓ ^ v ∣ p) ↔ (ℓ ^ v ∣ p %ₘ M) := by
    intro v hv p
    have hlvM : ℓ ^ v ∣ M := pow_dvd_pow ℓ hv
    have hd : ℓ ^ v ∣ p - p %ₘ M := dvd_trans hlvM (dvd_sub_modByMonic_K p M)
    constructor
    · intro h1; rw [show p %ₘ M = p - (p - p %ₘ M) by ring]; exact dvd_sub h1 hd
    · intro h1; rw [show p = p %ₘ M + (p - p %ₘ M) by ring]; exact dvd_add h1 hd
  have hbij : ((univ : Finset (degreeLT K M.natDegree × degreeLT K M.natDegree)).filter
      (fun r => ℓ ^ v₁ ∣ L₁.evalPair (r.1.1, r.2.1) ∧ ℓ ^ v₂ ∣ L₂.evalPair (r.1.1, r.2.1))).card =
      (((univ : Finset (degreeLT K M.natDegree)).filter (fun y => y.1 %ₘ ℓ ^ v₁ = 0)) ×ˢ
       ((univ : Finset (degreeLT K M.natDegree)).filter (fun y => y.1 %ₘ ℓ ^ v₂ = 0))).card := by
    refine card_bij (fun r _ => fwd r) ?_ ?_ ?_
    · intro r hr
      obtain ⟨h1, h2⟩ := (mem_filter.mp hr).2
      refine Finset.mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
        mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      · exact (Polynomial.modByMonic_eq_zero_iff_dvd hMv1).mpr ((hmod_dvd hv1 _).mp h1)
      · exact (Polynomial.modByMonic_eq_zero_iff_dvd hMv2).mpr ((hmod_dvd hv2 _).mp h2)
    · intro r₁ _ r₂ _ heq
      have := congrArg bwd heq; rwa [hleft, hleft] at this
    · intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
      refine ⟨bwd y, mem_filter.mpr ⟨mem_univ _, ?_⟩, hright y⟩
      have h1 := (Polynomial.modByMonic_eq_zero_iff_dvd hMv1).mp (mem_filter.mp hy1).2
      have h2 := (Polynomial.modByMonic_eq_zero_iff_dvd hMv2).mp (mem_filter.mp hy2).2
      have hf1 : (fwd (bwd y)).1 = y.1 := congrArg Prod.fst (hright y)
      have hf2 : (fwd (bwd y)).2 = y.2 := congrArg Prod.snd (hright y)
      exact ⟨(hmod_dvd hv1 _).mpr (by rwa [show (L₁.evalPair ((bwd y).1.1, (bwd y).2.1)) %ₘ M = y.1.1 from congrArg Subtype.val hf1]),
        (hmod_dvd hv2 _).mpr (by rwa [show (L₂.evalPair ((bwd y).1.1, (bwd y).2.1)) %ₘ M = y.2.1 from congrArg Subtype.val hf2])⟩
  rw [hbij, card_product]
  have hz1 : ((univ : Finset (degreeLT K M.natDegree)).filter (fun y => y.1 %ₘ ℓ ^ v₁ = 0)).card =
      qK K ^ (M.natDegree - (ℓ ^ v₁).natDegree) :=
    card_degreeLTK_modByMonic_eq hMv1 hle1 ⟨0, Submodule.zero_mem _⟩
  have hz2 : ((univ : Finset (degreeLT K M.natDegree)).filter (fun y => y.1 %ₘ ℓ ^ v₂ = 0)).card =
      qK K ^ (M.natDegree - (ℓ ^ v₂).natDegree) :=
    card_degreeLTK_modByMonic_eq hMv2 hle2 ⟨0, Submodule.zero_mem _⟩
  rw [hz1, hz2, ← pow_add]
  congr 1; rw [hdege, hℓm.natDegree_pow, hℓm.natDegree_pow]
  have h1 : v₁ * ℓ.natDegree ≤ e * ℓ.natDegree := Nat.mul_le_mul_right _ hv1
  have h2 : v₂ * ℓ.natDegree ≤ e * ℓ.natDegree := Nat.mul_le_mul_right _ hv2
  have h2e : 2 * e * ℓ.natDegree = e * ℓ.natDegree + e * ℓ.natDegree := by ring
  omega

/-- **Patched Lemma 2.5(1) Local Bound (2-Form Cramer Bound)**:
For any two distinct forms `j₁ ≠ j₂` with `¬ (ℓ ∣ (L j₁).det2 (L j₂))`,
`localDensityXC h L C ℓ ≤ (qK K : ℝ) ^ (-(((multK (C j₁) ℓ + multK (C j₂) ℓ) * ℓ.natDegree : ℕ) : ℤ))`. -/
theorem localDensityXC_le_two_form {k d : ℕ} (h : Fin k → K[X]) (L : Fin d → AffineForm2K K)
    (C : Fin d → K[X]) {ℓ : K[X]} (hℓm : ℓ.Monic) (hℓ : Irreducible ℓ)
    {j₁ j₂ : Fin d} (hdet : ¬ (ℓ ∣ (L j₁).det2 (L j₂))) :
    localDensityXC h L C ℓ ≤
      (qK K : ℝ) ^ (-(((multK (C j₁) ℓ + multK (C j₂) ℓ) * ℓ.natDegree : ℕ) : ℤ)) := by
  have hPr : Prime ℓ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hℓ
  set e := multK (lcmModK C) ℓ
  have hv1 : multK (C j₁) ℓ ≤ e := by
    dsimp only [e]; rw [multK_lcmModK hℓm hPr]
    exact Finset.le_sup (f := fun i => multK (C i) ℓ) (mem_univ j₁)
  have hv2 : multK (C j₂) ℓ ≤ e := by
    dsimp only [e]; rw [multK_lcmModK hℓm hPr]
    exact Finset.le_sup (f := fun i => multK (C i) ℓ) (mem_univ j₂)
  have hstep1 : localDensityXC h L C ℓ ≤
      probModPairK K (ℓ ^ e) (fun r => ℓ ^ multK (C j₁) ℓ ∣ (L j₁).evalPair r ∧ ℓ ^ multK (C j₂) ℓ ∣ (L j₂).evalPair r) :=
    probModPairK_mono (fun r ⟨_, hA⟩ => ⟨hA j₁, hA j₂⟩)
  refine hstep1.trans_eq ?_
  rw [probModPairK_eq_div (M := ℓ ^ e), card_two_affine_forms_dvd_pow_eq hℓm hℓ hv1 hv2 (L j₁) (L j₂) hdet,
    Nat.cast_pow, hℓm.natDegree_pow e, zpow_neg, zpow_natCast]
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  rw [div_eq_iff (pow_ne_zero _ hqpos.ne'), eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hqpos.ne'),
    ← pow_add]
  congr 1
  have h1 : (multK (C j₁) ℓ + multK (C j₂) ℓ) * ℓ.natDegree =
      multK (C j₁) ℓ * ℓ.natDegree + multK (C j₂) ℓ * ℓ.natDegree := add_mul _ _ _
  have h2 : multK (C j₁) ℓ * ℓ.natDegree ≤ e * ℓ.natDegree := Nat.mul_le_mul_right _ hv1
  have h3 : multK (C j₂) ℓ * ℓ.natDegree ≤ e * ℓ.natDegree := Nat.mul_le_mul_right _ hv2
  have h2e : 2 * e * ℓ.natDegree = e * ℓ.natDegree + e * ℓ.natDegree := by ring
  omega

theorem localDensityXC_le_one_form {k d : ℕ} (h : Fin k → K[X]) (L : Fin d → AffineForm2K K)
    (C : Fin d → K[X]) {ℓ : K[X]} (hℓm : ℓ.Monic) (hℓ : Irreducible ℓ)
    {j₁ : Fin d} (hprim : ¬ (ℓ ∣ (L j₁).α₁) ∨ ¬ (ℓ ∣ (L j₁).α₀)) :
    localDensityXC h L C ℓ ≤
      (qK K : ℝ) ^ (-((multK (C j₁) ℓ * ℓ.natDegree : ℕ) : ℤ)) := by
  have hPr : Prime ℓ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hℓ
  set e := multK (lcmModK C) ℓ
  have hv1 : multK (C j₁) ℓ ≤ e := by
    dsimp only [e]; rw [multK_lcmModK hℓm hPr]
    exact Finset.le_sup (f := fun i => multK (C i) ℓ) (mem_univ j₁)
  have hstep1 : localDensityXC h L C ℓ ≤
      probModPairK K (ℓ ^ e) (fun r => ℓ ^ multK (C j₁) ℓ ∣ (L j₁).evalPair r) :=
    probModPairK_mono (fun r ⟨_, hA⟩ => hA j₁)
  refine hstep1.trans_eq ?_
  rw [probModPairK_eq_div (M := ℓ ^ e), card_affine_form_dvd_pow_eq hℓm hℓ hv1 (L j₁) hprim,
    Nat.cast_pow, hℓm.natDegree_pow e, zpow_neg, zpow_natCast]
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  rw [div_eq_iff (pow_ne_zero _ hqpos.ne'), eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hqpos.ne'),
    ← pow_add]
  congr 1
  have h2 : multK (C j₁) ℓ * ℓ.natDegree ≤ e * ℓ.natDegree := Nat.mul_le_mul_right _ hv1
  have h2e : 2 * e * ℓ.natDegree = e * ℓ.natDegree + e * ℓ.natDegree := by ring
  omega

/-- **Patched Lemma 2.5(2) 3×3 + `X_C` Exclusion**:
If three distinct forms `j₁, j₂, j₃` all satisfy `1 ≤ multK (C j) ℓ`, and `ℓ` divides
none of the pairwise `2×2` determinants `axisDet (π a) (π b)` (`a ≠ b`) nor any `3×3`
determinant `axis3x3Det (π a) (π b) (π c) (h (idx a)) (h (idx b)) (h (idx c))` (for
pairwise distinct shifts), then `localDensityXC = 0`! -/
theorem localDensityXC_eq_zero_of_three_dvd {k d : ℕ}
    (h : Fin k → K[X]) (π : Fin d → K[X]) (idx : Fin d → Fin k) (C : Fin d → K[X])
    {ℓ : K[X]} (hℓ : Irreducible ℓ)
    (hdet2 : ∀ a b : Fin d, a ≠ b → ¬ (ℓ ∣ axisDet (π a) (π b)))
    (hdet3 : ∀ a b c : Fin d, a ≠ b → a ≠ c → b ≠ c →
      idx a ≠ idx b → idx a ≠ idx c → idx b ≠ idx c →
      ¬ (ℓ ∣ axis3x3Det (π a) (π b) (π c) (h (idx a)) (h (idx b)) (h (idx c))))
    {j₁ j₂ j₃ : Fin d} (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃)
    (hv1 : 1 ≤ multK (C j₁) ℓ) (hv2 : 1 ≤ multK (C j₂) ℓ) (hv3 : 1 ≤ multK (C j₃) ℓ) :
    localDensityXC h (fun j => axisForm2K (π j) (h (idx j))) C ℓ = 0 := by
  have hPr : Prime ℓ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hℓ
  unfold localDensityXC
  apply probModPairK_eq_zero_of_forall_not
  intro r ⟨hX, hA⟩
  let F : K[X] := r.1.1 ^ 2 + Polynomial.X * r.2.1 ^ 2
  have hsp0 : split0K F = r.1.1 := split0K_frob r.1.1 r.2.1
  have hsp1 : split1K F = r.2.1 := split1K_frob r.1.1 r.2.1
  have hdvd : ∀ j ∈ ({j₁, j₂, j₃} : Finset (Fin d)), ℓ ∣ axisD (π j) (F + h (idx j)) := by
    intro j hj
    have hv : 1 ≤ multK (C j) ℓ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> assumption
    have h1 := dvd_trans (dvd_pow_self ℓ (by omega)) (hA j)
    have hev : (axisForm2K (π j) (h (idx j))).evalPair (r.1.1, r.2.1) =
        axisD (π j) (F + h (idx j)) := by
      rw [← hsp0, ← hsp1]; exact axisForm2K_evalPoly (π j) (h (idx j)) F
    rwa [← hev]
  have hpair_contra : ∀ a b : Fin d, a ≠ b → idx a = idx b →
      ℓ ∣ axisD (π a) (F + h (idx a)) → ℓ ∣ axisD (π b) (F + h (idx b)) → False := by
    intro a b hab hidx ha hb
    rw [← hidx] at hb
    have htwo : (2 : K[X]) = 0 := two_eq_zero_polyK
    have heq0 : axisDet (π a) (π b) * (split0K F + split0K (h (idx a))) =
        split0K (π b) * axisD (π a) (F + h (idx a)) +
        split0K (π a) * axisD (π b) (F + h (idx a)) -
        (2 : K[X]) * (split0K (π a) * split0K (π b) * (split1K F + split1K (h (idx a)))) := by
      unfold axisDet; simp only [axisD_eq, split0K_add, split1K_add]; ring
    have heq1 : axisDet (π a) (π b) * (split1K F + split1K (h (idx a))) =
        split1K (π b) * axisD (π a) (F + h (idx a)) +
        split1K (π a) * axisD (π b) (F + h (idx a)) -
        (2 : K[X]) * (split1K (π a) * split1K (π b) * (split0K F + split0K (h (idx a)))) := by
      unfold axisDet; simp only [axisD_eq, split0K_add, split1K_add]; ring
    rw [htwo, zero_mul, sub_zero] at heq0 heq1
    have hℓ0 : ℓ ∣ split0K F + split0K (h (idx a)) := by
      have hm : ℓ ∣ axisDet (π a) (π b) * (split0K F + split0K (h (idx a))) := by
        rw [heq0]; exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)
      exact (hPr.dvd_or_dvd hm).resolve_left (hdet2 a b hab)
    have hℓ1 : ℓ ∣ split1K F + split1K (h (idx a)) := by
      have hm : ℓ ∣ axisDet (π a) (π b) * (split1K F + split1K (h (idx a))) := by
        rw [heq1]; exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)
      exact (hPr.dvd_or_dvd hm).resolve_left (hdet2 a b hab)
    rw [hsp0] at hℓ0; rw [hsp1] at hℓ1
    exact hX (idx a) ⟨hℓ0, hℓ1⟩
  have hd1 := hdvd j₁ (by simp)
  have hd2 := hdvd j₂ (by simp)
  have hd3 := hdvd j₃ (by simp)
  by_cases hi12 : idx j₁ = idx j₂
  · exact hpair_contra j₁ j₂ h12 hi12 hd1 hd2
  · by_cases hi13 : idx j₁ = idx j₃
    · exact hpair_contra j₁ j₃ h13 hi13 hd1 hd3
    · by_cases hi23 : idx j₂ = idx j₃
      · exact hpair_contra j₂ j₃ h23 hi23 hd2 hd3
      · apply hdet3 j₁ j₂ j₃ h12 h13 h23 hi12 hi13 hi23
        rw [axis3x3Det_eq_linear_comb (π j₁) (π j₂) (π j₃) F (h (idx j₁)) (h (idx j₂)) (h (idx j₃))]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _))
          (dvd_mul_of_dvd_right hd3 _)

private theorem finset_prod_zpow_qK {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, (qK K : ℝ) ^ (f i)) = (qK K : ℝ) ^ (∑ i ∈ s, f i) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hqpos.ne']

/-- **Patched Lemma 2.5(2) Global Cofactor Density Bound**:
Under the `2×2` and `3×3` determinant exclusion conditions (for all primes `ℓ ∣ lcmModK C`),
when `2 * (lcmModK C).natDegree ≤ n`, we have the sharp bound
`P(X_C ∧ A_C) ≤ ∏ j : Fin d, (qK K : ℝ) ^ (-((C j).natDegree : ℤ))`! -/
theorem prob_eventXC_and_eventAC_le_inv_prod_3x3 {n k d : ℕ}
    (h : Fin k → K[X]) (π : Fin d → K[X]) (idx : Fin d → Fin k) (C : Fin d → K[X])
    (hCm : ∀ j, (C j).Monic) (hπirr : ∀ j, Irreducible (π j))
    (h2M : 2 * (lcmModK C).natDegree ≤ n)
    (hdet2 : ∀ ℓ ∈ irredSuppK (lcmModK C), ∀ a b : Fin d, a ≠ b → ¬ (ℓ ∣ axisDet (π a) (π b)))
    (hdet3 : ∀ ℓ ∈ irredSuppK (lcmModK C), ∀ a b c : Fin d, a ≠ b → a ≠ c → b ≠ c →
      idx a ≠ idx b → idx a ≠ idx c → idx b ≠ idx c →
      ¬ (ℓ ∣ axis3x3Det (π a) (π b) (π c) (h (idx a)) (h (idx b)) (h (idx c)))) :
    probMonicDegK K n (fun F => eventXC h (lcmModK C) F ∧
        eventAC (fun j => (axisForm2K (π j) (h (idx j))).evalPoly) C F) ≤
      ∏ j : Fin d, (qK K : ℝ) ^ (-((C j).natDegree : ℤ)) := by
  set L : Fin d → AffineForm2K K := fun j => axisForm2K (π j) (h (idx j))
  rw [prob_eventXC_and_eventAC_eq_crt_prod h L C hCm h2M]
  have hloc : ∀ ℓ ∈ irredSuppK (lcmModK C),
      localDensityXC h L C ℓ ≤
        (qK K : ℝ) ^ (-(((∑ j : Fin d, multK (C j) ℓ) * ℓ.natDegree : ℕ) : ℤ)) := by
    intro ℓ hℓ
    have hℓm := monic_of_mem_irredSuppK hℓ
    have hℓi := irreducible_of_mem_irredSuppK hℓ
    set S := (univ : Finset (Fin d)).filter (fun j => 1 ≤ multK (C j) ℓ)
    have hsum_eq : ∑ j : Fin d, multK (C j) ℓ = ∑ j ∈ S, multK (C j) ℓ := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => 1 ≤ multK (C j) ℓ)]
      have hz : ∑ j ∈ univ.filter (fun j => ¬ 1 ≤ multK (C j) ℓ), multK (C j) ℓ = 0 :=
        Finset.sum_eq_zero (fun j hj => by have := (mem_filter.mp hj).2; omega)
      rw [hz, add_zero]
    by_cases hcard3 : 3 ≤ S.card
    · obtain ⟨j₁, hj1, j₂, hj2, j₃, hj3, h12, h13, h23⟩ := Finset.two_lt_card.mp (by omega : 2 < S.card)
      rw [localDensityXC_eq_zero_of_three_dvd h π idx C hℓi (hdet2 ℓ hℓ) (hdet3 ℓ hℓ)
        h12 h13 h23 (mem_filter.mp hj1).2 (mem_filter.mp hj2).2
        (mem_filter.mp hj3).2]
      exact zpow_nonneg (qK_cast_pos (K := K)).le _
    · push Not at hcard3
      have hcard_le2 : S.card ≤ 2 := by omega
      rcases Nat.lt_or_eq_of_le hcard_le2 with hlt2 | hcard2
      · rcases Nat.eq_zero_or_pos S.card with h0 | hpos
        · have hS0 : S = ∅ := card_eq_zero.mp h0
          rw [hsum_eq, hS0, Finset.sum_empty, zero_mul, Nat.cast_zero, neg_zero, zpow_zero]
          exact probModPairK_le_one _ _
        · have hcard1 : S.card = 1 := by omega
          obtain ⟨j₁, hSj1⟩ := card_eq_one.mp hcard1
          rw [hsum_eq, hSj1, Finset.sum_singleton]
          have hprim : ¬ (ℓ ∣ (L j₁).α₁) ∨ ¬ (ℓ ∣ (L j₁).α₀) := by
            by_contra hboth; push Not at hboth
            have hsq : ℓ ^ 2 ∣ π j₁ := (irred_sq_dvd_iff_splits hℓi).mpr ⟨hboth.2, hboth.1⟩
            exact hℓi.not_isUnit ((hπirr j₁).squarefree ℓ (by rwa [← sq]))
          exact localDensityXC_le_one_form h L C hℓm hℓi hprim
      · obtain ⟨j₁, j₂, h12, hS12⟩ := card_eq_two.mp hcard2
        rw [hsum_eq, hS12, Finset.sum_pair h12]
        have hdet' : ¬ (ℓ ∣ (L j₁).det2 (L j₂)) := by
          dsimp only [L]; rw [axisForm2K_det2]; exact hdet2 ℓ hℓ j₁ j₂ h12
        exact localDensityXC_le_two_form h L C hℓm hℓi hdet'
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hprod_le : (∏ ℓ ∈ irredSuppK (lcmModK C), localDensityXC h L C ℓ) ≤
      ∏ ℓ ∈ irredSuppK (lcmModK C),
        (qK K : ℝ) ^ (-(((∑ j : Fin d, multK (C j) ℓ) * ℓ.natDegree : ℕ) : ℤ)) :=
    Finset.prod_le_prod₀ (fun ℓ _ => by unfold localDensityXC probModPairK; positivity) hloc
  refine hprod_le.trans_eq ?_
  have hrhs_eq : (∏ j : Fin d, (qK K : ℝ) ^ (-((C j).natDegree : ℤ))) =
      (qK K : ℝ) ^ (-((∑ j : Fin d, (C j).natDegree : ℕ) : ℤ)) := by
    rw [finset_prod_zpow_qK univ (fun j : Fin d => -((C j).natDegree : ℤ))]
    congr 1; push_cast; rw [Finset.sum_neg_distrib]
  have hlhs_eq : (∏ ℓ ∈ irredSuppK (lcmModK C),
        (qK K : ℝ) ^ (-(((∑ j : Fin d, multK (C j) ℓ) * ℓ.natDegree : ℕ) : ℤ))) =
      (qK K : ℝ) ^ (-((∑ ℓ ∈ irredSuppK (lcmModK C), (∑ j : Fin d, multK (C j) ℓ) * ℓ.natDegree : ℕ) : ℤ)) := by
    rw [finset_prod_zpow_qK (irredSuppK (lcmModK C)) (fun ℓ => -(((∑ j : Fin d, multK (C j) ℓ) * ℓ.natDegree : ℕ) : ℤ))]
    congr 1; push_cast; rw [Finset.sum_neg_distrib]
  rw [hlhs_eq, hrhs_eq]; congr 2
  have hdeg_sum : ∑ ℓ ∈ irredSuppK (lcmModK C), (∑ j : Fin d, multK (C j) ℓ) * ℓ.natDegree =
      ∑ j : Fin d, (C j).natDegree := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hsub : irredSuppK (C j) ⊆ irredSuppK (lcmModK C) := fun ℓ hℓ =>
      mem_irredSuppK_lcmModK_iff.mpr ⟨j, hℓ⟩
    have hzero : ∀ ℓ ∈ irredSuppK (lcmModK C), ℓ ∉ irredSuppK (C j) →
        multK (C j) ℓ * ℓ.natDegree = 0 := by
      intro ℓ _ hnot
      have hm0 : multK (C j) ℓ = 0 := by
        unfold multK; rw [Multiset.count_eq_zero]
        intro hmem; exact hnot (Multiset.mem_toFinset.mpr hmem)
      rw [hm0, zero_mul]
    rw [← Finset.sum_subset hsub hzero]
    conv_rhs => rw [monic_eq_prod_irredSuppK (hCm j)]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun ℓ hℓ => (monic_of_mem_irredSuppK hℓ).pow _)]
    exact Finset.sum_congr rfl (fun ℓ hℓ => ((monic_of_mem_irredSuppK hℓ).natDegree_pow _).symm)
  exact_mod_cast hdeg_sum

end SuperPolyChar2.Part32a
