import SuperPolyChar2.Part36b2bLiouvilleOffDiag

/-!
# Frontier 5B v2 — Part 36c: Shifted-Semiprime Liouville Chowla & Uniform Binary-Goldbach Liouville Cancellation

Formalizes **Patched Theorem 5B-1, Statement 3** over every characteristic-2 finite field `K = 𝔽_{2^r}`
and explicitly over `𝔽₂[X]` (`q = 2` fixed), completely unconditionally and **without Weil RH**:

1. **Shifted-Semiprime Liouville Cancellation (`thm_Fq_shifted_semiprime_liouville_chowla`,
   `thm_q2_shifted_semiprime_liouville_chowla`, plus 2-point Chowla form `cor_Fq_semiprime_liouville_2pt_chowla`)**:
   for all `2 ≤ B`, `2000 * B ≤ A`, and every nonzero `h ∈ K[X]` with `deg h < B`:
   ```
   |(I_q(A) I_q(B))⁻¹ ∑_{P ∈ I_A} ∑_{Q ∈ I_B} λ_K(P Q + h)|
     ≤ C_K * (√((A + B) B / q^B) + (B + log(A + B)) / √(A + B)).
   ```
2. **Uniform Moving-Shift Binary-Goldbach Liouville Cancellation (`thm_Fq_binary_goldbach_liouville_uniform`,
   `thm_q2_binary_goldbach_liouville_uniform`)**:
   for all `n ≥ 4`, `2 ≤ B`, `2000 * B ≤ n - 1 - B`, and **uniformly over ALL** monic `N ∈ ℳ_n(K)`:
   ```
   |(I_q(n - 1 - B) I_q(B))⁻¹ ∑_{P ∈ I_{n-1-B}} ∑_{Q ∈ I_B} λ_K(N + P Q)|
     ≤ C_K * (√(n B / q^B) + (B + log n) / √n),
   ```
   which is `o(1)` uniformly in `N` throughout `3 log_q n ≤ B = o(√n)`!

All proofs rely strictly on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace SuperPolyChar2.Part36c

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C
open Char2Chowla.Part29b
open Char2Chowla.Part29c1
open SuperPolyChar2.Part32b
open SuperPolyChar2.Part33a
open SuperPolyChar2.Part33b
open SuperPolyChar2.Part36a
open SuperPolyChar2.Part36b1a
open SuperPolyChar2.Part36b2b
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
/-- For distinct monic irreducibles `Q₁ ≠ Q₂` of degree `B ≥ 2` not dividing `h ≠ 0`,
`Q₁ * Q₂ * (Q₁ + Q₂) * h` is neither a square nor `X` times a square (its `Q₁`-adic valuation is `1`). -/
private theorem nondegen_of_distinct_irred_not_dvd {B : ℕ} (hB2 : 2 ≤ B)
    {Q₁ Q₂ h : K[X]} (hQ1 : Q₁ ∈ monicIrredFinsetK K B) (hQ2 : Q₂ ∈ monicIrredFinsetK K B)
    (hne : Q₁ ≠ Q₂) (hnd1 : ¬ (Q₁ ∣ h)) :
    (∀ U : K[X], Q₁ * Q₂ * (Q₁ + Q₂) * h ≠ U ^ 2) ∧
    (∀ V : K[X], Polynomial.X * (Q₁ * Q₂ * (Q₁ + Q₂) * h) ≠ V ^ 2) := by
  obtain ⟨hQ1m, hQ1irr, hQ1d⟩ := mem_monicIrredFinsetK_iff.mp hQ1
  obtain ⟨hQ2m, hQ2irr, _hQ2d⟩ := mem_monicIrredFinsetK_iff.mp hQ2
  have hQ1pr : Prime Q₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ1irr
  have hQ2pr : Prime Q₂ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ2irr
  have hQ1_nd_Q2 : ¬ (Q₁ ∣ Q₂) := fun hd => hne (monic_prime_dvd_prime_eq hQ1m hQ2m hQ1pr hQ2pr hd)
  have hQ1_nd_sum : ¬ (Q₁ ∣ Q₁ + Q₂) := fun hd => hQ1_nd_Q2 (by
    have hsub := dvd_sub hd (dvd_refl Q₁)
    rwa [add_sub_cancel_left] at hsub)
  have hQ1_nd_X : ¬ (Q₁ ∣ Polynomial.X) := fun hd => by
    have hle := Polynomial.natDegree_le_of_dvd hd Polynomial.X_ne_zero
    rw [hQ1d, Polynomial.natDegree_X] at hle; omega
  have hQ1_nd_prod : ¬ (Q₁ ∣ Q₂ * (Q₁ + Q₂) * h) := fun hd => by
    rcases hQ1pr.dvd_or_dvd hd with h12 | hh
    · exact (hQ1pr.dvd_or_dvd h12).elim hQ1_nd_Q2 hQ1_nd_sum
    · exact hnd1 hh
  constructor
  · intro U hU
    have hQ1_U2 : Q₁ ∣ U ^ 2 := ⟨Q₂ * (Q₁ + Q₂) * h, by rw [← hU]; ring⟩
    have hQ1_U : Q₁ ∣ U := hQ1pr.dvd_of_dvd_pow hQ1_U2
    obtain ⟨W, hW⟩ := hQ1_U
    exact hQ1_nd_prod ⟨W ^ 2, mul_left_cancel₀ hQ1m.ne_zero (by
      calc Q₁ * (Q₂ * (Q₁ + Q₂) * h) = Q₁ * Q₂ * (Q₁ + Q₂) * h := by ring
        _ = U ^ 2 := hU
        _ = (Q₁ * W) ^ 2 := by rw [hW]
        _ = Q₁ * (Q₁ * W ^ 2) := by ring)⟩
  · intro V hV
    have hQ1_V2 : Q₁ ∣ V ^ 2 := ⟨Polynomial.X * Q₂ * (Q₁ + Q₂) * h, by rw [← hV]; ring⟩
    have hQ1_V : Q₁ ∣ V := hQ1pr.dvd_of_dvd_pow hQ1_V2
    obtain ⟨W, hW⟩ := hQ1_V
    have hQ1_dvd : Q₁ ∣ Polynomial.X * (Q₂ * (Q₁ + Q₂) * h) := ⟨W ^ 2, mul_left_cancel₀ hQ1m.ne_zero (by
      calc Q₁ * (Polynomial.X * (Q₂ * (Q₁ + Q₂) * h)) = Polynomial.X * (Q₁ * Q₂ * (Q₁ + Q₂) * h) := by ring
        _ = V ^ 2 := hV
        _ = (Q₁ * W) ^ 2 := by rw [hW]
        _ = Q₁ * (Q₁ * W ^ 2) := by ring)⟩
    exact (hQ1pr.dvd_or_dvd hQ1_dvd).elim hQ1_nd_X hQ1_nd_prod

/-- Off-diagonal semiprime Liouville correlation bound for distinct monic irreducibles
`Q₁ ≠ Q₂ ∈ I_B` (`2 ≤ B`, `2000 * B ≤ A`) and any nonzero `h` with `Q₁, Q₂ ∤ h` and `deg h ≤ A + B + 1`. -/
theorem abs_offdiag_semiprime_lambda_corr_le :
    ∃ A₀ : ℕ, 400 ≤ A₀ ∧ ∃ C_off : ℝ, 0 < C_off ∧
      ∀ (A B : ℕ), A₀ ≤ A → 2 ≤ B → 2000 * B ≤ A →
      ∀ (Q₁ Q₂ : K[X]), Q₁ ∈ monicIrredFinsetK K B → Q₂ ∈ monicIrredFinsetK K B → Q₁ ≠ Q₂ →
      ∀ (h : K[X]), h ≠ 0 → ¬ (Q₁ ∣ h) → ¬ (Q₂ ∣ h) → h.natDegree ≤ A + B + 1 →
      letI : Fintype (MonicDegK K A) := fintypeMonicDegK K A
      |(1 / (qK K : ℝ) ^ A) *
        ∑ a : MonicDegK K A, ((lambdaK (a.1 * Q₁ + h) * lambdaK (a.1 * Q₂ + h) : ℤ) : ℝ)| ≤
        C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2 := by
  obtain ⟨A₀, hA0, C_gen, hCgen_pos, hgen⟩ := abs_offdiag_general_lambda_corr_le (K := K)
  refine ⟨A₀, hA0, 16 * C_gen, by linarith only [hCgen_pos],
    fun A B hA hB2 hBA Q₁ Q₂ hQ1 hQ2 hne h hh0 hnd1 _hnd2 hhd => ?_⟩
  let _ : Fintype (MonicDegK K A) := fintypeMonicDegK K A
  obtain ⟨hQ1m, hQ1irr, hQ1d⟩ := mem_monicIrredFinsetK_iff.mp hQ1
  obtain ⟨hQ2m, hQ2irr, hQ2d⟩ := mem_monicIrredFinsetK_iff.mp hQ2
  obtain ⟨hsq1, hsq2⟩ := nondegen_of_distinct_irred_not_dvd hB2 hQ1 hQ2 hne hnd1
  have hbound := hgen A B hA (by omega) hBA Q₁ Q₂ h hQ1m hQ2m hQ1d hQ2d hh0 hhd hsq1 hsq2
  have hcomm : ∑ a : MonicDegK K A, ((lambdaK (a.1 * Q₁ + h) * lambdaK (a.1 * Q₂ + h) : ℤ) : ℝ) =
      ∑ a : MonicDegK K A, ((lambdaK (Q₁ * a.1 + h) * lambdaK (Q₂ * a.1 + h) : ℤ) : ℝ) :=
    Finset.sum_congr rfl (fun a _ => by rw [mul_comm a.1 Q₁, mul_comm a.1 Q₂])
  rw [hcomm]
  have hf1 : fBadModK (K := K) Q₁ ≤ 2 := fBadModK_le_two_of_irred hQ1m hQ1irr
  have hf2 : fBadModK (K := K) Q₂ ≤ 2 := fBadModK_le_two_of_irred hQ2m hQ2irr
  have hf_nn : 0 ≤ fBadModK (K := K) Q₁ + fBadModK (K := K) Q₂ :=
    add_nonneg (fBadModK_pos Q₁).le (fBadModK_pos Q₂).le
  have hfsq : (fBadModK (K := K) Q₁ + fBadModK (K := K) Q₂) ^ 2 ≤ 16 := by
    nlinarith only [hf1, hf2, hf_nn]
  calc |(1 / (qK K : ℝ) ^ A) *
          ∑ a : MonicDegK K A, ((lambdaK (Q₁ * a.1 + h) * lambdaK (Q₂ * a.1 + h) : ℤ) : ℝ)|
      ≤ C_gen * (fBadModK (K := K) Q₁ + fBadModK (K := K) Q₂) ^ 2 *
          (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2 := hbound
    _ ≤ C_gen * 16 * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfsq hCgen_pos.le) (sq_nonneg _)
    _ = 16 * C_gen * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2 := by ring

/-- Cauchy–Schwarz reduction from off-diagonal `MonicDegK K A` Liouville correlation bounds to
the semiprime `(P ∈ I_A, Q ∈ I_good)` average (`I_good ⊆ I_B`). -/
private theorem cs_semiprime_lambda_avg_le {A B : ℕ} (hA2 : 2 ≤ A) (hB1 : 1 ≤ B)
    (h : K[X]) (I_good : Finset K[X]) (hIsub : I_good ⊆ monicIrredFinsetK K B)
    {C_off : ℝ} (hCoff : 0 < C_off)
    (hoff : ∀ Q₁ ∈ I_good, ∀ Q₂ ∈ I_good, Q₁ ≠ Q₂ →
      letI : Fintype (MonicDegK K A) := fintypeMonicDegK K A
      |(1 / (qK K : ℝ) ^ A) *
        ∑ a : MonicDegK K A, ((lambdaK (a.1 * Q₁ + h) * lambdaK (a.1 * Q₂ + h) : ℤ) : ℝ)| ≤
        C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) :
    |(1 / ((Iq K A : ℝ) * (Iq K B : ℝ))) *
      ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ I_good, (lambdaK (P * Q + h) : ℝ)| ≤
      2 * Real.sqrt ((A : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) +
        Real.sqrt (2 * C_off) * (((B : ℝ) + Real.log (A : ℝ)) / Real.sqrt (A : ℝ)) := by
  let _ : Fintype (MonicDegK K A) := fintypeMonicDegK K A
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hIA_lo : (qK K : ℝ) ^ A ≤ 2 * (A : ℝ) * (Iq K A : ℝ) := by
    have := Iq_lower_bound (K := K) (by omega : 1 ≤ A)
    exact_mod_cast (by linarith : qK K ^ A ≤ 2 * A * Iq K A)
  have hIB_lo : (qK K : ℝ) ^ B ≤ 2 * (B : ℝ) * (Iq K B : ℝ) := by
    have := Iq_lower_bound (K := K) hB1
    exact_mod_cast (by linarith : qK K ^ B ≤ 2 * B * Iq K B)
  have hIA_pos : (0 : ℝ) < (Iq K A : ℝ) := by nlinarith only [hIA_lo, pow_pos hqpos A, hApos]
  have hIB_pos : (0 : ℝ) < (Iq K B : ℝ) := by nlinarith only [hIB_lo, pow_pos hqpos B, hBpos]
  have hlogA_nn : 0 ≤ Real.log (A : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ A))
  have hlam_le : ∀ f : K[X], |(lambdaK f : ℝ)| ≤ 1 := fun f => by
    unfold lambdaK; split_ifs <;> simp
  set S_tot : ℝ := ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ I_good, (lambdaK (P * Q + h) : ℝ)
  have hcs1 : S_tot ^ 2 ≤ (Iq K A : ℝ) *
      ∑ a : MonicDegK K A, (∑ Q ∈ I_good, (lambdaK (a.1 * Q + h) : ℝ)) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (monicIrredFinsetK K A) (fun _ => (1 : ℝ))
      (fun P => ∑ Q ∈ I_good, (lambdaK (P * Q + h) : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsub : monicIrredFinsetK K A ⊆ (Finset.univ : Finset (MonicDegK K A)).image Subtype.val := fun P hP => by
      obtain ⟨hPm, _, hPd⟩ := mem_monicIrredFinsetK_iff.mp hP
      exact Finset.mem_image.mpr ⟨⟨P, hPm, hPd⟩, Finset.mem_univ _, rfl⟩
    have hdrop : (∑ P ∈ monicIrredFinsetK K A, (∑ Q ∈ I_good, (lambdaK (P * Q + h) : ℝ)) ^ 2) ≤
        ∑ a : MonicDegK K A, (∑ Q ∈ I_good, (lambdaK (a.1 * Q + h) : ℝ)) ^ 2 := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun P => (∑ Q ∈ I_good, (lambdaK (P * Q + h) : ℝ)) ^ 2) hsub (fun _ _ _ => sq_nonneg _)
      rwa [Finset.sum_image (fun _ _ _ _ heq => Subtype.ext heq)] at h1
    exact hcs.trans (mul_le_mul_of_nonneg_left hdrop hIA_pos.le)
  have hexpand : (∑ a : MonicDegK K A, (∑ Q ∈ I_good, (lambdaK (a.1 * Q + h) : ℝ)) ^ 2) ≤
      (Iq K B : ℝ) * (qK K : ℝ) ^ A +
        (Iq K B : ℝ) ^ 2 * (qK K : ℝ) ^ A * (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) := by
    have hrew : (∑ a : MonicDegK K A, (∑ Q ∈ I_good, (lambdaK (a.1 * Q + h) : ℝ)) ^ 2) =
        ∑ p ∈ I_good ×ˢ I_good, ∑ a : MonicDegK K A, ((lambdaK (a.1 * p.1 + h) * lambdaK (a.1 * p.2 + h) : ℤ) : ℝ) := by
      have hpt : ∀ a : MonicDegK K A,
          (∑ Q ∈ I_good, (lambdaK (a.1 * Q + h) : ℝ)) ^ 2 =
          ∑ p ∈ I_good ×ˢ I_good, ((lambdaK (a.1 * p.1 + h) * lambdaK (a.1 * p.2 + h) : ℤ) : ℝ) := fun a => by
        rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
        exact Finset.sum_congr rfl (fun _ _ => by rw [Int.cast_mul])
      rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_comm]
    rw [hrew, ← Finset.sum_filter_add_sum_filter_not (I_good ×ˢ I_good) (fun p => p.1 = p.2)]
    have hdiag : (∑ p ∈ (I_good ×ˢ I_good).filter (fun p => p.1 = p.2),
        ∑ a : MonicDegK K A, ((lambdaK (a.1 * p.1 + h) * lambdaK (a.1 * p.2 + h) : ℤ) : ℝ)) ≤
        (Iq K B : ℝ) * (qK K : ℝ) ^ A := by
      have hterm : ∀ p : K[X] × K[X],
          (∑ a : MonicDegK K A, ((lambdaK (a.1 * p.1 + h) * lambdaK (a.1 * p.2 + h) : ℤ) : ℝ)) ≤ (qK K : ℝ) ^ A := fun p => by
        calc _ ≤ ∑ _a : MonicDegK K A, (1 : ℝ) := Finset.sum_le_sum (fun a _ => by
              have h1 : |((lambdaK (a.1 * p.1 + h) * lambdaK (a.1 * p.2 + h) : ℤ) : ℝ)| ≤ 1 := by
                rw [Int.cast_mul, abs_mul]
                nlinarith only [hlam_le (a.1 * p.1 + h), hlam_le (a.1 * p.2 + h),
                  abs_nonneg (lambdaK (a.1 * p.1 + h) : ℝ), abs_nonneg (lambdaK (a.1 * p.2 + h) : ℝ)]
              exact (le_abs_self _).trans h1)
          _ = (qK K : ℝ) ^ A := by
              simp only [Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, mul_one, Nat.cast_pow]
      have hcard_d : (((I_good ×ˢ I_good).filter (fun p => p.1 = p.2)).card : ℝ) ≤ (Iq K B : ℝ) := by
        have h1 : ((I_good ×ˢ I_good).filter (fun p => p.1 = p.2)).card ≤ I_good.card :=
          Finset.card_le_card_of_injOn Prod.fst (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
            (fun p₁ hp₁ p₂ hp₂ heq => Prod.ext heq ((Finset.mem_filter.mp hp₁).2.symm.trans (heq.trans (Finset.mem_filter.mp hp₂).2)))
        exact_mod_cast h1.trans (Finset.card_le_card hIsub)
      calc _ ≤ ∑ _p ∈ (I_good ×ˢ I_good).filter (fun p => p.1 = p.2), (qK K : ℝ) ^ A := Finset.sum_le_sum (fun p _ => hterm p)
        _ = (((I_good ×ˢ I_good).filter (fun p => p.1 = p.2)).card : ℝ) * (qK K : ℝ) ^ A := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Iq K B : ℝ) * (qK K : ℝ) ^ A := mul_le_mul_of_nonneg_right hcard_d (pow_nonneg hqpos.le A)
    have hoff_sum : (∑ p ∈ (I_good ×ˢ I_good).filter (fun p => ¬ p.1 = p.2),
        ∑ a : MonicDegK K A, ((lambdaK (a.1 * p.1 + h) * lambdaK (a.1 * p.2 + h) : ℤ) : ℝ)) ≤
        (Iq K B : ℝ) ^ 2 * (qK K : ℝ) ^ A * (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) := by
      have hterm : ∀ p ∈ (I_good ×ˢ I_good).filter (fun p => ¬ p.1 = p.2),
          (∑ a : MonicDegK K A, ((lambdaK (a.1 * p.1 + h) * lambdaK (a.1 * p.2 + h) : ℤ) : ℝ)) ≤
            (qK K : ℝ) ^ A * (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) := fun p hp => by
        obtain ⟨hpr, hne⟩ := Finset.mem_filter.mp hp; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpr
        have ho := hoff p.1 h1 p.2 h2 hne
        rw [one_div_mul_eq_div, abs_div, abs_of_pos (pow_pos hqpos A), div_le_iff₀ (pow_pos hqpos A)] at ho
        exact (le_abs_self _).trans (by linarith only [ho])
      have hcard_o : (((I_good ×ˢ I_good).filter (fun p => ¬ p.1 = p.2)).card : ℝ) ≤ (Iq K B : ℝ) ^ 2 := by
        have h1 : ((I_good ×ˢ I_good).filter (fun p => ¬ p.1 = p.2)).card ≤ (I_good ×ˢ I_good).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        rw [Finset.card_product] at h1
        have h2 : I_good.card ≤ Iq K B := Finset.card_le_card hIsub
        exact_mod_cast h1.trans (by rw [sq]; exact Nat.mul_le_mul h2 h2)
      calc _ ≤ ∑ _p ∈ (I_good ×ˢ I_good).filter (fun p => ¬ p.1 = p.2),
                (qK K : ℝ) ^ A * (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) := Finset.sum_le_sum hterm
        _ = (((I_good ×ˢ I_good).filter (fun p => ¬ p.1 = p.2)).card : ℝ) *
              ((qK K : ℝ) ^ A * (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Iq K B : ℝ) ^ 2 * ((qK K : ℝ) ^ A * (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_right hcard_o (mul_nonneg (pow_nonneg hqpos.le A) (mul_nonneg hCoff.le (sq_nonneg _)))
        _ = _ := by ring
    exact add_le_add hdiag hoff_sum
  have hsq_le : (|(1 / ((Iq K A : ℝ) * (Iq K B : ℝ))) * S_tot|) ^ 2 ≤
      (2 * Real.sqrt ((A : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B)) ^ 2 +
        (Real.sqrt (2 * C_off) * (((B : ℝ) + Real.log (A : ℝ)) / Real.sqrt (A : ℝ))) ^ 2 := by
    rw [sq_abs, mul_pow, one_div_pow, mul_pow, one_div_mul_eq_div]
    have hqA_div : (qK K : ℝ) ^ A / (Iq K A : ℝ) ≤ 2 * (A : ℝ) := (div_le_iff₀ hIA_pos).mpr (by linarith only [hIA_lo])
    have hIB_inv : 1 / (Iq K B : ℝ) ≤ 2 * (B : ℝ) / (qK K : ℝ) ^ B := by
      rw [div_le_div_iff₀ hIB_pos (pow_pos hqpos B)]; linarith only [hIB_lo]
    have hr1 : (2 * Real.sqrt ((A : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B)) ^ 2 = 4 * (A : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg hApos.le hBpos.le) (pow_nonneg hqpos.le B))]; ring
    have hr2 : (Real.sqrt (2 * C_off) * (((B : ℝ) + Real.log (A : ℝ)) / Real.sqrt (A : ℝ))) ^ 2 =
        2 * (A : ℝ) * (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by linarith only [hCoff]), div_pow, Real.sq_sqrt hApos.le, div_pow]
      field_simp [hApos.ne']
    rw [hr1, hr2]
    calc S_tot ^ 2 / ((Iq K A : ℝ) ^ 2 * (Iq K B : ℝ) ^ 2)
        ≤ ((Iq K A : ℝ) * ((Iq K B : ℝ) * (qK K : ℝ) ^ A +
            (Iq K B : ℝ) ^ 2 * (qK K : ℝ) ^ A * (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2))) /
            ((Iq K A : ℝ) ^ 2 * (Iq K B : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (hcs1.trans (mul_le_mul_of_nonneg_left hexpand hIA_pos.le))
            (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = ((qK K : ℝ) ^ A / (Iq K A : ℝ)) * (1 / (Iq K B : ℝ)) +
            ((qK K : ℝ) ^ A / (Iq K A : ℝ)) * (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) := by
          field_simp [hIA_pos.ne', hIB_pos.ne']
      _ ≤ (2 * (A : ℝ)) * (2 * (B : ℝ) / (qK K : ℝ) ^ B) +
            (2 * (A : ℝ)) * (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) :=
          add_le_add
            (mul_le_mul hqA_div hIB_inv (div_nonneg zero_le_one hIB_pos.le) (by linarith only [hApos]))
            (mul_le_mul_of_nonneg_right hqA_div (mul_nonneg hCoff.le (sq_nonneg _)))
      _ = 4 * (A : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B +
            2 * (A : ℝ) * (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) := by ring
  have h1nn : 0 ≤ 2 * Real.sqrt ((A : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have h2nn : 0 ≤ Real.sqrt (2 * C_off) * (((B : ℝ) + Real.log (A : ℝ)) / Real.sqrt (A : ℝ)) :=
    mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (add_nonneg hBpos.le hlogA_nn) (Real.sqrt_nonneg _))
  nlinarith only [hsq_le, h1nn, h2nn, abs_nonneg ((1 / ((Iq K A : ℝ) * (Iq K B : ℝ))) * S_tot)]

/-- **Patched Theorem 5B-1, Statement 3a (Shifted-Semiprime Liouville Cancellation over any char-2 finite field `K`)**:
there exists `C > 0` (depending only on `K`) such that for all `2 ≤ B`, `2000 * B ≤ A`,
and every nonzero shift `h ∈ K[X]` with `deg h < B`:
`|(I_q(A) I_q(B))⁻¹ ∑_{P ∈ I_A} ∑_{Q ∈ I_B} λ_K(P Q + h)| ≤ C * (√((A + B) B / q^B) + (B + log(A + B)) / √(A + B))`. -/
theorem thm_Fq_shifted_semiprime_liouville_chowla :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B : ℕ), 2 ≤ B → 2000 * B ≤ A →
      ∀ (h : K[X]), h ≠ 0 → h.natDegree < B →
        |(1 / ((Iq K A : ℝ) * (Iq K B : ℝ))) *
          ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ monicIrredFinsetK K B, (lambdaK (P * Q + h) : ℝ)| ≤
          C * (Real.sqrt (((A + B : ℕ) : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) +
            ((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / Real.sqrt ((A + B : ℕ) : ℝ)) := by
  obtain ⟨A₀, _hA0, C_off, hCoff, hoff⟩ := abs_offdiag_semiprime_lambda_corr_le (K := K)
  set C : ℝ := 2 + Real.sqrt (4 * C_off) + Real.sqrt (2 * (A₀ : ℝ))
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun A B hB2 hBA h hh0 hhd => ?_⟩
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hABpos : (0 : ℝ) < ((A + B : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < A + B)
  have hlog_nn : 0 ≤ Real.log ((A + B : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ A + B))
  have hlam_le : ∀ f : K[X], |(lambdaK f : ℝ)| ≤ 1 := fun f => by
    unfold lambdaK; split_ifs <;> simp
  by_cases hAlo : A < A₀
  · have hIA_pos : (0 : ℝ) < (Iq K A : ℝ) := by
      have h1 := Iq_lower_bound (K := K) (by omega : 1 ≤ A)
      have h1R : (qK K : ℝ) ^ A ≤ 2 * (A : ℝ) * (Iq K A : ℝ) := by exact_mod_cast (by linarith : qK K ^ A ≤ 2 * A * Iq K A)
      nlinarith only [h1R, pow_pos hqpos A, hApos]
    have hIB_pos : (0 : ℝ) < (Iq K B : ℝ) := by
      have h1 := Iq_lower_bound (K := K) (by omega : 1 ≤ B)
      have h1R : (qK K : ℝ) ^ B ≤ 2 * (B : ℝ) * (Iq K B : ℝ) := by exact_mod_cast (by linarith : qK K ^ B ≤ 2 * B * Iq K B)
      nlinarith only [h1R, pow_pos hqpos B, hBpos]
    have htriv : |(1 / ((Iq K A : ℝ) * (Iq K B : ℝ))) *
        ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ monicIrredFinsetK K B, (lambdaK (P * Q + h) : ℝ)| ≤ 1 := by
      rw [one_div_mul_eq_div, abs_div, abs_of_pos (mul_pos hIA_pos hIB_pos), div_le_one (mul_pos hIA_pos hIB_pos)]
      calc _ ≤ ∑ P ∈ monicIrredFinsetK K A, |∑ Q ∈ monicIrredFinsetK K B, (lambdaK (P * Q + h) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _P ∈ monicIrredFinsetK K A, ∑ _Q ∈ monicIrredFinsetK K B, (1 : ℝ) :=
            Finset.sum_le_sum (fun P _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum (fun Q _ => hlam_le (P * Q + h))))
        _ = (Iq K A : ℝ) * (Iq K B : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, Iq]
    have hAB_le : ((A + B : ℕ) : ℝ) ≤ 2 * (A₀ : ℝ) := by exact_mod_cast (by omega : A + B ≤ 2 * A₀)
    have h1le : 1 ≤ Real.sqrt (2 * (A₀ : ℝ)) * (((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / Real.sqrt ((A + B : ℕ) : ℝ)) := by
      rw [← mul_div_assoc, one_le_div (Real.sqrt_pos.mpr hABpos)]
      have hsq : Real.sqrt ((A + B : ℕ) : ℝ) ≤ Real.sqrt (2 * (A₀ : ℝ)) := Real.sqrt_le_sqrt hAB_le
      have hB1 : (1 : ℝ) ≤ (B : ℝ) + Real.log ((A + B : ℕ) : ℝ) := by
        have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
        linarith only [this, hlog_nn]
      nlinarith only [hsq, hB1, Real.sqrt_nonneg (2 * (A₀ : ℝ))]
    refine htriv.trans (h1le.trans ?_)
    have hnn1 : 0 ≤ Real.sqrt (((A + B : ℕ) : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ ((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / Real.sqrt ((A + B : ℕ) : ℝ) :=
      div_nonneg (add_nonneg hBpos.le hlog_nn) (Real.sqrt_nonneg _)
    have hC_ge : Real.sqrt (2 * (A₀ : ℝ)) ≤ C := by dsimp only [C]; linarith only [Real.sqrt_nonneg (4 * C_off)]
    have hstep1 := mul_le_mul_of_nonneg_right hC_ge hnn2
    have hstep2 := mul_nonneg hC_pos.le hnn1
    linarith only [hstep1, hstep2]
  · push Not at hAlo
    have hcs := cs_semiprime_lambda_avg_le (K := K) (by omega) (by omega) h (monicIrredFinsetK K B) Subset.rfl hCoff
      (fun Q₁ hQ1 Q₂ hQ2 hne => hoff A B hAlo hB2 hBA Q₁ Q₂ hQ1 hQ2 hne h hh0
        (fun hd => by
          have := Polynomial.natDegree_le_of_dvd hd hh0
          rw [(mem_monicIrredFinsetK_iff.mp hQ1).2.2] at this; omega)
        (fun hd => by
          have := Polynomial.natDegree_le_of_dvd hd hh0
          rw [(mem_monicIrredFinsetK_iff.mp hQ2).2.2] at this; omega)
        (by omega))
    have ht1 : Real.sqrt ((A : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) ≤
        Real.sqrt (((A + B : ℕ) : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : A ≤ A + B)) hBpos.le) (pow_nonneg hqpos.le B))
    have ht2 : Real.sqrt (2 * C_off) * (((B : ℝ) + Real.log (A : ℝ)) / Real.sqrt (A : ℝ)) ≤
        Real.sqrt (4 * C_off) * (((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / Real.sqrt ((A + B : ℕ) : ℝ)) := by
      have hlog_le : Real.log (A : ℝ) ≤ Real.log ((A + B : ℕ) : ℝ) :=
        Real.log_le_log hApos (by exact_mod_cast (by omega : A ≤ A + B))
      have hAB2A : ((A + B : ℕ) : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast (by omega : A + B ≤ 2 * A)
      have hsq : Real.sqrt ((A + B : ℕ) : ℝ) ≤ Real.sqrt 2 * Real.sqrt (A : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hAB2A
      have h4 : Real.sqrt (4 * C_off) = Real.sqrt 2 * Real.sqrt (2 * C_off) := by
        rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
      rw [h4, mul_comm (Real.sqrt 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      rw [← mul_div_assoc, div_le_div_iff₀ (Real.sqrt_pos.mpr hApos) (Real.sqrt_pos.mpr hABpos)]
      have h1 := mul_le_mul (by linarith only [hlog_le] : (B : ℝ) + Real.log (A : ℝ) ≤ (B : ℝ) + Real.log ((A + B : ℕ) : ℝ))
        hsq (Real.sqrt_nonneg _) (add_nonneg hBpos.le hlog_nn)
      linarith only [h1]
    have hnn1 : 0 ≤ Real.sqrt (((A + B : ℕ) : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ ((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / Real.sqrt ((A + B : ℕ) : ℝ) :=
      div_nonneg (add_nonneg hBpos.le hlog_nn) (Real.sqrt_nonneg _)
    have hC_ge2 : (2 : ℝ) ≤ C := by dsimp only [C]; linarith only [Real.sqrt_nonneg (4 * C_off), Real.sqrt_nonneg (2 * (A₀ : ℝ))]
    have hC_ge4 : Real.sqrt (4 * C_off) ≤ C := by dsimp only [C]; linarith only [Real.sqrt_nonneg (2 * (A₀ : ℝ))]
    have hs1 := mul_le_mul_of_nonneg_right hC_ge2 hnn1
    have hs2 := mul_le_mul_of_nonneg_right hC_ge4 hnn2
    linarith only [hcs, ht1, ht2, hs1, hs2]

/-- Explicit 2-point Chowla form `∑ λ_K(P Q) λ_K(P Q + h)`: since `λ_K(P Q) = (-1)^2 = 1` for
every irreducible `P ∈ I_A, Q ∈ I_B`, `λ_K(P Q) λ_K(P Q + h) = λ_K(P Q + h)` identically. -/
theorem cor_Fq_semiprime_liouville_2pt_chowla :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B : ℕ), 2 ≤ B → 2000 * B ≤ A →
      ∀ (h : K[X]), h ≠ 0 → h.natDegree < B →
        |(1 / ((Iq K A : ℝ) * (Iq K B : ℝ))) *
          ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ monicIrredFinsetK K B,
            ((lambdaK (P * Q) * lambdaK (P * Q + h) : ℤ) : ℝ)| ≤
          C * (Real.sqrt (((A + B : ℕ) : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) +
            ((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / Real.sqrt ((A + B : ℕ) : ℝ)) := by
  obtain ⟨C, hC, hthm⟩ := thm_Fq_shifted_semiprime_liouville_chowla (K := K)
  refine ⟨C, hC, fun A B hB2 hBA h hh0 hhd => ?_⟩
  have hrew : ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ monicIrredFinsetK K B,
      ((lambdaK (P * Q) * lambdaK (P * Q + h) : ℤ) : ℝ) =
      ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ monicIrredFinsetK K B, (lambdaK (P * Q + h) : ℝ) := by
    refine Finset.sum_congr rfl (fun P hP => Finset.sum_congr rfl (fun Q hQ => ?_))
    obtain ⟨_hPm, hPirr, _⟩ := mem_monicIrredFinsetK_iff.mp hP
    obtain ⟨_hQm, hQirr, _⟩ := mem_monicIrredFinsetK_iff.mp hQ
    have hlam1 : lambdaK (P * Q) = 1 := by
      have hlam_irred : ∀ R : K[X], Irreducible R → lambdaK R = -1 := fun R hR => by
        unfold lambdaK
        rw [ite_eq_right hR.ne_zero, UniqueFactorizationMonoid.normalizedFactors_irreducible hR, Multiset.card_singleton]
        norm_num
      rw [lambdaK_mul, hlam_irred P hPirr, hlam_irred Q hQirr]; norm_num
    rw [hlam1, one_mul]
  rw [hrew]; exact hthm A B hB2 hBA h hh0 hhd

/-- **Patched Theorem 5B-1, Statement 3b (Uniform Moving-Shift Binary-Goldbach Liouville Cancellation over `K`)**:
there exists `C > 0` (depending only on `K`) such that for all `n ≥ 4`, `2 ≤ B`, `2000 * B ≤ n - 1 - B`,
and **uniformly over ALL** monic `N : MonicDegK K n`:
`|(I_q(n - 1 - B) I_q(B))⁻¹ ∑_{P ∈ I_{n-1-B}} ∑_{Q ∈ I_B} λ_K(N + P Q)| ≤ C * (√(n B / q^B) + (B + log n) / √n)`. -/
theorem thm_Fq_binary_goldbach_liouville_uniform :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n B : ℕ), 4 ≤ n → 2 ≤ B → 2000 * B ≤ n - 1 - B →
      ∀ (N : MonicDegK K n),
        |(1 / ((Iq K (n - 1 - B) : ℝ) * (Iq K B : ℝ))) *
          ∑ P ∈ monicIrredFinsetK K (n - 1 - B), ∑ Q ∈ monicIrredFinsetK K B,
            (lambdaK (N.1 + P * Q) : ℝ)| ≤
          C * (Real.sqrt ((n : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) +
            ((B : ℝ) + Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
  obtain ⟨A₀, _hA0, C_off, hCoff, hoff⟩ := abs_offdiag_semiprime_lambda_corr_le (K := K)
  set C : ℝ := 4 + Real.sqrt (4 * C_off) + Real.sqrt (2 * (A₀ : ℝ))
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun n B hn4 hB2 hBA N => ?_⟩
  set A := n - 1 - B
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hIA_pos : (0 : ℝ) < (Iq K A : ℝ) := by
    have h1 := Iq_lower_bound (K := K) (by omega : 1 ≤ A)
    have h1R : (qK K : ℝ) ^ A ≤ 2 * (A : ℝ) * (Iq K A : ℝ) := by exact_mod_cast (by linarith : qK K ^ A ≤ 2 * A * Iq K A)
    nlinarith only [h1R, pow_pos hqpos A, hApos]
  have hIB_pos : (0 : ℝ) < (Iq K B : ℝ) := by
    have h1 := Iq_lower_bound (K := K) (by omega : 1 ≤ B)
    have h1R : (qK K : ℝ) ^ B ≤ 2 * (B : ℝ) * (Iq K B : ℝ) := by exact_mod_cast (by linarith : qK K ^ B ≤ 2 * B * Iq K B)
    nlinarith only [h1R, pow_pos hqpos B, hBpos]
  have hlam_le : ∀ f : K[X], |(lambdaK f : ℝ)| ≤ 1 := fun f => by
    unfold lambdaK; split_ifs <;> simp
  have htriv : |(1 / ((Iq K A : ℝ) * (Iq K B : ℝ))) *
      ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ monicIrredFinsetK K B, (lambdaK (N.1 + P * Q) : ℝ)| ≤ 1 := by
    rw [one_div_mul_eq_div, abs_div, abs_of_pos (mul_pos hIA_pos hIB_pos), div_le_one (mul_pos hIA_pos hIB_pos)]
    calc _ ≤ ∑ P ∈ monicIrredFinsetK K A, |∑ Q ∈ monicIrredFinsetK K B, (lambdaK (N.1 + P * Q) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _P ∈ monicIrredFinsetK K A, ∑ _Q ∈ monicIrredFinsetK K B, (1 : ℝ) :=
          Finset.sum_le_sum (fun P _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum (fun Q _ => hlam_le (N.1 + P * Q))))
      _ = (Iq K A : ℝ) * (Iq K B : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, Iq]
  have hnn1 : 0 ≤ Real.sqrt ((n : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ ((B : ℝ) + Real.log (n : ℝ)) / Real.sqrt (n : ℝ) :=
    div_nonneg (add_nonneg hBpos.le hlogn_nn) (Real.sqrt_nonneg _)
  by_cases hAlo : A < A₀
  · have hn_le : (n : ℝ) ≤ 2 * (A₀ : ℝ) := by exact_mod_cast (by dsimp only [A] at hAlo ⊢; omega : n ≤ 2 * A₀)
    have h1le : 1 ≤ Real.sqrt (2 * (A₀ : ℝ)) * (((B : ℝ) + Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
      rw [← mul_div_assoc, one_le_div (Real.sqrt_pos.mpr hn_pos)]
      have hsq : Real.sqrt (n : ℝ) ≤ Real.sqrt (2 * (A₀ : ℝ)) := Real.sqrt_le_sqrt hn_le
      have hB1 : (1 : ℝ) ≤ (B : ℝ) + Real.log (n : ℝ) := by
        have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
        linarith only [this, hlogn_nn]
      nlinarith only [hsq, hB1, Real.sqrt_nonneg (2 * (A₀ : ℝ))]
    refine htriv.trans (h1le.trans ?_)
    have hC_ge : Real.sqrt (2 * (A₀ : ℝ)) ≤ C := by dsimp only [C]; linarith only [Real.sqrt_nonneg (4 * C_off)]
    have hs1 := mul_le_mul_of_nonneg_right hC_ge hnn2
    have hs2 := mul_nonneg hC_pos.le hnn1
    linarith only [hs1, hs2]
  · push Not at hAlo
    by_cases hqB_sm : (qK K : ℝ) ^ B ≤ (n : ℝ) * (B : ℝ)
    · have h1le : 1 ≤ Real.sqrt ((n : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) :=
        Real.one_le_sqrt.mpr ((one_le_div (pow_pos hqpos B)).mpr hqB_sm)
      refine htriv.trans ?_
      have hC_ge1 : (1 : ℝ) ≤ C := by dsimp only [C]; linarith only [Real.sqrt_nonneg (4 * C_off), Real.sqrt_nonneg (2 * (A₀ : ℝ))]
      have hs1 := mul_le_mul_of_nonneg_right hC_ge1 hnn1
      have hs2 := mul_nonneg hC_pos.le hnn2
      linarith only [h1le, hs1, hs2]
    · push Not at hqB_sm
      set I_good := (monicIrredFinsetK K B).filter (fun Q => ¬ (Q ∣ N.1))
      set I_bad := (monicIrredFinsetK K B).filter (fun Q => Q ∣ N.1)
      have hsplit : (∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ monicIrredFinsetK K B, (lambdaK (N.1 + P * Q) : ℝ)) =
          (∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ I_good, (lambdaK (P * Q + N.1) : ℝ)) +
          (∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ I_bad, (lambdaK (N.1 + P * Q) : ℝ)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun P _ => ?_)
        rw [← Finset.sum_filter_add_sum_filter_not (monicIrredFinsetK K B) (fun Q => Q ∣ N.1), add_comm]
        congr 1; exact Finset.sum_congr rfl (fun Q _ => by rw [add_comm])
      have hgood : |(1 / ((Iq K A : ℝ) * (Iq K B : ℝ))) *
          ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ I_good, (lambdaK (P * Q + N.1) : ℝ)| ≤
          2 * Real.sqrt ((n : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) +
            Real.sqrt (4 * C_off) * (((B : ℝ) + Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
        have hcs := cs_semiprime_lambda_avg_le (K := K) (A := A) (B := B) (by omega) (by omega)
          N.1 I_good (Finset.filter_subset _ _) hCoff
          (fun Q₁ hQ1 Q₂ hQ2 hne => hoff A B hAlo hB2 hBA Q₁ Q₂
            (Finset.mem_filter.mp hQ1).1 (Finset.mem_filter.mp hQ2).1 hne N.1 N.2.1.ne_zero
            (Finset.mem_filter.mp hQ1).2 (Finset.mem_filter.mp hQ2).2 (by rw [N.2.2]; dsimp only [A]; omega))
        have ht1 : Real.sqrt ((A : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) ≤ Real.sqrt ((n : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : A ≤ n)) hBpos.le) (pow_nonneg hqpos.le B))
        have ht2 : Real.sqrt (2 * C_off) * (((B : ℝ) + Real.log (A : ℝ)) / Real.sqrt (A : ℝ)) ≤
            Real.sqrt (4 * C_off) * (((B : ℝ) + Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
          have hlog_le : Real.log (A : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hApos (by exact_mod_cast (by omega : A ≤ n))
          have hn2A : (n : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast (by dsimp only [A]; omega : n ≤ 2 * A)
          have hsq : Real.sqrt (n : ℝ) ≤ Real.sqrt 2 * Real.sqrt (A : ℝ) := by
            rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hn2A
          have h4 : Real.sqrt (4 * C_off) = Real.sqrt 2 * Real.sqrt (2 * C_off) := by
            rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
          rw [h4, mul_comm (Real.sqrt 2), mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          rw [← mul_div_assoc, div_le_div_iff₀ (Real.sqrt_pos.mpr hApos) (Real.sqrt_pos.mpr hn_pos)]
          have h1 := mul_le_mul (by linarith only [hlog_le] : (B : ℝ) + Real.log (A : ℝ) ≤ (B : ℝ) + Real.log (n : ℝ))
            hsq (Real.sqrt_nonneg _) (add_nonneg hBpos.le hlogn_nn)
          linarith only [h1]
        linarith only [hcs, ht1, ht2]
      have hbad : |(1 / ((Iq K A : ℝ) * (Iq K B : ℝ))) *
          ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ I_bad, (lambdaK (N.1 + P * Q) : ℝ)| ≤
          2 * Real.sqrt ((n : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) := by
        have hbad_cnt : (I_bad.card : ℝ) * (B : ℝ) ≤ (n : ℝ) := by
          have h1 : I_bad.card ≤ n / B := N.2.2 ▸ card_irred_dvd_le N.2.1.ne_zero (by omega : 1 ≤ B)
          have h2 : I_bad.card * B ≤ n := (Nat.mul_le_mul_right B h1).trans (Nat.div_mul_le_self n B)
          exact_mod_cast h2
        have hIB_lo : (qK K : ℝ) ^ B ≤ 2 * (B : ℝ) * (Iq K B : ℝ) := by
          have := Iq_lower_bound (K := K) (by omega : 1 ≤ B)
          exact_mod_cast (by linarith : qK K ^ B ≤ 2 * B * Iq K B)
        have hratio : (I_bad.card : ℝ) / (Iq K B : ℝ) ≤ 2 * ((n : ℝ) / (qK K : ℝ) ^ B) := by
          rw [← mul_div_assoc, div_le_div_iff₀ hIB_pos (pow_pos hqpos B)]
          have h1 : (I_bad.card : ℝ) * (qK K : ℝ) ^ B * (B : ℝ) ≤ 2 * (n : ℝ) * (Iq K B : ℝ) * (B : ℝ) := by
            calc _ = ((I_bad.card : ℝ) * (B : ℝ)) * (qK K : ℝ) ^ B := by ring
              _ ≤ (n : ℝ) * (2 * (B : ℝ) * (Iq K B : ℝ)) :=
                  mul_le_mul hbad_cnt hIB_lo (pow_nonneg hqpos.le B) hn_pos.le
              _ = _ := by ring
          nlinarith only [h1, hBpos]
        have hnq_le : (n : ℝ) / (qK K : ℝ) ^ B ≤ Real.sqrt ((n : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) := by
          refine Real.le_sqrt_of_sq_le ?_
          have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
          have h1 : (n : ℝ) / (qK K : ℝ) ^ B ≤ 1 :=
            (div_le_one (pow_pos hqpos B)).mpr (by nlinarith only [hqB_sm, hB1, hn_pos])
          have h2 : (n : ℝ) / (qK K : ℝ) ^ B ≤ (n : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B :=
            div_le_div_of_nonneg_right (by nlinarith only [hB1, hn_pos]) (pow_nonneg hqpos.le B)
          nlinarith only [h1, h2, div_nonneg hn_pos.le (pow_nonneg hqpos.le B)]
        have hsum_b : |∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ I_bad, (lambdaK (N.1 + P * Q) : ℝ)| ≤
            (Iq K A : ℝ) * (I_bad.card : ℝ) := by
          calc _ ≤ ∑ P ∈ monicIrredFinsetK K A, |∑ Q ∈ I_bad, (lambdaK (N.1 + P * Q) : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _P ∈ monicIrredFinsetK K A, ∑ _Q ∈ I_bad, (1 : ℝ) :=
                Finset.sum_le_sum (fun P _ => (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum (fun Q _ => hlam_le _)))
            _ = (Iq K A : ℝ) * (I_bad.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, Iq]
        rw [one_div_mul_eq_div, abs_div, abs_of_pos (mul_pos hIA_pos hIB_pos)]
        calc _ ≤ ((Iq K A : ℝ) * (I_bad.card : ℝ)) / ((Iq K A : ℝ) * (Iq K B : ℝ)) :=
              div_le_div_of_nonneg_right hsum_b (mul_nonneg hIA_pos.le hIB_pos.le)
          _ = (I_bad.card : ℝ) / (Iq K B : ℝ) := by field_simp [hIA_pos.ne', hIB_pos.ne']
          _ ≤ 2 * ((n : ℝ) / (qK K : ℝ) ^ B) := hratio
          _ ≤ 2 * Real.sqrt ((n : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) := by linarith only [hnq_le]
      rw [hsplit, mul_add]
      have htri := abs_add_le
        ((1 / ((Iq K A : ℝ) * (Iq K B : ℝ))) * ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ I_good, (lambdaK (P * Q + N.1) : ℝ))
        ((1 / ((Iq K A : ℝ) * (Iq K B : ℝ))) * ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ I_bad, (lambdaK (N.1 + P * Q) : ℝ))
      have hC_ge4 : (4 : ℝ) ≤ C := by dsimp only [C]; linarith only [Real.sqrt_nonneg (4 * C_off), Real.sqrt_nonneg (2 * (A₀ : ℝ))]
      have hC_ge_s : Real.sqrt (4 * C_off) ≤ C := by dsimp only [C]; linarith only [Real.sqrt_nonneg (2 * (A₀ : ℝ))]
      have hs1 := mul_le_mul_of_nonneg_right hC_ge4 hnn1
      have hs2 := mul_le_mul_of_nonneg_right hC_ge_s hnn2
      linarith only [htri, hgood, hbad, hs1, hs2]

end GeneralChar2Field

/-! ## Explicit Fixed-`q = 2` (`K = ZMod 2`) Main Theorems -/

/-- **Patched Theorem 5B-1, Statement 3a over `𝔽₂[X]` (`q = 2` fixed, unconditional, zero Weil RH)**:
for all `2 ≤ B`, `2000 * B ≤ A`, and every nonzero `h ∈ 𝔽₂[X]` with `deg h < B`:
`|(I₂(A) I₂(B))⁻¹ ∑_{P ∈ I_A} ∑_{Q ∈ I_B} λ(P Q + h)| ≤ C * (√((A + B) B / 2^B) + (B + log(A + B)) / √(A + B))`. -/
theorem thm_q2_shifted_semiprime_liouville_chowla :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B : ℕ), 2 ≤ B → 2000 * B ≤ A →
      ∀ (h : (ZMod 2)[X]), h ≠ 0 → h.natDegree < B →
        |(1 / ((Iq (ZMod 2) A : ℝ) * (Iq (ZMod 2) B : ℝ))) *
          ∑ P ∈ monicIrredFinsetK (ZMod 2) A, ∑ Q ∈ monicIrredFinsetK (ZMod 2) B,
            (lambdaK (P * Q + h) : ℝ)| ≤
          C * (Real.sqrt (((A + B : ℕ) : ℝ) * (B : ℝ) / (2 : ℝ) ^ B) +
            ((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / Real.sqrt ((A + B : ℕ) : ℝ)) := by
  have hq2 : (qK (ZMod 2) : ℝ) = 2 := by unfold qK; norm_num
  simpa [hq2] using thm_Fq_shifted_semiprime_liouville_chowla (K := ZMod 2)

/-- **Patched Theorem 5B-1, Statement 3b over `𝔽₂[X]` (`q = 2` fixed, unconditional & uniform in `N`, zero Weil RH)**:
for all `n ≥ 4`, `2 ≤ B`, `2000 * B ≤ n - 1 - B`, and **every** monic polynomial `N ∈ ℳ_n(𝔽₂)`:
`|(I₂(n - 1 - B) I₂(B))⁻¹ ∑_{P ∈ I_{n-1-B}} ∑_{Q ∈ I_B} λ(N + P Q)| ≤ C * (√(n B / 2^B) + (B + log n) / √n)`.
In particular, throughout `3 log₂ n ≤ B = o(√n)`, the RHS is `o(1)` uniformly in `N`! -/
theorem thm_q2_binary_goldbach_liouville_uniform :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n B : ℕ), 4 ≤ n → 2 ≤ B → 2000 * B ≤ n - 1 - B →
      ∀ (N : MonicDegK (ZMod 2) n),
        |(1 / ((Iq (ZMod 2) (n - 1 - B) : ℝ) * (Iq (ZMod 2) B : ℝ))) *
          ∑ P ∈ monicIrredFinsetK (ZMod 2) (n - 1 - B), ∑ Q ∈ monicIrredFinsetK (ZMod 2) B,
            (lambdaK (N.1 + P * Q) : ℝ)| ≤
          C * (Real.sqrt ((n : ℝ) * (B : ℝ) / (2 : ℝ) ^ B) +
            ((B : ℝ) + Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
  have hq2 : (qK (ZMod 2) : ℝ) = 2 := by unfold qK; norm_num
  simpa [hq2] using thm_Fq_binary_goldbach_liouville_uniform (K := ZMod 2)

end SuperPolyChar2.Part36c
