import SuperPolyChar2.Part33c1OffDiagParamsAndSteps

/-!
# Frontier 4B — Part 33c: Unconditional Fixed-`q = 2` Shifted-Semiprime Chowla & Uniform Binary-Goldbach Möbius Cancellation

Connects `Part32b1GenLamLocalFactors` + `Part32b2GenLamVdCEngine` + `Part33aSelberg1DApModQ` +
`Part33bRankinGcdAndDegDrop` + `Part29c1.quadrant_l1_le_of_good_and_l2` to prove BOTH unconditional
theorems of **Patched Theorem 4B-1** over any characteristic-2 finite field `K` (and specialized
explicitly to `K = ZMod 2`, i.e. fixed `q = 2`):

1. **Patched Theorem 4B-1, Statement 1 (`thm_Fq_shifted_semiprime_chowla` & `thm_q2_shifted_semiprime_chowla`)**:
   For any `k ≥ 1`, pairwise distinct nonzero `h : Fin k → K[X]`, and `A, B` with `n = A + B ≥ 4`,
   `2 ≤ B`, `∀ i, (h i).natDegree < B`, and `100 * k^2 * B ≤ A`:
   `|(I(A) * I(B))⁻¹ * ∑_{P ∈ I_A} ∑_{Q ∈ I_B} ∏_{i=1}^k μ(P Q + h_i)| ≤ C * (√(n B / q^B) + (B + log n) / √n)`.
   Also includes `cor_q2_strip_zero_shift` when one shift is `0` and `B < A`.

2. **Patched Theorem 4B-1, Statement 2 (`thm_Fq_binary_goldbach_mobius_uniform` & `thm_q2_binary_goldbach_mobius_uniform`)**:
   Uniformly over **all** monic `N : MonicDegK K n` with `n ≥ 4`, `2 ≤ B`, `100 * B ≤ A := n - 1 - B`:
   `|(I(A) * I(B))⁻¹ * ∑_{P ∈ I_A} ∑_{Q ∈ I_B} μ(N + P Q)| ≤ C * (√(n B / q^B) + (B + log n) / √n)`.
-/

namespace SuperPolyChar2.Part33c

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
open SuperPolyChar2.Part33c1
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## Section 1: Unified Off-Diagonal Correlation Bound (2D Quadrant Assembly) -/

set_option maxHeartbeats 1600000 in
/-- **Unified Off-Diagonal Bilinear Correlation Bound**:
for any `k ≥ 1`, there exist `A₀ ≥ 200` and `C_off > 0` (depending ONLY on `K` and `k`,
completely uniform in `A, B, Q₁, Q₂, h`!) such that for all `A ≥ A₀`, `2 ≤ B`, `100 * k^2 * B ≤ A`,
distinct monic irreducibles `Q₁ ≠ Q₂` of degree `B`, and `h : Fin k → K[X]` satisfying:
- `∀ i, ¬ (Q₁ ∣ h i) ∧ ¬ (Q₂ ∣ h i)`,
- `∀ i j, i ≠ j → h i ≠ h j ∧ (h i).natDegree < B`,
- `∀ i, (h i).natDegree ≤ A + B + 1`,
we have:
`|(1 / q^A) * ∑ a : MonicDegK K A, ∏ i : Fin k, muK (a.1 * Q₁ + h i) * muK (a.1 * Q₂ + h i)| ≤ C_off * ((B + log A) / A)^2`. -/
theorem abs_offdiag_semiprime_corr_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ A₀ : ℕ, 200 ≤ A₀ ∧ ∃ C_off : ℝ, 0 < C_off ∧
      ∀ (A B : ℕ), A₀ ≤ A → 2 ≤ B → 100 * k ^ 2 * B ≤ A →
      ∀ (Q₁ Q₂ : K[X]), Q₁ ∈ monicIrredFinsetK K B → Q₂ ∈ monicIrredFinsetK K B → Q₁ ≠ Q₂ →
      ∀ (h : Fin k → K[X]),
        (∀ i, ¬ (Q₁ ∣ h i) ∧ ¬ (Q₂ ∣ h i)) →
        (∀ i j, i ≠ j → h i ≠ h j ∧ (h i).natDegree < B) →
        (∀ i, (h i).natDegree ≤ A + B + 1) →
        letI : Fintype (MonicDegK K A) := fintypeMonicDegK K A
        |(1 / (qK K : ℝ) ^ A) *
          ∑ a : MonicDegK K A,
            (∏ i : Fin k, (muK (a.1 * Q₁ + h i) * muK (a.1 * Q₂ + h i) : ℤ) : ℝ)| ≤
          C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2 := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by linarith
  have hlogq : 0 < Real.log (qK K : ℝ) := Real.log_pos (by linarith)
  obtain ⟨M₀, hM0, hP_ex⟩ := exists_semiprime_params_K (K := K) hk
  set Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  set B_log : ℝ := ((vdcExpThreshold (16 * k) 4 : ℝ) + 20) / Real.log (qK K : ℝ) +
    (16 * (3 * (16 * k) + 2 + 1) + 20 : ℝ) + 2 * (5 / Real.log (qK K : ℝ) + 2) + 20
  set Cδ : ℝ := (2 * (k : ℝ)) * (4 + 2 * Csqf + 6 * B_log + 512) + 16 * (k : ℝ) ^ 2
  set C₁ : ℝ := vdcPowConst (8 * k) 1 (4 * k)
  set CL2 : ℝ := 16 * (k : ℝ) ^ 2 * 3 + vdcPowConst (16 * k) 1 (8 * k)
  set C_m : ℝ := C₁ + Cδ ^ 2 + Real.sqrt (Cδ * CL2)
  set C_off : ℝ := 16 * C_m
  have hCδ_pos : 0 < Cδ := by dsimp only [Cδ, Csqf, B_log]; positivity
  have hC1_nn : 0 ≤ C₁ := by unfold C₁ vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hCL2_nn : 0 ≤ CL2 := by unfold CL2 vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hCm_pos : 0 < C_m := by dsimp only [C_m]; have := Real.sqrt_nonneg (Cδ * CL2); nlinarith
  refine ⟨2 * M₀ + 2, by nlinarith, C_off, by dsimp only [C_off]; positivity,
    fun A B hA hB2 hBA Q₁ Q₂ hQ1 hQ2 hQne h hndQ hdist hdeg_h => ?_⟩
  let _ : Fintype (MonicDegK K A) := fintypeMonicDegK K A
  obtain ⟨hQ1m, hQ1irr, hQ1B⟩ := mem_monicIrredFinsetK_iff.mp hQ1
  obtain ⟨hQ2m, hQ2irr, hQ2B⟩ := mem_monicIrredFinsetK_iff.mp hQ2
  set m := A / 2
  have hm_ge : M₀ ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hlogm1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
    have h3 : Real.exp 1 ≤ (m : ℝ) := by
      have := Real.exp_one_lt_d9; have : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by nlinarith : 10000 ≤ m)
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hlog_le : Real.log (m : ℝ) ≤ Real.log (A : ℝ) :=
    Real.log_le_log hm_pos (by exact_mod_cast (by omega : m ≤ A))
  obtain ⟨P⟩ := hP_ex m hm_ge
  have hfit_lin_top : 200 * (P.j₀ + P.κ₀ + P.hstar + P.j₁ + 10) ≤ m := by have := P.hfit; nlinarith
  have hDg_le_top : P.D_gcd ≤ m / 100 := by rw [P.hDgcd_def]; exact Nat.div_le_div_left (by nlinarith) (by decide)
  -- Square-slope lift: `muK (a * Q_r + h i) = - muK (Q_r^2 * a + Q_r * h i)`
  have hsq_lift : ∀ a : K[X],
      (∏ i : Fin k, muK (a * Q₁ + h i) * muK (a * Q₂ + h i)) =
      ∏ r : Bool, ∏ i : Fin k,
        muK (((if r then Q₂ else Q₁) * split0K a + split0K ((if r then Q₂ else Q₁) * h i)) ^ 2 +
          Polynomial.X * ((if r then Q₂ else Q₁) * split1K a + split1K ((if r then Q₂ else Q₁) * h i)) ^ 2) := fun a => by
    have hpair : ∀ i : Fin k,
        muK (a * Q₁ + h i) * muK (a * Q₂ + h i) =
        muK (Q₁ ^ 2 * a + Q₁ * h i) * muK (Q₂ ^ 2 * a + Q₂ * h i) := fun i => by
      have hc1 : IsCoprime Q₁ (a * Q₁ + h i) := hQ1irr.coprime_iff_not_dvd.mpr
        (fun hd => (hndQ i).1 ((dvd_add_right (dvd_mul_left Q₁ a)).mp hd))
      have hc2 : IsCoprime Q₂ (a * Q₂ + h i) := hQ2irr.coprime_iff_not_dvd.mpr
        (fun hd => (hndQ i).2 ((dvd_add_right (dvd_mul_left Q₂ a)).mp hd))
      have h1 : muK (Q₁ ^ 2 * a + Q₁ * h i) = - muK (a * Q₁ + h i) := by
        rw [show Q₁ ^ 2 * a + Q₁ * h i = Q₁ * (a * Q₁ + h i) by ring, muK_mul_coprime hc1, muK_irreducible hQ1irr]; ring
      have h2 : muK (Q₂ ^ 2 * a + Q₂ * h i) = - muK (a * Q₂ + h i) := by
        rw [show Q₂ ^ 2 * a + Q₂ * h i = Q₂ * (a * Q₂ + h i) by ring, muK_mul_coprime hc2, muK_irreducible hQ2irr]; ring
      rw [h1, h2]; ring
    have hfrob_id : ∀ (Q H : K[X]),
        Q ^ 2 * a + Q * H =
          (Q * split0K a + split0K (Q * H)) ^ 2 + Polynomial.X * (Q * split1K a + split1K (Q * H)) ^ 2 := fun Q H => by
      rw [CharTwo.add_sq, CharTwo.add_sq]
      have ha_sp := frobenius_split_exists_K a
      have hQH_sp := frobenius_split_exists_K (Q * H)
      calc Q ^ 2 * a + Q * H
          = Q ^ 2 * (split0K a ^ 2 + Polynomial.X * split1K a ^ 2) +
              (split0K (Q * H) ^ 2 + Polynomial.X * split1K (Q * H) ^ 2) := by
            conv_lhs => rw [ha_sp, hQH_sp]
        _ = _ := by ring
    rw [Fintype.prod_bool, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [hpair i, mul_comm, hfrob_id Q₁ (h i), hfrob_id Q₂ (h i)]
    simp only [↓reduceIte, Bool.false_eq_true]
  -- Define conductor shifts `Qof`, `Eof`, `Dof` indexed by `Bool × Fin k`
  let Qof : Bool × Fin k → K[X] := fun ri => if ri.1 then Q₂ else Q₁
  let Eof : Bool × Fin k → K[X] := fun ri => split0K (Qof ri * h ri.2)
  let Dof : Bool × Fin k → K[X] := fun ri => split1K (Qof ri * h ri.2)
  have hQm_ri : ∀ ri, (Qof ri).Monic := fun ri => by dsimp only [Qof]; split_ifs <;> assumption
  have hQirr_ri : ∀ ri, Irreducible (Qof ri) := fun ri => by dsimp only [Qof]; split_ifs <;> assumption
  have hQB_ri : ∀ ri, (Qof ri).natDegree = B := fun ri => by dsimp only [Qof]; split_ifs <;> assumption
  have hnd_ri : ∀ ri, ¬ (Qof ri ∣ Eof ri) ∧ ¬ (Qof ri ∣ Dof ri) := fun ri => by
    rcases ri with ⟨b, i⟩; cases b
    · simpa [Qof, Eof, Dof] using isCoprime_split_of_irred_not_dvd hQ1m hQ1irr (by rw [hQ1B]; exact hB2) (hndQ i).1
    · simpa [Qof, Eof, Dof] using isCoprime_split_of_irred_not_dvd hQ2m hQ2irr (by rw [hQ2B]; exact hB2) (hndQ i).2
  have hE_deg : ∀ ri, (Eof ri).natDegree ≤ m + B + 1 := fun ri => by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => ?_)
    rw [coeff_split0K]
    have hQH : (Qof ri * h ri.2).natDegree ≤ A + 2 * B + 1 :=
      Polynomial.natDegree_mul_le.trans (by rw [hQB_ri ri]; have := hdeg_h ri.2; omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hD_deg : ∀ ri, (Dof ri).natDegree ≤ m + B := fun ri => by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => ?_)
    rw [coeff_split1K]
    have hQH : (Qof ri * h ri.2).natDegree ≤ A + 2 * B + 1 :=
      Polynomial.natDegree_mul_le.trans (by rw [hQB_ri ri]; have := hdeg_h ri.2; omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hcross_ne : ∀ ri₁ ri₂ : Bool × Fin k, ri₁ ≠ ri₂ →
      Qof ri₂ * Dof ri₁ + Qof ri₁ * Dof ri₂ ≠ 0 ∧ Qof ri₂ * Eof ri₁ + Qof ri₁ * Eof ri₂ ≠ 0 := fun ri₁ ri₂ hne => by
    rcases ri₁ with ⟨r₁, i₁⟩; rcases ri₂ with ⟨r₂, i₂⟩
    by_cases hr : r₁ = r₂
    · subst hr
      have hi : i₁ ≠ i₂ := fun h' => hne (by rw [h'])
      obtain ⟨h1, h2⟩ := sameQ_diff_ne_zero_of_ne_shift (hQm_ri (r₁, i₁)) (hQirr_ri (r₁, i₁))
        (by rw [hQB_ri]; exact hB2) (hdist i₁ i₂ hi).1 (by rw [hQB_ri]; exact (hdist i₁ i₂ hi).2)
        (by rw [hQB_ri]; exact (hdist i₂ i₁ hi.symm).2)
      have hQ0 : Qof (r₁, i₁) ≠ 0 := (hQm_ri (r₁, i₁)).ne_zero
      have hQeq : Qof (r₁, i₂) = Qof (r₁, i₁) := rfl
      rw [hQeq, ← mul_add, ← mul_add]
      exact ⟨mul_ne_zero hQ0 h1, mul_ne_zero hQ0 h2⟩
    · cases r₁ <;> cases r₂
      · exact absurd rfl hr
      · exact crossDet_ne_zero_of_ne_irred_not_dvd hQ1m hQ1irr (hQ1B.symm ▸ hB2) hQ2m hQ2irr hQne (hndQ i₁).1
      · exact crossDet_ne_zero_of_ne_irred_not_dvd hQ2m hQ2irr (hQ2B.symm ▸ hB2) hQ1m hQ1irr hQne.symm (hndQ i₁).2
      · exact absurd rfl hr
  -- Core 2D Quadrant matrix bound (parametrized over `S₁, S₀` with box sizes `m₁, m₀ ∈ {m, m + 1}`!)
  have hquad_core : ∀ (α₁ α₀ : Type _) [Fintype α₁] [Fintype α₀] [DecidableEq α₁] [DecidableEq α₀]
      (val₁ : α₁ → K[X]) (val₀ : α₀ → K[X]) (m₁ m₀ : ℕ),
      (m₁ = m) → (m₀ = m ∨ m₀ = m + 1) →
      (Fintype.card α₁ = qK K ^ m₁) → (Fintype.card α₀ = qK K ^ m₀) →
      (∀ a₁ : α₁, (val₁ a₁).natDegree ≤ m₁) → (∀ a₀ : α₀, (val₀ a₀).natDegree ≤ m₀) →
      -- Sub-box partition axioms for `α₁` and `α₀`
      (∀ f : K[X] → ℤ,
        letI : Fintype (Polynomial.degreeLT K P.K_top) := fintypeDegreeLTK K P.K_top
        (∑ a₀ : α₀, f (val₀ a₀)) =
          ∑ top : Polynomial.degreeLT K P.K_top,
            ∑ x ∈ subBoxK ((m₀ - P.K_top + 1) / 2) ((m₀ - P.K_top) / 2) 0,
              f ((if m₀ = m then Polynomial.X ^ m₀ else 0) + top.1 * Polynomial.X ^ (m₀ - P.K_top) + frobNormMapK x)) →
      (∀ f : K[X] → ℤ,
        letI : Fintype (Polynomial.degreeLT K P.K_top) := fintypeDegreeLTK K P.K_top
        (∑ a₁ : α₁, f (val₁ a₁)) =
          ∑ top : Polynomial.degreeLT K P.K_top,
            ∑ x ∈ subBoxK ((m₁ - P.K_top + 1) / 2) ((m₁ - P.K_top) / 2) 0,
              f ((if m₀ = m then 0 else Polynomial.X ^ m₁) + top.1 * Polynomial.X ^ (m₁ - P.K_top) + frobNormMapK x)) →
      -- Density transfer axioms for `α₁` and `α₀`
      (∀ (Q C : K[X]) (pred : K[X] → Prop),
        letI : Fintype (Polynomial.degreeLT K m₁) := fintypeDegreeLTK K m₁
        ∃ C' : K[X], (¬ (Q ∣ C) → ¬ (Q ∣ C')) ∧
          (∀ d : ℕ, C.natDegree ≤ d → Q.natDegree + m₁ ≤ d → C'.natDegree ≤ d) ∧
          ((Finset.univ : Finset α₁).filter (fun a₁ => pred (Q * val₁ a₁ + C))).card =
            ((Finset.univ : Finset (Polynomial.degreeLT K m₁)).filter (fun t => pred (Q * t.1 + C'))).card) →
      (∀ (Q C : K[X]) (pred : K[X] → Prop),
        letI : Fintype (Polynomial.degreeLT K m₀) := fintypeDegreeLTK K m₀
        ∃ C' : K[X], (¬ (Q ∣ C) → ¬ (Q ∣ C')) ∧
          (∀ d : ℕ, C.natDegree ≤ d → Q.natDegree + m₀ ≤ d → C'.natDegree ≤ d) ∧
          ((Finset.univ : Finset α₀).filter (fun a₀ => pred (Q * val₀ a₀ + C))).card =
            ((Finset.univ : Finset (Polynomial.degreeLT K m₀)).filter (fun t => pred (Q * t.1 + C'))).card) →
      -- Cross-gcd transfer axioms for `α₁` and `α₀`
      (∀ (Q₁' Q₂' C₁' C₂' : K[X]), Q₁'.Monic → Irreducible Q₁' → ¬ (Q₁' ∣ C₁') →
        Q₂' * C₁' + Q₁' * C₂' ≠ 0 → (Q₂' * C₁' + Q₁' * C₂').natDegree ≤ 2 * m →
        (((Finset.univ : Finset α₁).filter (fun a₁ =>
          P.D_gcd < (monicGcdK (Q₁' * val₁ a₁ + C₁') (Q₂' * val₁ a₁ + C₂')).natDegree)).card : ℝ) / (qK K : ℝ) ^ m₁ ≤
          3 / (m : ℝ) ^ 4) →
      (∀ (Q₁' Q₂' C₁' C₂' : K[X]), Q₁'.Monic → Irreducible Q₁' → ¬ (Q₁' ∣ C₁') →
        Q₂' * C₁' + Q₁' * C₂' ≠ 0 → (Q₂' * C₁' + Q₁' * C₂').natDegree ≤ 2 * m →
        (((Finset.univ : Finset α₀).filter (fun a₀ =>
          P.D_gcd < (monicGcdK (Q₁' * val₀ a₀ + C₁') (Q₂' * val₀ a₀ + C₂')).natDegree)).card : ℝ) / (qK K : ℝ) ^ m₀ ≤
          3 / (m : ℝ) ^ 4) →
      |(1 / ((qK K : ℝ) ^ m₁ * (qK K : ℝ) ^ m₀)) *
        ∑ a₁ : α₁, ∑ a₀ : α₀,
          (∏ ri : Bool × Fin k, muK ((Qof ri * val₀ a₀ + Eof ri) ^ 2 + Polynomial.X * (Qof ri * val₁ a₁ + Dof ri) ^ 2) : ℝ)| ≤
        C_m * (((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ)) ^ 2 := by
    intro α₁ α₀ _ _ _ _ val₁ val₀ m₁ m₀ hm₁ hm₀ hcard₁ hcard₀ hdeg₁ hdeg₀ hpart₀ hpart₁ htr₁ htr₀ hcross₁ hcross₀
    set mBox₀ := m₀ - P.K_top
    set mBox₁ := m₁ - P.K_top
    set S₁ : Finset α₁ := Finset.univ
    set S₀ : Finset α₀ := Finset.univ
    have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m₁ := by dsimp only [S₁]; rw [Finset.card_univ, hcard₁]; push_cast; rfl
    have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ m₀ := by dsimp only [S₀]; rw [Finset.card_univ, hcard₀]; push_cast; rfl
    have hS₁ne : S₁.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, hcard₁]; exact pow_pos (qK_pos (K := K)) _)
    have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, hcard₀]; exact pow_pos (qK_pos (K := K)) _)
    let Mat : α₁ → α₀ → ℤ := fun a₁ a₀ =>
      ∏ ri : Bool × Fin k, muK ((Qof ri * val₀ a₀ + Eof ri) ^ 2 + Polynomial.X * (Qof ri * val₁ a₁ + Dof ri) ^ 2)
    have hMat_abs : ∀ a₁ ∈ S₁, ∀ a₀ ∈ S₀, |Mat a₁ a₀| ≤ 1 := fun a₁ _ a₀ _ => by
      dsimp only [Mat]; rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_muK_le_one _)).trans_eq Finset.prod_const_one
    set E₁ : Finset α₁ := S₁.filter (fun a₁ =>
      (∃ ri : Bool × Fin k, isBadSingleCondK (m + B - P.κ₀) (m + B) P.j₀ P.hstar P.D₀
        (mBox₀ - P.j₀) (m + B) ((mBox₀ - P.j₀) / 2) ((mBox₀ + 1) / 2) (Qof ri * val₁ a₁ + Dof ri)) ∨
      (∃ p ∈ ((Finset.univ : Finset (Bool × Fin k)) ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2),
        P.D_gcd < (monicGcdK (Qof p.1 * val₁ a₁ + Dof p.1) (Qof p.2 * val₁ a₁ + Dof p.2)).natDegree))
    set E₀ : Finset α₀ := S₀.filter (fun a₀ =>
      (∃ ri : Bool × Fin k, isBadSingleCondK (m + B - P.κ₀) (m + B + 1) P.j₀ P.hstar P.D₀
        (mBox₁ - P.j₀) (m + B + 1) ((mBox₁ - P.j₀) / 2) ((mBox₁ + 1) / 2) (Qof ri * val₀ a₀ + Eof ri)) ∨
      (∃ p ∈ ((Finset.univ : Finset (Bool × Fin k)) ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2),
        P.D_gcd < (monicGcdK (Qof p.1 * val₀ a₀ + Eof p.1) (Qof p.2 * val₀ a₀ + Eof p.2)).natDegree))
    have hB_le_m : 50 * k ^ 2 * B ≤ m := by
      have : 2 * (50 * k ^ 2 * B) ≤ A := by linarith
      dsimp only [m]; omega
    have hB_lin : 50 * B ≤ m := (Nat.mul_le_mul_right B (show 50 ≤ 50 * k ^ 2 by nlinarith)).trans hB_le_m
    have hfit_lin : 200 * (P.j₀ + P.κ₀ + P.hstar + P.j₁ + 10) ≤ m := by have := P.hfit; nlinarith
    -- (1) Good-row average `Q₁ ≤ C₁ / m^3` (delegated to `Part33c1.good_row_step1_avg_le`)
    have hQ₁ : (∑ a₁ ∈ S₁ \ E₁, |(∑ a₀ ∈ S₀, (Mat a₁ a₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤ C₁ / (m : ℝ) ^ 3 := by
      have hpt : ∀ a₁ ∈ S₁ \ E₁, |(∑ a₀ ∈ S₀, (Mat a₁ a₀ : ℝ))| / (qK K : ℝ) ^ m₀ ≤ C₁ / (m : ℝ) ^ 3 := fun a₁ ha₁ => by
        have hnotbad : ¬ ((∃ ri : Bool × Fin k, isBadSingleCondK (m + B - P.κ₀) (m + B) P.j₀ P.hstar P.D₀
            (mBox₀ - P.j₀) (m + B) ((mBox₀ - P.j₀) / 2) ((mBox₀ + 1) / 2) (Qof ri * val₁ a₁ + Dof ri)) ∨
          (∃ p ∈ ((Finset.univ : Finset (Bool × Fin k)) ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2),
            P.D_gcd < (monicGcdK (Qof p.1 * val₁ a₁ + Dof p.1) (Qof p.2 * val₁ a₁ + Dof p.2)).natDegree)) :=
          fun hb => (Finset.mem_sdiff.mp ha₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        push Not at hnotbad
        have h1 := good_row_step1_avg_le hk (by nlinarith : 10000 * k ^ 2 ≤ m) hB2 hB_le_m hm₀ P
          hQ1m hQ2m hQ1B hQ2B Eof Dof hE_deg hD_deg val₀ hpart₀ (val₁ a₁) (hm₁ ▸ hdeg₁ a₁)
          hnotbad.1 (fun ri₁ ri₂ hne => hnotbad.2 (ri₁, ri₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
        simpa [Mat, C₁, Qof] using h1
      rw [hS₁card, hS₀card]
      have hcard_le : ((S₁ \ E₁).card : ℝ) ≤ (qK K : ℝ) ^ m₁ := by
        rw [← hS₁card]; exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s := S₁) (t := E₁))
      calc _ = (∑ a₁ ∈ S₁ \ E₁, |(∑ a₀ ∈ S₀, (Mat a₁ a₀ : ℝ))| / (qK K : ℝ) ^ m₀) / (qK K : ℝ) ^ m₁ := by
            rw [← Finset.sum_div, div_div, mul_comm]
        _ ≤ (∑ _a₁ ∈ S₁ \ E₁, C₁ / (m : ℝ) ^ 3) / (qK K : ℝ) ^ m₁ :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (by positivity)
        _ = (((S₁ \ E₁).card : ℝ) / (qK K : ℝ) ^ m₁) * (C₁ / (m : ℝ) ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (C₁ / (m : ℝ) ^ 3) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard_le) (by positivity)
        _ = C₁ / (m : ℝ) ^ 3 := one_mul _
    -- (2) Good-column Gram `L²` bound `B_L2 ≤ CL2 / m^4`
    have hB_L2 : (∑ a₁ ∈ S₁, (∑ a₀ ∈ S₀ \ E₀, (Mat a₁ a₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
        CL2 / (m : ℝ) ^ 4 := by
      rw [gram_l2_expand_eq, hS₁card, hS₀card]
      set GoodPair : α₀ → α₀ → Prop := fun a₀ a₀' =>
        ∀ ri₁ ri₂ : Bool × Fin k,
          (monicGcdK (Qof ri₁ * val₀ a₀ + Eof ri₁) (Qof ri₂ * val₀ a₀' + Eof ri₂)).natDegree ≤ P.D_gcd
      -- For every fixed `a₀ ∈ S₀ \ E₀`, the set of cross-bad `a₀'` has density `≤ (4 k^2) * (3 / m^5)`
      have hcross_bad_cnt : ∀ a₀ ∈ S₀ \ E₀,
          (((S₀ \ E₀).filter (fun a₀' => ¬ GoodPair a₀ a₀')).card : ℝ) / (qK K : ℝ) ^ m₀ ≤
            16 * (k : ℝ) ^ 2 * 3 / (m : ℝ) ^ 4 := fun a₀ ha₀ => by
        have hnot0 : ¬ ((∃ ri : Bool × Fin k, isBadSingleCondK (m + B - P.κ₀) (m + B + 1) P.j₀ P.hstar P.D₀
            (mBox₁ - P.j₀) (m + B + 1) ((mBox₁ - P.j₀) / 2) ((mBox₁ + 1) / 2) (Qof ri * val₀ a₀ + Eof ri)) ∨
          (∃ p ∈ ((Finset.univ : Finset (Bool × Fin k)) ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2),
            P.D_gcd < (monicGcdK (Qof p.1 * val₀ a₀ + Eof p.1) (Qof p.2 * val₀ a₀ + Eof p.2)).natDegree)) :=
          fun hb => (Finset.mem_sdiff.mp ha₀).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        push Not at hnot0
        have hU_ne : ∀ ri, Qof ri * val₀ a₀ + Eof ri ≠ 0 := fun ri h0 => hnot0.1 ri (Or.inl h0)
        have hU_deg : ∀ ri, (Qof ri * val₀ a₀ + Eof ri).natDegree ≤ 2 * m := fun ri =>
          (Polynomial.natDegree_add_le _ _).trans (max_le
            (Polynomial.natDegree_mul_le.trans (by rw [hQB_ri ri]; have := hdeg₀ a₀; omega))
            (by have := hE_deg ri; omega))
        have hcov : (S₀ \ E₀).filter (fun a₀' => ¬ GoodPair a₀ a₀') ⊆
            ((Finset.univ : Finset (Bool × Fin k)) ×ˢ Finset.univ).biUnion (fun p =>
              (Finset.univ : Finset α₀).filter (fun a₀' =>
                P.D_gcd < (monicGcdK (Qof p.2 * val₀ a₀' + Eof p.2) (Qof p.1 * val₀ a₀ + Eof p.1)).natDegree)) := by
          intro a₀' ha'
          have hng := (Finset.mem_filter.mp ha').2
          dsimp only [GoodPair] at hng; push Not at hng
          obtain ⟨ri₁, ri₂, hgt⟩ := hng
          have hsym : (monicGcdK (Qof ri₁ * val₀ a₀ + Eof ri₁) (Qof ri₂ * val₀ a₀' + Eof ri₂)).natDegree =
              (monicGcdK (Qof ri₂ * val₀ a₀' + Eof ri₂) (Qof ri₁ * val₀ a₀ + Eof ri₁)).natDegree := by
            have h1 : monicGcdK (Qof ri₁ * val₀ a₀ + Eof ri₁) (Qof ri₂ * val₀ a₀' + Eof ri₂) ∣
                monicGcdK (Qof ri₂ * val₀ a₀' + Eof ri₂) (Qof ri₁ * val₀ a₀ + Eof ri₁) :=
              dvd_monicGcdK (Or.inr (hU_ne ri₁)) (monicGcdK_dvd_right (Or.inl (hU_ne ri₁))) (monicGcdK_dvd_left (Or.inl (hU_ne ri₁)))
            have h2 : monicGcdK (Qof ri₂ * val₀ a₀' + Eof ri₂) (Qof ri₁ * val₀ a₀ + Eof ri₁) ∣
                monicGcdK (Qof ri₁ * val₀ a₀ + Eof ri₁) (Qof ri₂ * val₀ a₀' + Eof ri₂) :=
              dvd_monicGcdK (Or.inl (hU_ne ri₁)) (monicGcdK_dvd_right (Or.inr (hU_ne ri₁))) (monicGcdK_dvd_left (Or.inr (hU_ne ri₁)))
            exact le_antisymm (Polynomial.natDegree_le_of_dvd h1 (monicGcdK_monic _ _).ne_zero)
              (Polynomial.natDegree_le_of_dvd h2 (monicGcdK_monic _ _).ne_zero)
          exact Finset.mem_biUnion.mpr ⟨(ri₁, ri₂), Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsym ▸ hgt⟩⟩
        have hnat : ((S₀ \ E₀).filter (fun a₀' => ¬ GoodPair a₀ a₀')).card ≤
            ∑ p ∈ (Finset.univ : Finset (Bool × Fin k)) ×ˢ Finset.univ,
              ((Finset.univ : Finset α₀).filter (fun a₀' =>
                P.D_gcd < (monicGcdK (Qof p.2 * val₀ a₀' + Eof p.2) (Qof p.1 * val₀ a₀ + Eof p.1)).natDegree)).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        have hper_p : ∀ p : (Bool × Fin k) × (Bool × Fin k),
            (((Finset.univ : Finset α₀).filter (fun a₀' =>
              P.D_gcd < (monicGcdK (Qof p.2 * val₀ a₀' + Eof p.2) (Qof p.1 * val₀ a₀ + Eof p.1)).natDegree)).card : ℝ) /
              (qK K : ℝ) ^ m₀ ≤ 3 / (m : ℝ) ^ 4 := fun p => by
          obtain ⟨C', hC'nd, _, hceq⟩ := htr₀ (Qof p.2) (Eof p.2) (fun f => P.D_gcd < (monicGcdK f (Qof p.1 * val₀ a₀ + Eof p.1)).natDegree)
          let _ : Fintype (Polynomial.degreeLT K m₀) := fintypeDegreeLTK K m₀
          have hceq' : ((Finset.univ : Finset α₀).filter (fun a₀' =>
              P.D_gcd < (monicGcdK (Qof p.2 * val₀ a₀' + Eof p.2) (Qof p.1 * val₀ a₀ + Eof p.1)).natDegree)).card =
              ((Finset.univ : Finset (Polynomial.degreeLT K m₀)).filter (fun t =>
                P.D_gcd < (monicGcdK (Qof p.2 * t.1 + C') (Qof p.1 * val₀ a₀ + Eof p.1)).natDegree)).card := by
            convert hceq
          rw [hceq']
          have hαpos : (0 : ℝ) < 1 / (2 * (P.j₁ : ℝ)) := by have := P.hj1_1; positivity
          have hαhalf : 1 / (2 * (P.j₁ : ℝ)) ≤ 1 / 2 := by
            have h1 : (1 : ℝ) ≤ (P.j₁ : ℝ) := by exact_mod_cast P.hj1_1
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          have hDg_le : P.D_gcd ≤ m / 100 := by rw [P.hDgcd_def]; exact Nat.div_le_div_left (by nlinarith) (by decide)
          have hgcd := density_apModQ_gcd_with_fixed_G_le (m := m₀) (j₁ := P.j₁) (D_gcd := P.D_gcd)
            P.hj1_1 (by omega)
            hαpos hαhalf (hQm_ri p.2) (hQirr_ri p.2) (hC'nd (hnd_ri p.2).1) (hU_ne p.1)
          refine hgcd.trans ?_
          have h1 : ((Qof p.1 * val₀ a₀ + Eof p.1).natDegree : ℝ) * (qK K : ℝ) ^ (-(P.j₁ : ℤ)) ≤ 2 / (m : ℝ) ^ 5 := by
            calc _ ≤ (2 * (m : ℝ)) * (1 / (m : ℝ) ^ 6) :=
                  mul_le_mul (by exact_mod_cast hU_deg p.1) P.hqj1 (by positivity) (by positivity)
              _ = 2 / (m : ℝ) ^ 5 := by field_simp [hm_pos.ne']
          have h2 : 2 / (m : ℝ) ^ 5 + 1 / (m : ℝ) ^ 5 ≤ 3 / (m : ℝ) ^ 4 := by
            rw [show 2 / (m : ℝ) ^ 5 + 1 / (m : ℝ) ^ 5 = 3 / (m : ℝ) ^ 5 by ring]
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hm1R (by decide))
          linarith [P.hrk_gcd]
        calc _ ≤ (∑ p ∈ (Finset.univ : Finset (Bool × Fin k)) ×ˢ Finset.univ,
                  (((Finset.univ : Finset α₀).filter _).card : ℝ)) / (qK K : ℝ) ^ m₀ :=
                div_le_div_of_nonneg_right (by exact_mod_cast hnat) (by positivity)
          _ = ∑ p ∈ (Finset.univ : Finset (Bool × Fin k)) ×ˢ Finset.univ,
                (((Finset.univ : Finset α₀).filter _).card : ℝ) / (qK K : ℝ) ^ m₀ := Finset.sum_div _ _ _
          _ ≤ ∑ _p ∈ (Finset.univ : Finset (Bool × Fin k)) ×ˢ Finset.univ, (3 / (m : ℝ) ^ 4) :=
                Finset.sum_le_sum (fun p _ => hper_p p)
          _ = (4 * (k : ℝ) ^ 2) * (3 / (m : ℝ) ^ 4) := by
                rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
                push_cast; ring
          _ ≤ 16 * (k : ℝ) ^ 2 * 3 / (m : ℝ) ^ 4 := by
                have h1 : (4 * (k : ℝ) ^ 2) * (3 / (m : ℝ) ^ 4) = 12 * ((k : ℝ) ^ 2 / (m : ℝ) ^ 4) := by ring
                have h2 : 16 * (k : ℝ) ^ 2 * 3 / (m : ℝ) ^ 4 = 48 * ((k : ℝ) ^ 2 / (m : ℝ) ^ 4) := by ring
                have hnn : (0 : ℝ) ≤ (k : ℝ) ^ 2 / (m : ℝ) ^ 4 := by positivity
                linarith
      -- For every cross-good pair `(a₀, a₀') ∈ (S₀ \ E₀)^2`, delegate to `Part33c1.good_col_step2_pair_le`
      have hgood_pair : ∀ a₀ ∈ S₀ \ E₀, ∀ a₀' ∈ S₀ \ E₀, GoodPair a₀ a₀' →
          |∑ a₁ ∈ S₁, (Mat a₁ a₀ : ℝ) * (Mat a₁ a₀' : ℝ)| / (qK K : ℝ) ^ m₁ ≤
            vdcPowConst (16 * k) 1 (8 * k) / (m : ℝ) ^ 4 := fun a₀ ha₀ a₀' ha₀' hgp => by
        have hnot_bad0 : ∀ a ∈ S₀ \ E₀,
            (∀ ri : Bool × Fin k, ¬ isBadSingleCondK (m + B - P.κ₀) (m + B + 1) P.j₀ P.hstar P.D₀
              (mBox₁ - P.j₀) (m + B + 1) ((mBox₁ - P.j₀) / 2) ((mBox₁ + 1) / 2) (Qof ri * val₀ a + Eof ri)) ∧
            (∀ ri₁ ri₂ : Bool × Fin k, ri₁ ≠ ri₂ →
              (monicGcdK (Qof ri₁ * val₀ a + Eof ri₁) (Qof ri₂ * val₀ a + Eof ri₂)).natDegree ≤ P.D_gcd) := fun a ha => by
          have hb : ¬ ((∃ ri : Bool × Fin k, isBadSingleCondK (m + B - P.κ₀) (m + B + 1) P.j₀ P.hstar P.D₀
              (mBox₁ - P.j₀) (m + B + 1) ((mBox₁ - P.j₀) / 2) ((mBox₁ + 1) / 2) (Qof ri * val₀ a + Eof ri)) ∨
            (∃ p ∈ ((Finset.univ : Finset (Bool × Fin k)) ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2),
              P.D_gcd < (monicGcdK (Qof p.1 * val₀ a + Eof p.1) (Qof p.2 * val₀ a + Eof p.2)).natDegree)) :=
            fun h' => (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
          push Not at hb
          exact ⟨hb.1, fun ri₁ ri₂ hne => hb.2 (ri₁, ri₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)⟩
        obtain ⟨hg0, hgcd0⟩ := hnot_bad0 a₀ ha₀
        obtain ⟨hg0', hgcd0'⟩ := hnot_bad0 a₀' ha₀'
        have h2 := good_col_step2_pair_le hk (by nlinarith : 10000 * k ^ 2 ≤ m) hB2 hB_le_m hm₁ hm₀ P
          hQ1m hQ2m hQ1B hQ2B Eof Dof hE_deg hD_deg val₁ hpart₁ (val₀ a₀) (val₀ a₀') (hdeg₀ a₀) (hdeg₀ a₀')
          hg0 hg0' hgcd0 hgcd0' hgp
        simpa [Mat, Qof] using h2
      -- Combine cross-bad and cross-good pairs in the Gram sum
      have hinner : ∀ a₀ ∈ S₀ \ E₀,
          (∑ a₀' ∈ S₀ \ E₀, (∑ a₁ ∈ S₁, (Mat a₁ a₀ : ℝ) * (Mat a₁ a₀' : ℝ))) / ((qK K : ℝ) ^ m₁ * (qK K : ℝ) ^ m₀) ≤
            CL2 / (m : ℝ) ^ 4 := fun a₀ ha₀ => by
        rw [← Finset.sum_filter_add_sum_filter_not (S₀ \ E₀) (GoodPair a₀), add_div]
        have h1 : (∑ a₀' ∈ (S₀ \ E₀).filter (GoodPair a₀), ∑ a₁ ∈ S₁, (Mat a₁ a₀ : ℝ) * (Mat a₁ a₀' : ℝ)) /
            ((qK K : ℝ) ^ m₁ * (qK K : ℝ) ^ m₀) ≤ vdcPowConst (16 * k) 1 (8 * k) / (m : ℝ) ^ 4 := by
          have hcard_g : (((S₀ \ E₀).filter (GoodPair a₀)).card : ℝ) ≤ (qK K : ℝ) ^ m₀ := by
            rw [← hS₀card]; exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
          calc _ = (∑ a₀' ∈ (S₀ \ E₀).filter (GoodPair a₀),
                    (∑ a₁ ∈ S₁, (Mat a₁ a₀ : ℝ) * (Mat a₁ a₀' : ℝ)) / (qK K : ℝ) ^ m₁) / (qK K : ℝ) ^ m₀ := by
                  rw [← Finset.sum_div, div_div]
            _ ≤ (∑ a₀' ∈ (S₀ \ E₀).filter (GoodPair a₀),
                    |∑ a₁ ∈ S₁, (Mat a₁ a₀ : ℝ) * (Mat a₁ a₀' : ℝ)| / (qK K : ℝ) ^ m₁) / (qK K : ℝ) ^ m₀ :=
                  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun _ _ => div_le_div_of_nonneg_right (le_abs_self _) (by positivity))) (by positivity)
            _ ≤ (∑ _a₀' ∈ (S₀ \ E₀).filter (GoodPair a₀), vdcPowConst (16 * k) 1 (8 * k) / (m : ℝ) ^ 4) / (qK K : ℝ) ^ m₀ :=
                  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a₀' ha' =>
                    hgood_pair a₀ ha₀ a₀' (Finset.mem_filter.mp ha').1 (Finset.mem_filter.mp ha').2)) (by positivity)
            _ = ((((S₀ \ E₀).filter (GoodPair a₀)).card : ℝ) / (qK K : ℝ) ^ m₀) * (vdcPowConst (16 * k) 1 (8 * k) / (m : ℝ) ^ 4) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ 1 * (vdcPowConst (16 * k) 1 (8 * k) / (m : ℝ) ^ 4) :=
                  mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard_g)
                    (div_nonneg (by unfold vdcPowConst vdcTailConst vdcWalshConst; positivity) (by positivity))
            _ = _ := one_mul _
        have h2 : (∑ a₀' ∈ (S₀ \ E₀).filter (fun a₀' => ¬ GoodPair a₀ a₀'), ∑ a₁ ∈ S₁, (Mat a₁ a₀ : ℝ) * (Mat a₁ a₀' : ℝ)) /
            ((qK K : ℝ) ^ m₁ * (qK K : ℝ) ^ m₀) ≤ 16 * (k : ℝ) ^ 2 * 3 / (m : ℝ) ^ 4 := by
          have htriv : ∀ a₀' ∈ S₀ \ E₀, (∑ a₁ ∈ S₁, (Mat a₁ a₀ : ℝ) * (Mat a₁ a₀' : ℝ)) ≤ (qK K : ℝ) ^ m₁ := fun a₀' ha₀' => by
            calc _ ≤ ∑ a₁ ∈ S₁, (1 : ℝ) := Finset.sum_le_sum (fun a₁ ha₁ => by
                    have h1' : |(Mat a₁ a₀ : ℝ)| ≤ 1 := by exact_mod_cast hMat_abs a₁ ha₁ a₀ (Finset.mem_sdiff.mp ha₀).1
                    have h2' : |(Mat a₁ a₀' : ℝ)| ≤ 1 := by exact_mod_cast hMat_abs a₁ ha₁ a₀' (Finset.mem_sdiff.mp ha₀').1
                    exact (le_abs_self _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (Mat a₁ a₀ : ℝ), abs_nonneg (Mat a₁ a₀' : ℝ)]))
              _ = (qK K : ℝ) ^ m₁ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hS₁card]
          calc _ ≤ (∑ _a₀' ∈ (S₀ \ E₀).filter (fun a₀' => ¬ GoodPair a₀ a₀'), (qK K : ℝ) ^ m₁) /
                  ((qK K : ℝ) ^ m₁ * (qK K : ℝ) ^ m₀) :=
                div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a₀' ha' => htriv a₀' (Finset.mem_filter.mp ha').1)) (by positivity)
            _ = (((S₀ \ E₀).filter (fun a₀' => ¬ GoodPair a₀ a₀')).card : ℝ) / (qK K : ℝ) ^ m₀ := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm ((qK K : ℝ) ^ m₁),
                  mul_div_mul_right _ _ (pow_pos hqpos m₁).ne']
            _ ≤ _ := hcross_bad_cnt a₀ ha₀
        dsimp only [CL2]; rw [add_div]; linarith
      have hcard0 : ((S₀ \ E₀).card : ℝ) ≤ (qK K : ℝ) ^ m₀ := by
        rw [← hS₀card]; exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      calc _ = (∑ a₀ ∈ S₀ \ E₀, (∑ a₀' ∈ S₀ \ E₀, ∑ a₁ ∈ S₁, (Mat a₁ a₀ : ℝ) * (Mat a₁ a₀' : ℝ)) /
                ((qK K : ℝ) ^ m₁ * (qK K : ℝ) ^ m₀)) / (qK K : ℝ) ^ m₀ := by
            rw [← Finset.sum_div, div_div, sq]; ring
        _ ≤ (∑ _a₀ ∈ S₀ \ E₀, CL2 / (m : ℝ) ^ 4) / (qK K : ℝ) ^ m₀ :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hinner) (by positivity)
        _ = (((S₀ \ E₀).card : ℝ) / (qK K : ℝ) ^ m₀) * (CL2 / (m : ℝ) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (CL2 / (m : ℝ) ^ 4) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard0) (by positivity)
        _ = CL2 / (m : ℝ) ^ 4 := one_mul _
    -- (3) Bad row & column density bounds: `|E₁|/|S₁|, |E₀|/|S₀| ≤ Cδ * (B + log m) / m`
    have hbad_single_degLT : ∀ (m_d d_max mBox_d : ℕ) (Q C : K[X]),
        (m_d = m ∨ m_d = m + 1) → (d_max = m + B ∨ d_max = m + B + 1) →
        (mBox_d = m - P.K_top ∨ mBox_d = m + 1 - P.K_top) →
        Q.Monic → Irreducible Q → Q.natDegree = B → ¬ (Q ∣ C) →
        (∀ t : Polynomial.degreeLT K m_d, Q * t.1 + C ≠ 0 → (Q * t.1 + C).natDegree ≤ d_max) →
        letI : Fintype (Polynomial.degreeLT K m_d) := fintypeDegreeLTK K m_d
        (((Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter
          (fun t => isBadSingleCondK (m + B - P.κ₀) d_max P.j₀ P.hstar P.D₀
            (mBox_d - P.j₀) d_max ((mBox_d - P.j₀) / 2) ((mBox_d + 1) / 2) (Q * t.1 + C))).card : ℝ) /
          (qK K : ℝ) ^ m_d ≤
          (4 + 2 * Csqf + 6 * B_log + 512) * ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) :=
      fun _ _ _ _ _ hm_d hd_max hmB hQm hQirr hQB hnd hdeg_le =>
        density_isBadSingleCondK_degLT_le hk (by nlinarith) hB2 hB_le_m P hm_d hd_max hmB hQm hQirr hQB hnd hdeg_le
    have hδ_gen : ∀ (γ : Type _) [Fintype γ] [DecidableEq γ] (val : γ → K[X])
        (m_d d_max mBox_d : ℕ) (Cof : Bool × Fin k → K[X]),
        (m_d = m ∨ m_d = m + 1) → (d_max = m + B ∨ d_max = m + B + 1) →
        (mBox_d = m - P.K_top ∨ mBox_d = m + 1 - P.K_top) → m_d + B ≤ d_max →
        (Fintype.card γ = qK K ^ m_d) →
        (∀ ri, ¬ (Qof ri ∣ Cof ri)) → (∀ ri, (Cof ri).natDegree ≤ d_max) →
        (∀ ri₁ ri₂, ri₁ ≠ ri₂ → Qof ri₂ * Cof ri₁ + Qof ri₁ * Cof ri₂ ≠ 0) →
        (∀ (Q C : K[X]) (pred : K[X] → Prop),
          letI : Fintype (Polynomial.degreeLT K m_d) := fintypeDegreeLTK K m_d
          ∃ C' : K[X], (¬ (Q ∣ C) → ¬ (Q ∣ C')) ∧
            (∀ d : ℕ, C.natDegree ≤ d → Q.natDegree + m_d ≤ d → C'.natDegree ≤ d) ∧
            ((Finset.univ : Finset γ).filter (fun a => pred (Q * val a + C))).card =
              ((Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter (fun t => pred (Q * t.1 + C'))).card) →
        (∀ (Q₁' Q₂' C₁' C₂' : K[X]), Q₁'.Monic → Irreducible Q₁' → ¬ (Q₁' ∣ C₁') →
          Q₂' * C₁' + Q₁' * C₂' ≠ 0 → (Q₂' * C₁' + Q₁' * C₂').natDegree ≤ 2 * m →
          (((Finset.univ : Finset γ).filter (fun a =>
            P.D_gcd < (monicGcdK (Q₁' * val a + C₁') (Q₂' * val a + C₂')).natDegree)).card : ℝ) / (qK K : ℝ) ^ m_d ≤
            3 / (m : ℝ) ^ 4) →
        ((((Finset.univ : Finset γ).filter (fun a =>
          (∃ ri : Bool × Fin k, isBadSingleCondK (m + B - P.κ₀) d_max P.j₀ P.hstar P.D₀
            (mBox_d - P.j₀) d_max ((mBox_d - P.j₀) / 2) ((mBox_d + 1) / 2) (Qof ri * val a + Cof ri)) ∨
          (∃ p ∈ ((Finset.univ : Finset (Bool × Fin k)) ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2),
            P.D_gcd < (monicGcdK (Qof p.1 * val a + Cof p.1) (Qof p.2 * val a + Cof p.2)).natDegree))).card : ℝ) /
          ((Finset.univ : Finset γ).card : ℝ)) ≤ Cδ * ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) :=
      fun γ _ _ val m_d d_max mBox_d Cof hm_d hd_max hmB hmdB hcard hndC hCdeg hcrne htr hcr => by
      have hScard : ((Finset.univ : Finset γ).card : ℝ) = (qK K : ℝ) ^ m_d := by rw [Finset.card_univ, hcard]; push_cast; rfl
      rw [hScard]
      set Eall := (Finset.univ : Finset γ).filter (fun a =>
        (∃ ri : Bool × Fin k, isBadSingleCondK (m + B - P.κ₀) d_max P.j₀ P.hstar P.D₀
          (mBox_d - P.j₀) d_max ((mBox_d - P.j₀) / 2) ((mBox_d + 1) / 2) (Qof ri * val a + Cof ri)) ∨
        (∃ p ∈ ((Finset.univ : Finset (Bool × Fin k)) ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2),
          P.D_gcd < (monicGcdK (Qof p.1 * val a + Cof p.1) (Qof p.2 * val a + Cof p.2)).natDegree))
      set Ea := (Finset.univ : Finset (Bool × Fin k)).biUnion (fun ri =>
        (Finset.univ : Finset γ).filter (fun a => isBadSingleCondK (m + B - P.κ₀) d_max P.j₀ P.hstar P.D₀
          (mBox_d - P.j₀) d_max ((mBox_d - P.j₀) / 2) ((mBox_d + 1) / 2) (Qof ri * val a + Cof ri)))
      set Eb := (((Finset.univ : Finset (Bool × Fin k)) ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2)).biUnion (fun p =>
        (Finset.univ : Finset γ).filter (fun a =>
          P.D_gcd < (monicGcdK (Qof p.1 * val a + Cof p.1) (Qof p.2 * val a + Cof p.2)).natDegree))
      have hsub : Eall ⊆ Ea ∪ Eb := fun a ha => by
        rcases (Finset.mem_filter.mp ha).2 with ⟨ri, hri⟩ | ⟨p, hp, hpg⟩
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨ri, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hri⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpg⟩⟩)
      have ha_le : (Ea.card : ℝ) / (qK K : ℝ) ^ m_d ≤
          (2 * (k : ℝ)) * (4 + 2 * Csqf + 6 * B_log + 512) * ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
        calc _ ≤ (∑ ri : Bool × Fin k, (((Finset.univ : Finset γ).filter
                  (fun a => isBadSingleCondK (m + B - P.κ₀) d_max P.j₀ P.hstar P.D₀
                    (mBox_d - P.j₀) d_max ((mBox_d - P.j₀) / 2) ((mBox_d + 1) / 2) (Qof ri * val a + Cof ri))).card : ℝ)) / (qK K : ℝ) ^ m_d :=
              div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_biUnion_le) (by positivity)
          _ = ∑ ri : Bool × Fin k, (((Finset.univ : Finset γ).filter
                (fun a => isBadSingleCondK (m + B - P.κ₀) d_max P.j₀ P.hstar P.D₀
                  (mBox_d - P.j₀) d_max ((mBox_d - P.j₀) / 2) ((mBox_d + 1) / 2) (Qof ri * val a + Cof ri))).card : ℝ) / (qK K : ℝ) ^ m_d := Finset.sum_div _ _ _
          _ ≤ ∑ _ri : Bool × Fin k, (4 + 2 * Csqf + 6 * B_log + 512) * ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) :=
              Finset.sum_le_sum (fun ri _ => by
                let _ : Fintype (Polynomial.degreeLT K m_d) := fintypeDegreeLTK K m_d
                obtain ⟨C', hC'nd, hC'deg, hceq⟩ := htr (Qof ri) (Cof ri)
                  (isBadSingleCondK (m + B - P.κ₀) d_max P.j₀ P.hstar P.D₀
                    (mBox_d - P.j₀) d_max ((mBox_d - P.j₀) / 2) ((mBox_d + 1) / 2))
                have hceq' : ((Finset.univ : Finset γ).filter
                    (fun a => isBadSingleCondK (m + B - P.κ₀) d_max P.j₀ P.hstar P.D₀
                      (mBox_d - P.j₀) d_max ((mBox_d - P.j₀) / 2) ((mBox_d + 1) / 2) (Qof ri * val a + Cof ri))).card =
                    ((Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter
                      (fun t => isBadSingleCondK (m + B - P.κ₀) d_max P.j₀ P.hstar P.D₀
                        (mBox_d - P.j₀) d_max ((mBox_d - P.j₀) / 2) ((mBox_d + 1) / 2) (Qof ri * t.1 + C'))).card := by
                  convert hceq
                rw [hceq']
                refine hbad_single_degLT m_d d_max mBox_d (Qof ri) C' hm_d hd_max hmB
                  (hQm_ri ri) (hQirr_ri ri) (hQB_ri ri) (hC'nd (hndC ri)) (fun t _ => ?_)
                refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hC'deg d_max (hCdeg ri) (by rw [hQB_ri ri]; omega)))
                by_cases h0 : t.1 = 0
                · simp [h0]
                · exact Polynomial.natDegree_mul_le.trans (by rw [hQB_ri ri]; have := natDegree_lt_of_mem_degreeLTK t.2 h0; omega))
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      have hb_le : (Eb.card : ℝ) / (qK K : ℝ) ^ m_d ≤ 16 * (k : ℝ) ^ 2 * ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
        have hcr_deg : ∀ p : (Bool × Fin k) × (Bool × Fin k), (Qof p.2 * Cof p.1 + Qof p.1 * Cof p.2).natDegree ≤ 2 * m := fun p =>
          (Polynomial.natDegree_add_le _ _).trans (max_le
            (Polynomial.natDegree_mul_le.trans (by rw [hQB_ri p.2]; have := hCdeg p.1; omega))
            (Polynomial.natDegree_mul_le.trans (by rw [hQB_ri p.1]; have := hCdeg p.2; omega)))
        have h3m4 : 3 / (m : ℝ) ^ 4 ≤ 4 * ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hm_pos]
          have h1m : (1 : ℝ) ≤ (B : ℝ) + Real.log (m : ℝ) := by linarith [show (0 : ℝ) ≤ (B : ℝ) by positivity]
          nlinarith [pow_le_pow_right₀ hm1R (by decide : 1 ≤ 4)]
        calc _ ≤ (∑ p ∈ ((Finset.univ : Finset (Bool × Fin k)) ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2),
                  (((Finset.univ : Finset γ).filter (fun a =>
                    P.D_gcd < (monicGcdK (Qof p.1 * val a + Cof p.1) (Qof p.2 * val a + Cof p.2)).natDegree)).card : ℝ)) / (qK K : ℝ) ^ m_d :=
                div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_biUnion_le) (by positivity)
          _ = ∑ p ∈ ((Finset.univ : Finset (Bool × Fin k)) ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2),
                (((Finset.univ : Finset γ).filter (fun a =>
                  P.D_gcd < (monicGcdK (Qof p.1 * val a + Cof p.1) (Qof p.2 * val a + Cof p.2)).natDegree)).card : ℝ) / (qK K : ℝ) ^ m_d := Finset.sum_div _ _ _
          _ ≤ ∑ _p ∈ ((Finset.univ : Finset (Bool × Fin k)) ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2), (3 / (m : ℝ) ^ 4) :=
                Finset.sum_le_sum (fun p hp => hcr (Qof p.1) (Qof p.2) (Cof p.1) (Cof p.2)
                  (hQm_ri p.1) (hQirr_ri p.1) (hndC p.1) (hcrne p.1 p.2 (Finset.mem_filter.mp hp).2) (hcr_deg p))
          _ ≤ (4 * (k : ℝ) ^ 2) * (3 / (m : ℝ) ^ 4) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hcle : (((Finset.univ : Finset (Bool × Fin k)) ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2)).card ≤ 4 * k ^ 2 :=
                  (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_prod]; ring)
                exact_mod_cast hcle
          _ ≤ (4 * (k : ℝ) ^ 2) * (4 * ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ)) := mul_le_mul_of_nonneg_left h3m4 (by positivity)
          _ = _ := by ring
      have hcu : (Eall.card : ℝ) ≤ (Ea.card : ℝ) + (Eb.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le Ea Eb)
      calc (Eall.card : ℝ) / (qK K : ℝ) ^ m_d
          ≤ ((Ea.card : ℝ) + (Eb.card : ℝ)) / (qK K : ℝ) ^ m_d := div_le_div_of_nonneg_right hcu (by positivity)
        _ = (Ea.card : ℝ) / (qK K : ℝ) ^ m_d + (Eb.card : ℝ) / (qK K : ℝ) ^ m_d := add_div _ _ _
        _ ≤ Cδ * ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by
            have hsum := add_le_add ha_le hb_le
            have heq : (2 * (k : ℝ)) * (4 + 2 * Csqf + 6 * B_log + 512) * ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) +
                16 * (k : ℝ) ^ 2 * ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) =
                Cδ * ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) := by dsimp only [Cδ]; ring
            linarith
    have hδ1 : (E₁.card : ℝ) / (S₁.card : ℝ) ≤ Cδ * ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) :=
      hδ_gen α₁ val₁ m₁ (m + B) mBox₀ Dof (Or.inl hm₁) (Or.inl rfl)
        (by dsimp only [mBox₀]; rcases hm₀ with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl])
        (by omega) hcard₁ (fun ri => (hnd_ri ri).2) hD_deg (fun ri₁ ri₂ hne => (hcross_ne ri₁ ri₂ hne).1) htr₁ hcross₁
    have hδ0 : (E₀.card : ℝ) / (S₀.card : ℝ) ≤ Cδ * ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) :=
      hδ_gen α₀ val₀ m₀ (m + B + 1) mBox₁ Eof hm₀ (Or.inr rfl) (Or.inl (by dsimp only [mBox₁]; rw [hm₁]))
        (by omega) hcard₀ (fun ri => (hnd_ri ri).1) hE_deg (fun ri₁ ri₂ hne => (hcross_ne ri₁ ri₂ hne).2) htr₀ hcross₀
    -- (4) Assemble via `Part29c1.quadrant_l1_le_of_good_and_l2`
    set u : ℝ := ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ)
    have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
    have h1m_le_u : 1 / (m : ℝ) ≤ u := by
      dsimp only [u]; rw [div_le_div_iff₀ hm_pos hm_pos]
      nlinarith [show (0 : ℝ) ≤ (B : ℝ) by positivity]
    have hquad := quadrant_l1_le_of_good_and_l2 S₁ S₀ E₁ E₀ (Finset.filter_subset _ _) (Finset.filter_subset _ _) hS₁ne hS₀ne Mat hMat_abs
    have hlhs_le : |(1 / ((qK K : ℝ) ^ m₁ * (qK K : ℝ) ^ m₀)) *
        ∑ a₁ : α₁, ∑ a₀ : α₀, (∏ ri : Bool × Fin k, muK ((Qof ri * val₀ a₀ + Eof ri) ^ 2 + Polynomial.X * (Qof ri * val₁ a₁ + Dof ri) ^ 2) : ℝ)| ≤
        (∑ a₁ ∈ S₁, |(∑ a₀ ∈ S₀, (Mat a₁ a₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) := by
      have hcast : (∑ a₁ : α₁, ∑ a₀ : α₀, (∏ ri : Bool × Fin k, muK ((Qof ri * val₀ a₀ + Eof ri) ^ 2 + Polynomial.X * (Qof ri * val₁ a₁ + Dof ri) ^ 2) : ℝ)) =
          ∑ a₁ ∈ S₁, ∑ a₀ ∈ S₀, (Mat a₁ a₀ : ℝ) := by
        refine Finset.sum_congr rfl (fun a₁ _ => Finset.sum_congr rfl (fun a₀ _ => by dsimp only [Mat]; rw [Int.cast_prod]))
      rw [hcast, hS₁card, hS₀card, one_div_mul_eq_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m₁ * (qK K : ℝ) ^ m₀)]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have ht1 : C₁ / (m : ℝ) ^ 3 ≤ C₁ * u ^ 2 := by
      have h1 : 1 / (m : ℝ) ^ 3 ≤ u ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) h1m_le_u 2
        have h32 : 1 / (m : ℝ) ^ 3 ≤ (1 / (m : ℝ)) ^ 2 := by
          rw [one_div_pow]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hm1R (by decide))
        exact h32.trans hsq
      calc C₁ / (m : ℝ) ^ 3 = C₁ * (1 / (m : ℝ) ^ 3) := by ring
        _ ≤ C₁ * u ^ 2 := mul_le_mul_of_nonneg_left h1 hC1_nn
    have ht2 : ((E₁.card : ℝ) / (S₁.card : ℝ)) * ((E₀.card : ℝ) / (S₀.card : ℝ)) ≤ Cδ ^ 2 * u ^ 2 := by
      have h1 := mul_le_mul (by simpa [u, mul_div_assoc] using hδ1) (by simpa [u, mul_div_assoc] using hδ0) (by positivity) (by positivity)
      linarith
    have ht3 : Real.sqrt (((E₁.card : ℝ) / (S₁.card : ℝ)) *
        ((∑ a₁ ∈ S₁, (∑ a₀ ∈ S₀ \ E₀, (Mat a₁ a₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2))) ≤
        Real.sqrt (Cδ * CL2) * u ^ 2 := by
      have hprod : ((E₁.card : ℝ) / (S₁.card : ℝ)) *
          ((∑ a₁ ∈ S₁, (∑ a₀ ∈ S₀ \ E₀, (Mat a₁ a₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2)) ≤
          (Cδ * CL2) * (u ^ 2) ^ 2 := by
        have h1 := mul_le_mul (by simpa [u, mul_div_assoc] using hδ1) hB_L2 (by positivity) (by positivity)
        have hu4 : u / (m : ℝ) ^ 4 ≤ (u ^ 2) ^ 2 := by
          have h3 : (1 / (m : ℝ)) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) h1m_le_u 3
          have h43 : 1 / (m : ℝ) ^ 4 ≤ (1 / (m : ℝ)) ^ 3 := by
            rw [one_div_pow]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hm1R (by decide))
          calc u / (m : ℝ) ^ 4 = u * (1 / (m : ℝ) ^ 4) := by ring
            _ ≤ u * u ^ 3 := mul_le_mul_of_nonneg_left (h43.trans h3) hu_nn
            _ = (u ^ 2) ^ 2 := by ring
        calc _ ≤ (Cδ * u) * (CL2 / (m : ℝ) ^ 4) := h1
          _ = (Cδ * CL2) * (u / (m : ℝ) ^ 4) := by ring
          _ ≤ (Cδ * CL2) * (u ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hu4 (by positivity)
      calc _ ≤ Real.sqrt ((Cδ * CL2) * (u ^ 2) ^ 2) := Real.sqrt_le_sqrt hprod
        _ = Real.sqrt (Cδ * CL2) * u ^ 2 := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (sq_nonneg u)]
    refine hlhs_le.trans (hquad.trans ?_)
    dsimp only [C_m]; linarith
  -- Helper for cross-gcd hypothesis on `degreeLT` and `MonicDegK`
  have hcr_degLT : ∀ (m_d : ℕ), (m_d = m ∨ m_d = m + 1) →
      ∀ (Q₁' Q₂' C₁' C₂' : K[X]), Q₁'.Monic → Irreducible Q₁' → ¬ (Q₁' ∣ C₁') →
      Q₂' * C₁' + Q₁' * C₂' ≠ 0 → (Q₂' * C₁' + Q₁' * C₂').natDegree ≤ 2 * m →
      letI : Fintype (Polynomial.degreeLT K m_d) := fintypeDegreeLTK K m_d
      (((Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter (fun a =>
        P.D_gcd < (monicGcdK (Q₁' * a.1 + C₁') (Q₂' * a.1 + C₂')).natDegree)).card : ℝ) / (qK K : ℝ) ^ m_d ≤
        3 / (m : ℝ) ^ 4 := fun m_d hm_d Q₁' Q₂' C₁' C₂' hQ1m' hQ1i' hnd1' hGD0 hGDdeg => by
    let _ : Fintype (Polynomial.degreeLT K m_d) := fintypeDegreeLTK K m_d
    have hαpos : (0 : ℝ) < 1 / (2 * (P.j₁ : ℝ)) := by have := P.hj1_1; positivity
    have hαhalf : 1 / (2 * (P.j₁ : ℝ)) ≤ 1 / 2 := by
      have : (1 : ℝ) ≤ (P.j₁ : ℝ) := by exact_mod_cast P.hj1_1
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h1 := density_apModQ_cross_gcd_le (m := m_d) (j₁ := P.j₁) (D_gcd := P.D_gcd)
      P.hj1_1 (by omega)
      hαpos hαhalf hQ1m' hQ1i' hnd1' hGD0
    have h2 : ((Q₂' * C₁' + Q₁' * C₂').natDegree : ℝ) * (qK K : ℝ) ^ (-(P.j₁ : ℤ)) ≤ 2 / (m : ℝ) ^ 5 := by
      calc _ ≤ (2 * (m : ℝ)) * (1 / (m : ℝ) ^ 6) := mul_le_mul (by exact_mod_cast hGDdeg) P.hqj1 (by positivity) (by positivity)
        _ = 2 / (m : ℝ) ^ 5 := by field_simp [hm_pos.ne']
    have h3 : 3 / (m : ℝ) ^ 5 ≤ 3 / (m : ℝ) ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hm1R (by decide))
    calc _ ≤ 2 / (m : ℝ) ^ 5 + 1 / (m : ℝ) ^ 5 := h1.trans (add_le_add h2 P.hrk_gcd)
      _ = 3 / (m : ℝ) ^ 5 := by ring
      _ ≤ 3 / (m : ℝ) ^ 4 := h3
  have hcr_monic : ∀ (m_d : ℕ), (m_d = m ∨ m_d = m + 1) →
      ∀ (Q₁' Q₂' C₁' C₂' : K[X]), Q₁'.Monic → Irreducible Q₁' → ¬ (Q₁' ∣ C₁') →
      Q₂' * C₁' + Q₁' * C₂' ≠ 0 → (Q₂' * C₁' + Q₁' * C₂').natDegree ≤ 2 * m →
      letI : Fintype (MonicDegK K m_d) := fintypeMonicDegK K m_d
      (((Finset.univ : Finset (MonicDegK K m_d)).filter (fun a =>
        P.D_gcd < (monicGcdK (Q₁' * a.1 + C₁') (Q₂' * a.1 + C₂')).natDegree)).card : ℝ) / (qK K : ℝ) ^ m_d ≤
        3 / (m : ℝ) ^ 4 := fun m_d hm_d Q₁' Q₂' C₁' C₂' hQ1m' hQ1i' hnd1' hGD0 hGDdeg => by
    let _ : Fintype (MonicDegK K m_d) := fintypeMonicDegK K m_d
    have hαpos : (0 : ℝ) < 1 / (2 * (P.j₁ : ℝ)) := by have := P.hj1_1; positivity
    have hαhalf : 1 / (2 * (P.j₁ : ℝ)) ≤ 1 / 2 := by
      have : (1 : ℝ) ≤ (P.j₁ : ℝ) := by exact_mod_cast P.hj1_1
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h1 := density_monicDegK_apModQ_cross_gcd_le (m := m_d) (j₁ := P.j₁) (D_gcd := P.D_gcd)
      P.hj1_1 (by omega)
      hαpos hαhalf hQ1m' hQ1i' hnd1' hGD0
    have h2 : ((Q₂' * C₁' + Q₁' * C₂').natDegree : ℝ) * (qK K : ℝ) ^ (-(P.j₁ : ℤ)) ≤ 2 / (m : ℝ) ^ 5 := by
      calc _ ≤ (2 * (m : ℝ)) * (1 / (m : ℝ) ^ 6) := mul_le_mul (by exact_mod_cast hGDdeg) P.hqj1 (by positivity) (by positivity)
        _ = 2 / (m : ℝ) ^ 5 := by field_simp [hm_pos.ne']
    have h3 : 3 / (m : ℝ) ^ 5 ≤ 3 / (m : ℝ) ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hm1R (by decide))
    calc _ ≤ 2 / (m : ℝ) ^ 5 + 1 / (m : ℝ) ^ 5 := h1.trans (add_le_add h2 P.hrk_gcd)
      _ = 3 / (m : ℝ) ^ 5 := by ring
      _ ≤ 3 / (m : ℝ) ^ 4 := h3
  have htr_degLT : ∀ (m_d : ℕ) (Q C : K[X]) (pred : K[X] → Prop),
      letI : Fintype (Polynomial.degreeLT K m_d) := fintypeDegreeLTK K m_d
      ∃ C' : K[X], (¬ (Q ∣ C) → ¬ (Q ∣ C')) ∧
        (∀ d : ℕ, C.natDegree ≤ d → Q.natDegree + m_d ≤ d → C'.natDegree ≤ d) ∧
        ((Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter (fun t => pred (Q * t.1 + C))).card =
          ((Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter (fun t => pred (Q * t.1 + C'))).card :=
    fun _ _ C _ => ⟨C, id, fun _ h _ => h, rfl⟩
  have htr_monic : ∀ (m_d : ℕ) (Q C : K[X]) (pred : K[X] → Prop),
      letI : Fintype (MonicDegK K m_d) := fintypeMonicDegK K m_d
      letI : Fintype (Polynomial.degreeLT K m_d) := fintypeDegreeLTK K m_d
      ∃ C' : K[X], (¬ (Q ∣ C) → ¬ (Q ∣ C')) ∧
        (∀ d : ℕ, C.natDegree ≤ d → Q.natDegree + m_d ≤ d → C'.natDegree ≤ d) ∧
        ((Finset.univ : Finset (MonicDegK K m_d)).filter (fun a => pred (Q * a.1 + C))).card =
          ((Finset.univ : Finset (Polynomial.degreeLT K m_d)).filter (fun t => pred (Q * t.1 + C'))).card :=
    fun m_d Q C pred => ⟨Q * Polynomial.X ^ m_d + C,
      fun hnd h => hnd ((dvd_add_right (dvd_mul_right Q (Polynomial.X ^ m_d))).mp h),
      fun d hCd hQd => (Polynomial.natDegree_add_le _ _).trans
        (max_le (Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X_pow]; exact hQd)) hCd),
      card_monicDegK_ap_pred_eq Q C pred⟩
  -- Convert `C_m * ((B + log m) / m)^2 ≤ C_off * ((B + log A) / A)^2`
  have hm_to_A : C_m * (((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ)) ^ 2 ≤
      C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2 := by
    have hfrac : ((B : ℝ) + Real.log (m : ℝ)) / (m : ℝ) ≤ 4 * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) := by
      have hA4m : (A : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (by omega : A ≤ 4 * m)
      rw [← mul_div_assoc, div_le_div_iff₀ hm_pos hA_pos]
      have h1 : ((B : ℝ) + Real.log (m : ℝ)) * (A : ℝ) ≤ ((B : ℝ) + Real.log (A : ℝ)) * (4 * (m : ℝ)) :=
        mul_le_mul (by linarith) hA4m hA_pos.le (by positivity)
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hfrac 2
    dsimp only [C_off]; nlinarith [hCm_pos]
  -- Dispatch Even vs Odd `A` via `frobSplitEquivEvenK` / `frobSplitEquivOddK`
  refine le_trans ?_ hm_to_A
  have hcast_sum : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (f : K[X] → ℝ),
      letI : Fintype (MonicDegK K n₁) := fintypeMonicDegK K n₁
      letI : Fintype (MonicDegK K n₂) := fintypeMonicDegK K n₂
      (∑ a : MonicDegK K n₁, f a.1) = ∑ a : MonicDegK K n₂, f a.1 := by
    rintro n₁ n₂ rfl f; rfl
  rcases Nat.even_or_odd A with ⟨m', hAm⟩ | ⟨m', hAm⟩
  · have hAeq : A = 2 * m := by dsimp only [m]; omega
    let _ : Fintype (MonicDegK K (2 * m)) := fintypeMonicDegK K (2 * m)
    let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    have hsum_eq : (∑ a : MonicDegK K (2 * m), (∏ i : Fin k, (muK (a.1 * Q₁ + h i) * muK (a.1 * Q₂ + h i) : ℤ) : ℝ)) =
        ∑ a₁ : Polynomial.degreeLT K m, ∑ a₀ : MonicDegK K m,
          (∏ ri : Bool × Fin k, muK ((Qof ri * a₀.1 + Eof ri) ^ 2 + Polynomial.X * (Qof ri * a₁.1 + Dof ri) ^ 2) : ℝ) := by
      have h1 := Fintype.sum_equiv (frobSplitEquivEvenK (K := K) m)
        (fun a : MonicDegK K (2 * m) => (∏ i : Fin k, (muK (a.1 * Q₁ + h i) * muK (a.1 * Q₂ + h i) : ℤ) : ℝ))
        (fun p : MonicDegK K m × Polynomial.degreeLT K m =>
          (∏ ri : Bool × Fin k, muK ((Qof ri * p.1.1 + Eof ri) ^ 2 + Polynomial.X * (Qof ri * p.2.1 + Dof ri) ^ 2) : ℝ))
        (fun a => by
          have hz := hsq_lift a.1
          have hprod : (∏ r : Bool, ∏ i : Fin k,
              muK (((if r then Q₂ else Q₁) * split0K a.1 + split0K ((if r then Q₂ else Q₁) * h i)) ^ 2 +
                Polynomial.X * ((if r then Q₂ else Q₁) * split1K a.1 + split1K ((if r then Q₂ else Q₁) * h i)) ^ 2)) =
              ∏ ri : Bool × Fin k,
                muK ((Qof ri * (frobSplitEquivEvenK (K := K) m a).1.1 + Eof ri) ^ 2 +
                  Polynomial.X * (Qof ri * (frobSplitEquivEvenK (K := K) m a).2.1 + Dof ri) ^ 2) := by
            rw [Fintype.prod_prod_type]; rfl
          rw [hprod] at hz
          have hR : ((∏ i : Fin k, muK (a.1 * Q₁ + h i) * muK (a.1 * Q₂ + h i) : ℤ) : ℝ) =
              (∏ ri : Bool × Fin k, (muK ((Qof ri * (frobSplitEquivEvenK (K := K) m a).1.1 + Eof ri) ^ 2 +
                Polynomial.X * (Qof ri * (frobSplitEquivEvenK (K := K) m a).2.1 + Dof ri) ^ 2) : ℝ)) := by
            rw [hz, Int.cast_prod]
          simpa [Int.cast_prod] using hR)
      rw [h1, Fintype.sum_prod_type, Finset.sum_comm]
    rw [hcast_sum hAeq (fun p => (∏ i : Fin k, (muK (p * Q₁ + h i) * muK (p * Q₂ + h i) : ℤ) : ℝ)),
      hsum_eq, show (qK K : ℝ) ^ A = (qK K : ℝ) ^ m * (qK K : ℝ) ^ m by rw [hAeq, ← pow_add, two_mul]]
    exact hquad_core (Polynomial.degreeLT K m) (MonicDegK K m) Subtype.val Subtype.val m m
      rfl (Or.inl rfl) (card_degreeLTK m) (card_monicDegK m)
      (fun a₁ => by
        by_cases h0 : a₁.1 = 0
        · simp [h0]
        · exact (natDegree_lt_of_mem_degreeLTK a₁.2 h0).le)
      (fun a₀ => a₀.2.2.le)
      (fun f => by simpa using subBoxPartition_monicDegK (m := m) (K_top := P.K_top) (by have := P.hK_top; omega) f)
      (fun f => by simpa using subBoxPartition_degreeLT (m := m) (K_top := P.K_top) (by have := P.hK_top; omega) f)
      (htr_degLT m) (htr_monic m) (hcr_degLT m (Or.inl rfl)) (hcr_monic m (Or.inl rfl))
  · have hAeq : A = 2 * m + 1 := by dsimp only [m]; omega
    let _ : Fintype (MonicDegK K (2 * m + 1)) := fintypeMonicDegK K (2 * m + 1)
    let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    have hsum_eq : (∑ a : MonicDegK K (2 * m + 1), (∏ i : Fin k, (muK (a.1 * Q₁ + h i) * muK (a.1 * Q₂ + h i) : ℤ) : ℝ)) =
        ∑ a₁ : MonicDegK K m, ∑ a₀ : Polynomial.degreeLT K (m + 1),
          (∏ ri : Bool × Fin k, muK ((Qof ri * a₀.1 + Eof ri) ^ 2 + Polynomial.X * (Qof ri * a₁.1 + Dof ri) ^ 2) : ℝ) := by
      have h1 := Fintype.sum_equiv (frobSplitEquivOddK (K := K) m)
        (fun a : MonicDegK K (2 * m + 1) => (∏ i : Fin k, (muK (a.1 * Q₁ + h i) * muK (a.1 * Q₂ + h i) : ℤ) : ℝ))
        (fun p : Polynomial.degreeLT K (m + 1) × MonicDegK K m =>
          (∏ ri : Bool × Fin k, muK ((Qof ri * p.1.1 + Eof ri) ^ 2 + Polynomial.X * (Qof ri * p.2.1 + Dof ri) ^ 2) : ℝ))
        (fun a => by
          have hz := hsq_lift a.1
          have hprod : (∏ r : Bool, ∏ i : Fin k,
              muK (((if r then Q₂ else Q₁) * split0K a.1 + split0K ((if r then Q₂ else Q₁) * h i)) ^ 2 +
                Polynomial.X * ((if r then Q₂ else Q₁) * split1K a.1 + split1K ((if r then Q₂ else Q₁) * h i)) ^ 2)) =
              ∏ ri : Bool × Fin k,
                muK ((Qof ri * (frobSplitEquivOddK (K := K) m a).1.1 + Eof ri) ^ 2 +
                  Polynomial.X * (Qof ri * (frobSplitEquivOddK (K := K) m a).2.1 + Dof ri) ^ 2) := by
            rw [Fintype.prod_prod_type]; rfl
          rw [hprod] at hz
          have hR : ((∏ i : Fin k, muK (a.1 * Q₁ + h i) * muK (a.1 * Q₂ + h i) : ℤ) : ℝ) =
              (∏ ri : Bool × Fin k, (muK ((Qof ri * (frobSplitEquivOddK (K := K) m a).1.1 + Eof ri) ^ 2 +
                Polynomial.X * (Qof ri * (frobSplitEquivOddK (K := K) m a).2.1 + Dof ri) ^ 2) : ℝ)) := by
            rw [hz, Int.cast_prod]
          simpa [Int.cast_prod] using hR)
      rw [h1, Fintype.sum_prod_type, Finset.sum_comm]
    rw [hcast_sum hAeq (fun p => (∏ i : Fin k, (muK (p * Q₁ + h i) * muK (p * Q₂ + h i) : ℤ) : ℝ)),
      hsum_eq, show (qK K : ℝ) ^ A = (qK K : ℝ) ^ m * (qK K : ℝ) ^ (m + 1) by rw [hAeq, ← pow_add]; congr 1; omega]
    exact hquad_core (MonicDegK K m) (Polynomial.degreeLT K (m + 1)) Subtype.val Subtype.val m (m + 1)
      rfl (Or.inr rfl) (card_monicDegK m) (card_degreeLTK (m + 1))
      (fun a₁ => a₁.2.2.le)
      (fun a₀ => by
        by_cases h0 : a₀.1 = 0
        · simp [h0]
        · exact (natDegree_lt_of_mem_degreeLTK a₀.2 h0).le)
      (fun f => by simpa [show m + 1 ≠ m by omega] using subBoxPartition_degreeLT (m := m + 1) (K_top := P.K_top) (by have := P.hK_top; omega) f)
      (fun f => by simpa [show m + 1 ≠ m by omega] using subBoxPartition_monicDegK (m := m) (K_top := P.K_top) (by have := P.hK_top; omega) f)
      (htr_monic m) (htr_degLT (m + 1)) (hcr_monic m (Or.inl rfl)) (hcr_degLT (m + 1) (Or.inr rfl))

/-! ## Section 2: Cauchy–Schwarz Reduction & Patched Theorem 4B-1 (Statements 1 & 2) -/

/-- General Cauchy–Schwarz reduction in `P ∈ I_A` for any good subset `I_good ⊆ I_B`. -/
private theorem cs_semiprime_avg_le {k A B : ℕ} (_hk : 1 ≤ k) (hA2 : 2 ≤ A) (hB1 : 1 ≤ B)
    (h : Fin k → K[X]) (I_good : Finset K[X]) (hIsub : I_good ⊆ monicIrredFinsetK K B)
    {C_off : ℝ} (hCoff : 0 < C_off)
    (hoff : ∀ Q₁ ∈ I_good, ∀ Q₂ ∈ I_good, Q₁ ≠ Q₂ →
      letI : Fintype (MonicDegK K A) := fintypeMonicDegK K A
      |(1 / (qK K : ℝ) ^ A) *
        ∑ a : MonicDegK K A, (∏ i : Fin k, (muK (a.1 * Q₁ + h i) * muK (a.1 * Q₂ + h i) : ℤ) : ℝ)| ≤
        C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) :
    |(1 / ((Iq K A : ℝ) * (Iq K B : ℝ))) *
      ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ I_good, (∏ i : Fin k, (muK (P * Q + h i) : ℤ) : ℝ)| ≤
      2 * Real.sqrt ((A : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) +
        Real.sqrt (2 * C_off) * (((B : ℝ) + Real.log (A : ℝ)) / Real.sqrt (A : ℝ)) := by
  let _ : Fintype (MonicDegK K A) := fintypeMonicDegK K A
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hIA_lo : (qK K : ℝ) ^ A ≤ 2 * (A : ℝ) * (Iq K A : ℝ) := by
    have := Iq_lower_bound (K := K) (by omega : 1 ≤ A); push_cast [← Nat.cast_pow]; exact_mod_cast (by linarith : qK K ^ A ≤ 2 * A * Iq K A)
  have hIB_lo : (qK K : ℝ) ^ B ≤ 2 * (B : ℝ) * (Iq K B : ℝ) := by
    have := Iq_lower_bound (K := K) hB1; exact_mod_cast (by linarith : qK K ^ B ≤ 2 * B * Iq K B)
  have hIA_pos : (0 : ℝ) < (Iq K A : ℝ) := by nlinarith [pow_pos hqpos A]
  have hIB_pos : (0 : ℝ) < (Iq K B : ℝ) := by nlinarith [pow_pos hqpos B]
  have hlogA_nn : 0 ≤ Real.log (A : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ A))
  set S_tot : ℝ := ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ I_good, (∏ i : Fin k, (muK (P * Q + h i) : ℤ) : ℝ)
  have hcs1 : S_tot ^ 2 ≤ (Iq K A : ℝ) *
      ∑ a : MonicDegK K A, (∑ Q ∈ I_good, (∏ i : Fin k, (muK (a.1 * Q + h i) : ℤ) : ℝ)) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (monicIrredFinsetK K A) (fun _ => (1 : ℝ))
      (fun P => ∑ Q ∈ I_good, (∏ i : Fin k, (muK (P * Q + h i) : ℤ) : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsub : monicIrredFinsetK K A ⊆ (Finset.univ : Finset (MonicDegK K A)).image Subtype.val := fun P hP => by
      obtain ⟨hPm, _, hPd⟩ := mem_monicIrredFinsetK_iff.mp hP
      exact Finset.mem_image.mpr ⟨⟨P, hPm, hPd⟩, Finset.mem_univ _, rfl⟩
    have hdrop : (∑ P ∈ monicIrredFinsetK K A, (∑ Q ∈ I_good, (∏ i : Fin k, (muK (P * Q + h i) : ℤ) : ℝ)) ^ 2) ≤
        ∑ a : MonicDegK K A, (∑ Q ∈ I_good, (∏ i : Fin k, (muK (a.1 * Q + h i) : ℤ) : ℝ)) ^ 2 := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun P => (∑ Q ∈ I_good, (∏ i : Fin k, (muK (P * Q + h i) : ℤ) : ℝ)) ^ 2) hsub (fun _ _ _ => sq_nonneg _)
      rwa [Finset.sum_image (fun _ _ _ _ heq => Subtype.ext heq)] at h1
    exact hcs.trans (mul_le_mul_of_nonneg_left hdrop hIA_pos.le)
  have hexpand : (∑ a : MonicDegK K A, (∑ Q ∈ I_good, (∏ i : Fin k, (muK (a.1 * Q + h i) : ℤ) : ℝ)) ^ 2) ≤
      (Iq K B : ℝ) * (qK K : ℝ) ^ A +
        (Iq K B : ℝ) ^ 2 * (qK K : ℝ) ^ A * (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) := by
    have hrew : (∑ a : MonicDegK K A, (∑ Q ∈ I_good, (∏ i : Fin k, (muK (a.1 * Q + h i) : ℤ) : ℝ)) ^ 2) =
        ∑ p ∈ I_good ×ˢ I_good, ∑ a : MonicDegK K A, (∏ i : Fin k, (muK (a.1 * p.1 + h i) * muK (a.1 * p.2 + h i) : ℤ) : ℝ) := by
      rw [Finset.sum_product]
      have hpt : ∀ a : MonicDegK K A,
          (∑ Q ∈ I_good, (∏ i : Fin k, (muK (a.1 * Q + h i) : ℤ) : ℝ)) ^ 2 =
          ∑ Q₁ ∈ I_good, ∑ Q₂ ∈ I_good, (∏ i : Fin k, (muK (a.1 * Q₁ + h i) * muK (a.1 * Q₂ + h i) : ℤ) : ℝ) := fun a => by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun Q₁ _ => ?_); rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun Q₂ _ => ?_)
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl (fun _ _ => by rw [Int.cast_mul])
      simp_rw [hpt]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [hrew, ← Finset.sum_filter_add_sum_filter_not (I_good ×ˢ I_good) (fun p => p.1 = p.2)]
    have hdiag : (∑ p ∈ (I_good ×ˢ I_good).filter (fun p => p.1 = p.2),
        ∑ a : MonicDegK K A, (∏ i : Fin k, (muK (a.1 * p.1 + h i) * muK (a.1 * p.2 + h i) : ℤ) : ℝ)) ≤
        (Iq K B : ℝ) * (qK K : ℝ) ^ A := by
      have hterm : ∀ p : K[X] × K[X],
          (∑ a : MonicDegK K A, (∏ i : Fin k, (muK (a.1 * p.1 + h i) * muK (a.1 * p.2 + h i) : ℤ) : ℝ)) ≤ (qK K : ℝ) ^ A := fun p => by
        calc _ ≤ ∑ _a : MonicDegK K A, (1 : ℝ) := Finset.sum_le_sum (fun a _ => by
              have habs : |(∏ i : Fin k, (muK (a.1 * p.1 + h i) * muK (a.1 * p.2 + h i) : ℤ))| ≤ 1 := by
                rw [Finset.abs_prod]; exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => by
                  rw [abs_mul]; nlinarith [abs_muK_le_one (a.1 * p.1 + h i), abs_muK_le_one (a.1 * p.2 + h i),
                    abs_nonneg (muK (a.1 * p.1 + h i)), abs_nonneg (muK (a.1 * p.2 + h i))])).trans_eq Finset.prod_const_one
              exact (le_abs_self _).trans (by exact_mod_cast habs))
          _ = (qK K : ℝ) ^ A := by rw [Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, mul_one]; push_cast; rfl
      have hcard_d : (((I_good ×ˢ I_good).filter (fun p => p.1 = p.2)).card : ℝ) ≤ (Iq K B : ℝ) := by
        have h1 : ((I_good ×ˢ I_good).filter (fun p => p.1 = p.2)).card ≤ I_good.card :=
          Finset.card_le_card_of_injOn Prod.fst (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
            (fun p₁ hp₁ p₂ hp₂ heq => Prod.ext heq ((Finset.mem_filter.mp hp₁).2.symm.trans (heq.trans (Finset.mem_filter.mp hp₂).2)))
        exact_mod_cast h1.trans (Finset.card_le_card hIsub)
      calc _ ≤ ∑ _p ∈ (I_good ×ˢ I_good).filter (fun p => p.1 = p.2), (qK K : ℝ) ^ A := Finset.sum_le_sum (fun p _ => hterm p)
        _ = (((I_good ×ˢ I_good).filter (fun p => p.1 = p.2)).card : ℝ) * (qK K : ℝ) ^ A := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Iq K B : ℝ) * (qK K : ℝ) ^ A := mul_le_mul_of_nonneg_right hcard_d (by positivity)
    have hoff_sum : (∑ p ∈ (I_good ×ˢ I_good).filter (fun p => ¬ p.1 = p.2),
        ∑ a : MonicDegK K A, (∏ i : Fin k, (muK (a.1 * p.1 + h i) * muK (a.1 * p.2 + h i) : ℤ) : ℝ)) ≤
        (Iq K B : ℝ) ^ 2 * (qK K : ℝ) ^ A * (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) := by
      have hterm : ∀ p ∈ (I_good ×ˢ I_good).filter (fun p => ¬ p.1 = p.2),
          (∑ a : MonicDegK K A, (∏ i : Fin k, (muK (a.1 * p.1 + h i) * muK (a.1 * p.2 + h i) : ℤ) : ℝ)) ≤
            (qK K : ℝ) ^ A * (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) := fun p hp => by
        obtain ⟨hpr, hne⟩ := Finset.mem_filter.mp hp; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpr
        have ho := hoff p.1 h1 p.2 h2 hne
        rw [one_div_mul_eq_div, abs_div, abs_of_pos (pow_pos hqpos A), div_le_iff₀ (pow_pos hqpos A)] at ho
        exact (le_abs_self _).trans (by linarith)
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
            mul_le_mul_of_nonneg_right hcard_o (by positivity)
        _ = _ := by ring
    exact add_le_add hdiag hoff_sum
  have hsq_le : (|(1 / ((Iq K A : ℝ) * (Iq K B : ℝ))) * S_tot|) ^ 2 ≤
      (2 * Real.sqrt ((A : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B)) ^ 2 +
        (Real.sqrt (2 * C_off) * (((B : ℝ) + Real.log (A : ℝ)) / Real.sqrt (A : ℝ))) ^ 2 := by
    rw [sq_abs, mul_pow, one_div_pow, mul_pow, one_div_mul_eq_div]
    have hqA_div : (qK K : ℝ) ^ A / (Iq K A : ℝ) ≤ 2 * (A : ℝ) := (div_le_iff₀ hIA_pos).mpr (by linarith)
    have hIB_inv : 1 / (Iq K B : ℝ) ≤ 2 * (B : ℝ) / (qK K : ℝ) ^ B := by
      rw [div_le_div_iff₀ hIB_pos (pow_pos hqpos B)]; linarith
    have hr1 : (2 * Real.sqrt ((A : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B)) ^ 2 = 4 * (A : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hr2 : (Real.sqrt (2 * C_off) * (((B : ℝ) + Real.log (A : ℝ)) / Real.sqrt (A : ℝ))) ^ 2 =
        2 * (A : ℝ) * (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt hApos.le, div_pow]
      field_simp [hApos.ne']
    rw [hr1, hr2]
    calc S_tot ^ 2 / ((Iq K A : ℝ) ^ 2 * (Iq K B : ℝ) ^ 2)
        ≤ ((Iq K A : ℝ) * ((Iq K B : ℝ) * (qK K : ℝ) ^ A +
            (Iq K B : ℝ) ^ 2 * (qK K : ℝ) ^ A * (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2))) /
            ((Iq K A : ℝ) ^ 2 * (Iq K B : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (hcs1.trans (mul_le_mul_of_nonneg_left hexpand hIA_pos.le)) (by positivity)
      _ = ((qK K : ℝ) ^ A / (Iq K A : ℝ)) * (1 / (Iq K B : ℝ)) +
            ((qK K : ℝ) ^ A / (Iq K A : ℝ)) * (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) := by
          field_simp [hIA_pos.ne', hIB_pos.ne']
      _ ≤ (2 * (A : ℝ)) * (2 * (B : ℝ) / (qK K : ℝ) ^ B) +
            (2 * (A : ℝ)) * (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) :=
          add_le_add (mul_le_mul hqA_div hIB_inv (by positivity) (by positivity))
            (mul_le_mul_of_nonneg_right hqA_div (by positivity))
      _ = 4 * (A : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B +
            2 * (A : ℝ) * (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) := by ring
  have hrhs_nn : 0 ≤ 2 * Real.sqrt ((A : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) +
      Real.sqrt (2 * C_off) * (((B : ℝ) + Real.log (A : ℝ)) / Real.sqrt (A : ℝ)) := by positivity
  have hsq2 : (|(1 / ((Iq K A : ℝ) * (Iq K B : ℝ))) * S_tot|) ^ 2 ≤
      (2 * Real.sqrt ((A : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) +
        Real.sqrt (2 * C_off) * (((B : ℝ) + Real.log (A : ℝ)) / Real.sqrt (A : ℝ))) ^ 2 := by
    have hcr : 0 ≤ 2 * (2 * Real.sqrt ((A : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B)) *
        (Real.sqrt (2 * C_off) * (((B : ℝ) + Real.log (A : ℝ)) / Real.sqrt (A : ℝ))) := by positivity
    nlinarith
  nlinarith [abs_nonneg ((1 / ((Iq K A : ℝ) * (Iq K B : ℝ))) * S_tot)]

/-- **Patched Theorem 4B-1, Statement 1 (Shifted-Semiprime Chowla over any char-2 finite field `K`)**:
for any `k ≥ 1`, there exists `C > 0` (depending only on `K` and `k`) such that for all
`2 ≤ B`, `100 * k^2 * B ≤ A`, and pairwise distinct nonzero shifts `h : Fin k → K[X]` with
`deg (h i) < B`:
`|(I(A) I(B))⁻¹ ∑_{P ∈ I_A} ∑_{Q ∈ I_B} ∏_{i=1}^k μ(P Q + h_i)| ≤ C * (√((A+B) B / q^B) + (B + log(A+B)) / √(A+B))`. -/
theorem thm_Fq_shifted_semiprime_chowla {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B : ℕ), 2 ≤ B → 100 * k ^ 2 * B ≤ A →
      ∀ (h : Fin k → K[X]),
        (∀ i, h i ≠ 0 ∧ (h i).natDegree < B) →
        (∀ i j, i ≠ j → h i ≠ h j) →
        |(1 / ((Iq K A : ℝ) * (Iq K B : ℝ))) *
          ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ monicIrredFinsetK K B,
            (∏ i : Fin k, (muK (P * Q + h i) : ℤ) : ℝ)| ≤
          C * (Real.sqrt (((A + B : ℕ) : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) +
            ((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / Real.sqrt ((A + B : ℕ) : ℝ)) := by
  obtain ⟨A₀, hA0, C_off, hCoff, hoff⟩ := abs_offdiag_semiprime_corr_le (K := K) hk
  set C : ℝ := 2 + Real.sqrt (4 * C_off) + Real.sqrt (2 * (A₀ : ℝ))
  refine ⟨C, by dsimp only [C]; positivity, fun A B hB2 hBA h hh_deg hh_dist => ?_⟩
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by nlinarith : 0 < A)
  have hABpos : (0 : ℝ) < ((A + B : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < A + B)
  have hlog_nn : 0 ≤ Real.log ((A + B : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by nlinarith : 1 ≤ A + B))
  by_cases hAlo : A < A₀
  · -- Small `A < A₀`: trivial `|avg| ≤ 1 ≤ √(2 A₀) * ((B + log(A+B)) / √(A+B))`
    have hIA_pos : (0 : ℝ) < (Iq K A : ℝ) := by
      have h1 := Iq_lower_bound (K := K) (by nlinarith : 1 ≤ A)
      have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
      have h1R : (qK K : ℝ) ^ A ≤ 2 * (A : ℝ) * (Iq K A : ℝ) := by exact_mod_cast (by linarith : qK K ^ A ≤ 2 * A * Iq K A)
      nlinarith [pow_pos hqpos A]
    have hIB_pos : (0 : ℝ) < (Iq K B : ℝ) := by
      have h1 := Iq_lower_bound (K := K) (by omega : 1 ≤ B)
      have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
      have h1R : (qK K : ℝ) ^ B ≤ 2 * (B : ℝ) * (Iq K B : ℝ) := by exact_mod_cast (by linarith : qK K ^ B ≤ 2 * B * Iq K B)
      nlinarith [pow_pos hqpos B]
    have htriv : |(1 / ((Iq K A : ℝ) * (Iq K B : ℝ))) *
        ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ monicIrredFinsetK K B,
          (∏ i : Fin k, (muK (P * Q + h i) : ℤ) : ℝ)| ≤ 1 := by
      rw [one_div_mul_eq_div, abs_div, abs_of_pos (mul_pos hIA_pos hIB_pos), div_le_one (mul_pos hIA_pos hIB_pos)]
      calc _ ≤ ∑ P ∈ monicIrredFinsetK K A, |∑ Q ∈ monicIrredFinsetK K B, (∏ i : Fin k, (muK (P * Q + h i) : ℤ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ monicIrredFinsetK K B, (1 : ℝ) := Finset.sum_le_sum (fun P _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun Q _ => by
              have h1 : |(∏ i : Fin k, (muK (P * Q + h i) : ℤ))| ≤ 1 := by
                rw [Finset.abs_prod]; exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_muK_le_one _)).trans_eq Finset.prod_const_one
              exact_mod_cast h1)))
        _ = (Iq K A : ℝ) * (Iq K B : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, Iq]
    have hB_le_A : 100 * B ≤ A := (Nat.mul_le_mul_right B (show 100 ≤ 100 * k ^ 2 by nlinarith)).trans hBA
    have hAB_le : ((A + B : ℕ) : ℝ) ≤ 2 * (A₀ : ℝ) := by exact_mod_cast (by omega : A + B ≤ 2 * A₀)
    have h1le : 1 ≤ Real.sqrt (2 * (A₀ : ℝ)) * (((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / Real.sqrt ((A + B : ℕ) : ℝ)) := by
      rw [← mul_div_assoc, one_le_div (Real.sqrt_pos.mpr hABpos)]
      have hsq : Real.sqrt ((A + B : ℕ) : ℝ) ≤ Real.sqrt (2 * (A₀ : ℝ)) := Real.sqrt_le_sqrt hAB_le
      have hB1 : (1 : ℝ) ≤ (B : ℝ) + Real.log ((A + B : ℕ) : ℝ) := by
        have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
        linarith
      nlinarith [Real.sqrt_nonneg (2 * (A₀ : ℝ))]
    refine htriv.trans (h1le.trans ?_)
    have hnn1 : 0 ≤ Real.sqrt (((A + B : ℕ) : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ ((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / Real.sqrt ((A + B : ℕ) : ℝ) := by positivity
    rw [mul_add]
    have hC_ge : Real.sqrt (2 * (A₀ : ℝ)) ≤ C := by dsimp only [C]; linarith [Real.sqrt_nonneg (4 * C_off)]
    have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
    linarith [mul_le_mul_of_nonneg_right hC_ge hnn2, mul_nonneg hC_nn hnn1]
  · push Not at hAlo
    have hcs := cs_semiprime_avg_le (K := K) hk (by omega) (by omega) h (monicIrredFinsetK K B) Subset.rfl hCoff
      (fun Q₁ hQ1 Q₂ hQ2 hne => hoff A B hAlo hB2 hBA Q₁ Q₂ hQ1 hQ2 hne h
        (fun i => ⟨fun hd => by
            have := Polynomial.natDegree_le_of_dvd hd (hh_deg i).1
            rw [(mem_monicIrredFinsetK_iff.mp hQ1).2.2] at this; have := (hh_deg i).2; omega,
          fun hd => by
            have := Polynomial.natDegree_le_of_dvd hd (hh_deg i).1
            rw [(mem_monicIrredFinsetK_iff.mp hQ2).2.2] at this; have := (hh_deg i).2; omega⟩)
        (fun i j hij => ⟨hh_dist i j hij, (hh_deg i).2⟩)
        (fun i => by have := (hh_deg i).2; omega))
    have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
    have ht1 : Real.sqrt ((A : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) ≤
        Real.sqrt (((A + B : ℕ) : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : A ≤ A + B)) (by positivity)) (by positivity))
    have ht2 : Real.sqrt (2 * C_off) * (((B : ℝ) + Real.log (A : ℝ)) / Real.sqrt (A : ℝ)) ≤
        Real.sqrt (4 * C_off) * (((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / Real.sqrt ((A + B : ℕ) : ℝ)) := by
      have hB_le_A : 100 * B ≤ A := (Nat.mul_le_mul_right B (show 100 ≤ 100 * k ^ 2 by nlinarith)).trans hBA
      have hlog_le : Real.log (A : ℝ) ≤ Real.log ((A + B : ℕ) : ℝ) := Real.log_le_log hApos (by exact_mod_cast (by omega : A ≤ A + B))
      have hAB2A : ((A + B : ℕ) : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast (by omega : A + B ≤ 2 * A)
      have hsq : Real.sqrt ((A + B : ℕ) : ℝ) ≤ Real.sqrt 2 * Real.sqrt (A : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hAB2A
      have h4 : Real.sqrt (4 * C_off) = Real.sqrt 2 * Real.sqrt (2 * C_off) := by
        rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
      rw [h4, mul_comm (Real.sqrt 2), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      rw [← mul_div_assoc, div_le_div_iff₀ (Real.sqrt_pos.mpr hApos) (Real.sqrt_pos.mpr hABpos)]
      have hnum : (B : ℝ) + Real.log (A : ℝ) ≤ (B : ℝ) + Real.log ((A + B : ℕ) : ℝ) := by linarith
      have h1 := mul_le_mul hnum hsq (Real.sqrt_nonneg _) (by positivity)
      linarith
    refine hcs.trans ?_
    have hnn1 : 0 ≤ Real.sqrt (((A + B : ℕ) : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ ((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / Real.sqrt ((A + B : ℕ) : ℝ) := by positivity
    dsimp only [C]; nlinarith [Real.sqrt_nonneg (4 * C_off), Real.sqrt_nonneg (2 * (A₀ : ℝ))]

/-- **Patched Theorem 4B-1, Statement 2 (Uniform Moving-Shift Binary-Goldbach Möbius Cancellation over `K`)**:
there exists `C > 0` (depending only on `K`) such that for all `n ≥ 4`, `2 ≤ B`, `100 * B ≤ n - 1 - B`,
and **uniformly over ALL** monic `N : MonicDegK K n`:
`|(I(n-1-B) I(B))⁻¹ ∑_{P ∈ I_{n-1-B}} ∑_{Q ∈ I_B} μ(N + P Q)| ≤ C * (√(n B / q^B) + (B + log n) / √n)`. -/
theorem thm_Fq_binary_goldbach_mobius_uniform :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n B : ℕ), 4 ≤ n → 2 ≤ B → 100 * B ≤ n - 1 - B →
      ∀ (N : MonicDegK K n),
        |(1 / ((Iq K (n - 1 - B) : ℝ) * (Iq K B : ℝ))) *
          ∑ P ∈ monicIrredFinsetK K (n - 1 - B), ∑ Q ∈ monicIrredFinsetK K B,
            (muK (N.1 + P * Q) : ℝ)| ≤
          C * (Real.sqrt ((n : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) +
            ((B : ℝ) + Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
  obtain ⟨A₀, hA0, C_off, hCoff, hoff⟩ := abs_offdiag_semiprime_corr_le (K := K) (k := 1) le_rfl
  set C : ℝ := 4 + Real.sqrt (4 * C_off) + Real.sqrt (2 * (A₀ : ℝ))
  refine ⟨C, by dsimp only [C]; positivity, fun n B hn4 hB2 hBA N => ?_⟩
  set A := n - 1 - B
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hIA_pos : (0 : ℝ) < (Iq K A : ℝ) := by
    have h1 := Iq_lower_bound (K := K) (by omega : 1 ≤ A)
    have h1R : (qK K : ℝ) ^ A ≤ 2 * (A : ℝ) * (Iq K A : ℝ) := by exact_mod_cast (by linarith : qK K ^ A ≤ 2 * A * Iq K A)
    nlinarith [pow_pos hqpos A]
  have hIB_pos : (0 : ℝ) < (Iq K B : ℝ) := by
    have h1 := Iq_lower_bound (K := K) (by omega : 1 ≤ B)
    have h1R : (qK K : ℝ) ^ B ≤ 2 * (B : ℝ) * (Iq K B : ℝ) := by exact_mod_cast (by linarith : qK K ^ B ≤ 2 * B * Iq K B)
    nlinarith [pow_pos hqpos B]
  have htriv : |(1 / ((Iq K A : ℝ) * (Iq K B : ℝ))) *
      ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ monicIrredFinsetK K B, (muK (N.1 + P * Q) : ℝ)| ≤ 1 := by
    rw [one_div_mul_eq_div, abs_div, abs_of_pos (mul_pos hIA_pos hIB_pos), div_le_one (mul_pos hIA_pos hIB_pos)]
    calc _ ≤ ∑ P ∈ monicIrredFinsetK K A, |∑ Q ∈ monicIrredFinsetK K B, (muK (N.1 + P * Q) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ monicIrredFinsetK K B, (1 : ℝ) :=
          Finset.sum_le_sum (fun P _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum (fun Q _ => by exact_mod_cast abs_muK_le_one (N.1 + P * Q))))
      _ = (Iq K A : ℝ) * (Iq K B : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, Iq]
  by_cases hAlo : A < A₀
  · have hn_le : (n : ℝ) ≤ 2 * (A₀ : ℝ) := by exact_mod_cast (by dsimp only [A] at hAlo ⊢; omega : n ≤ 2 * A₀)
    have h1le : 1 ≤ Real.sqrt (2 * (A₀ : ℝ)) * (((B : ℝ) + Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
      rw [← mul_div_assoc, one_le_div (Real.sqrt_pos.mpr hn_pos)]
      have hsq : Real.sqrt (n : ℝ) ≤ Real.sqrt (2 * (A₀ : ℝ)) := Real.sqrt_le_sqrt hn_le
      have hB1 : (1 : ℝ) ≤ (B : ℝ) + Real.log (n : ℝ) := by
        have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
        linarith
      nlinarith [Real.sqrt_nonneg (2 * (A₀ : ℝ))]
    refine htriv.trans (h1le.trans ?_)
    have hnn1 : 0 ≤ Real.sqrt ((n : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ ((B : ℝ) + Real.log (n : ℝ)) / Real.sqrt (n : ℝ) := by positivity
    rw [mul_add]
    have hC_ge : Real.sqrt (2 * (A₀ : ℝ)) ≤ C := by dsimp only [C]; linarith [Real.sqrt_nonneg (4 * C_off)]
    have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
    linarith [mul_le_mul_of_nonneg_right hC_ge hnn2, mul_nonneg hC_nn hnn1]
  · push Not at hAlo
    by_cases hqB_sm : (qK K : ℝ) ^ B ≤ (n : ℝ) * (B : ℝ)
    · -- Trivial regime `q^B ≤ n B`: `1 ≤ √(n B / q^B)`
      have h1le : 1 ≤ Real.sqrt ((n : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) :=
        Real.one_le_sqrt.mpr ((one_le_div (pow_pos hqpos B)).mpr hqB_sm)
      refine htriv.trans ?_
      have hnn2 : 0 ≤ ((B : ℝ) + Real.log (n : ℝ)) / Real.sqrt (n : ℝ) := by positivity
      dsimp only [C]; nlinarith [Real.sqrt_nonneg (4 * C_off), Real.sqrt_nonneg (2 * (A₀ : ℝ))]
    · push Not at hqB_sm
      -- Main regime `A ≥ A₀` and `n * B < q^B`: discard `Q ∣ N` (`≤ n / B` primes) before Cauchy–Schwarz
      set I_good := (monicIrredFinsetK K B).filter (fun Q => ¬ (Q ∣ N.1))
      set I_bad := (monicIrredFinsetK K B).filter (fun Q => Q ∣ N.1)
      have hsplit : (∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ monicIrredFinsetK K B, (muK (N.1 + P * Q) : ℝ)) =
          (∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ I_good, (∏ _i : Fin 1, (muK (P * Q + N.1) : ℤ) : ℝ)) +
          (∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ I_bad, (muK (N.1 + P * Q) : ℝ)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun P _ => ?_)
        rw [← Finset.sum_filter_add_sum_filter_not (monicIrredFinsetK K B) (fun Q => Q ∣ N.1), add_comm]
        congr 1; exact Finset.sum_congr rfl (fun Q _ => by simp [add_comm])
      have hgood : |(1 / ((Iq K A : ℝ) * (Iq K B : ℝ))) *
          ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ I_good, (∏ _i : Fin 1, (muK (P * Q + N.1) : ℤ) : ℝ)| ≤
          2 * Real.sqrt ((n : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) +
            Real.sqrt (4 * C_off) * (((B : ℝ) + Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
        have hcs := cs_semiprime_avg_le (K := K) (k := 1) (A := A) (B := B) le_rfl (by omega) (by omega)
          (fun _ => N.1) I_good (Finset.filter_subset _ _) hCoff
          (fun Q₁ hQ1 Q₂ hQ2 hne => hoff A B hAlo hB2 (by simpa using hBA) Q₁ Q₂
            (Finset.mem_filter.mp hQ1).1 (Finset.mem_filter.mp hQ2).1 hne (fun _ => N.1)
            (fun _ => ⟨(Finset.mem_filter.mp hQ1).2, (Finset.mem_filter.mp hQ2).2⟩)
            (fun i j hij => absurd (Subsingleton.elim i j) hij)
            (fun _ => by rw [N.2.2]; dsimp only [A]; omega))
        have ht1 : Real.sqrt ((A : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) ≤ Real.sqrt ((n : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : A ≤ n)) (by positivity)) (by positivity))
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
          linarith [mul_le_mul (by linarith : (B : ℝ) + Real.log (A : ℝ) ≤ (B : ℝ) + Real.log (n : ℝ)) hsq (Real.sqrt_nonneg _) (by positivity)]
        linarith
      have hbad : |(1 / ((Iq K A : ℝ) * (Iq K B : ℝ))) *
          ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ I_bad, (muK (N.1 + P * Q) : ℝ)| ≤
          2 * Real.sqrt ((n : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) := by
        have hbad_cnt : (I_bad.card : ℝ) * (B : ℝ) ≤ (n : ℝ) := by
          have h1 : I_bad.card ≤ n / B := N.2.2 ▸ card_irred_dvd_le N.2.1.ne_zero (by omega : 1 ≤ B)
          have h2 : I_bad.card * B ≤ n := (Nat.mul_le_mul_right B h1).trans (Nat.div_mul_le_self n B)
          exact_mod_cast h2
        have hIB_lo : (qK K : ℝ) ^ B ≤ 2 * (B : ℝ) * (Iq K B : ℝ) := by
          have := Iq_lower_bound (K := K) (by omega : 1 ≤ B); exact_mod_cast (by linarith : qK K ^ B ≤ 2 * B * Iq K B)
        have hratio : (I_bad.card : ℝ) / (Iq K B : ℝ) ≤ 2 * ((n : ℝ) / (qK K : ℝ) ^ B) := by
          rw [← mul_div_assoc, div_le_div_iff₀ hIB_pos (pow_pos hqpos B)]
          have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
          have h1 : (I_bad.card : ℝ) * (qK K : ℝ) ^ B * (B : ℝ) ≤ 2 * (n : ℝ) * (Iq K B : ℝ) * (B : ℝ) := by
            calc _ = ((I_bad.card : ℝ) * (B : ℝ)) * (qK K : ℝ) ^ B := by ring
              _ ≤ (n : ℝ) * (2 * (B : ℝ) * (Iq K B : ℝ)) := mul_le_mul hbad_cnt hIB_lo (by positivity) (by positivity)
              _ = _ := by ring
          nlinarith
        have hnq_le : (n : ℝ) / (qK K : ℝ) ^ B ≤ Real.sqrt ((n : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) := by
          refine Real.le_sqrt_of_sq_le ?_
          have h1 : (n : ℝ) / (qK K : ℝ) ^ B ≤ 1 := (div_le_one (pow_pos hqpos B)).mpr (by
            have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
            nlinarith)
          have h2 : (n : ℝ) / (qK K : ℝ) ^ B ≤ (n : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
            nlinarith
          nlinarith [div_nonneg hn_pos.le (pow_nonneg hqpos.le B)]
        have hsum_b : |∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ I_bad, (muK (N.1 + P * Q) : ℝ)| ≤ (Iq K A : ℝ) * (I_bad.card : ℝ) := by
          calc _ ≤ ∑ P ∈ monicIrredFinsetK K A, |∑ Q ∈ I_bad, (muK (N.1 + P * Q) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ I_bad, (1 : ℝ) := Finset.sum_le_sum (fun P _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun Q _ => by exact_mod_cast abs_muK_le_one _)))
            _ = (Iq K A : ℝ) * (I_bad.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, Iq]
        rw [one_div_mul_eq_div, abs_div, abs_of_pos (mul_pos hIA_pos hIB_pos)]
        calc _ ≤ ((Iq K A : ℝ) * (I_bad.card : ℝ)) / ((Iq K A : ℝ) * (Iq K B : ℝ)) := div_le_div_of_nonneg_right hsum_b (by positivity)
          _ = (I_bad.card : ℝ) / (Iq K B : ℝ) := by field_simp [hIA_pos.ne', hIB_pos.ne']
          _ ≤ 2 * ((n : ℝ) / (qK K : ℝ) ^ B) := hratio
          _ ≤ 2 * Real.sqrt ((n : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) := by linarith
      rw [hsplit, mul_add]
      refine (abs_add_le _ _).trans ?_
      have hnn1 : 0 ≤ Real.sqrt ((n : ℝ) * (B : ℝ) / (qK K : ℝ) ^ B) := Real.sqrt_nonneg _
      have hnn2 : 0 ≤ ((B : ℝ) + Real.log (n : ℝ)) / Real.sqrt (n : ℝ) := by positivity
      dsimp only [C]; nlinarith [Real.sqrt_nonneg (4 * C_off), Real.sqrt_nonneg (2 * (A₀ : ℝ))]

end GeneralChar2Field

/-! ## Section 3: Explicit Fixed-`q = 2` (`K = ZMod 2`) Main Theorems -/

/-- **Patched Theorem 4B-1, Statement 1 over `𝔽₂[X]` (`q = 2` fixed, unconditional)**:
for every `k ≥ 1`, there exists `C > 0` such that for all `2 ≤ B`, `100 * k^2 * B ≤ A`,
and pairwise distinct nonzero `h : Fin k → (ZMod 2)[X]` with `deg (h i) < B`:
`|(I₂(A) I₂(B))⁻¹ ∑_{P ∈ I_A} ∑_{Q ∈ I_B} ∏_{i=1}^k μ(P Q + h_i)| ≤ C * (√((A+B) B / 2^B) + (B + log(A+B)) / √(A+B))`. -/
theorem thm_q2_shifted_semiprime_chowla {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B : ℕ), 2 ≤ B → 100 * k ^ 2 * B ≤ A →
      ∀ (h : Fin k → (ZMod 2)[X]),
        (∀ i, h i ≠ 0 ∧ (h i).natDegree < B) →
        (∀ i j, i ≠ j → h i ≠ h j) →
        |(1 / ((Iq (ZMod 2) A : ℝ) * (Iq (ZMod 2) B : ℝ))) *
          ∑ P ∈ monicIrredFinsetK (ZMod 2) A, ∑ Q ∈ monicIrredFinsetK (ZMod 2) B,
            (∏ i : Fin k, (muK (P * Q + h i) : ℤ) : ℝ)| ≤
          C * (Real.sqrt (((A + B : ℕ) : ℝ) * (B : ℝ) / (2 : ℝ) ^ B) +
            ((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / Real.sqrt ((A + B : ℕ) : ℝ)) := by
  have hq2 : (qK (ZMod 2) : ℝ) = 2 := by unfold qK; norm_num
  simpa [hq2] using thm_Fq_shifted_semiprime_chowla (K := ZMod 2) hk

/-- **Zero-shift stripping corollary** for `thm_q2_shifted_semiprime_chowla`:
if one shift equals `0` and `B < A`, then `μ(P Q) = 1` for every `P ∈ I_A, Q ∈ I_B` (since `P ≠ Q`),
reducing `(k + 1)`-point correlation with one zero shift directly to `k`-point correlation! -/
theorem cor_q2_strip_zero_shift {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B : ℕ), 2 ≤ B → 100 * k ^ 2 * B ≤ A →
      ∀ (h : Fin (k + 1) → (ZMod 2)[X]),
        h (Fin.last k) = 0 →
        (∀ i : Fin k, h i.castSucc ≠ 0 ∧ (h i.castSucc).natDegree < B) →
        (∀ i j : Fin k, i ≠ j → h i.castSucc ≠ h j.castSucc) →
        |(1 / ((Iq (ZMod 2) A : ℝ) * (Iq (ZMod 2) B : ℝ))) *
          ∑ P ∈ monicIrredFinsetK (ZMod 2) A, ∑ Q ∈ monicIrredFinsetK (ZMod 2) B,
            (∏ i : Fin (k + 1), (muK (P * Q + h i) : ℤ) : ℝ)| ≤
          C * (Real.sqrt (((A + B : ℕ) : ℝ) * (B : ℝ) / (2 : ℝ) ^ B) +
            ((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / Real.sqrt ((A + B : ℕ) : ℝ)) := by
  obtain ⟨C, hC, hthm⟩ := thm_q2_shifted_semiprime_chowla hk
  refine ⟨C, hC, fun A B hB2 hBA h hlast hnz hdist => ?_⟩
  have hrew : (∑ P ∈ monicIrredFinsetK (ZMod 2) A, ∑ Q ∈ monicIrredFinsetK (ZMod 2) B,
      (∏ i : Fin (k + 1), (muK (P * Q + h i) : ℤ) : ℝ)) =
      ∑ P ∈ monicIrredFinsetK (ZMod 2) A, ∑ Q ∈ monicIrredFinsetK (ZMod 2) B,
        (∏ i : Fin k, (muK (P * Q + h i.castSucc) : ℤ) : ℝ) := by
    refine Finset.sum_congr rfl (fun P hP => Finset.sum_congr rfl (fun Q hQ => ?_))
    obtain ⟨hPm, hPirr, hPd⟩ := mem_monicIrredFinsetK_iff.mp hP
    obtain ⟨hQm, hQirr, hQd⟩ := mem_monicIrredFinsetK_iff.mp hQ
    have hPneQ : P ≠ Q := fun heq => by
      have h1 := congrArg Polynomial.natDegree heq; rw [hPd, hQd] at h1
      have h2 : 100 * B ≤ A := (Nat.mul_le_mul_right B (show 100 ≤ 100 * k ^ 2 by nlinarith)).trans hBA
      omega
    have hcop : IsCoprime P Q := hPirr.coprime_iff_not_dvd.mpr (fun hd => hPneQ
      (monic_prime_dvd_prime_eq hPm hQm (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr)
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hQirr) hd))
    have hmu1 : muK (P * Q + h (Fin.last k)) = 1 := by
      rw [hlast, add_zero, muK_mul_coprime hcop, muK_irreducible hPirr, muK_irreducible hQirr]; norm_num
    rw [Fin.prod_univ_castSucc, hmu1, Int.cast_one, mul_one]
  rw [hrew]; exact hthm A B hB2 hBA (fun i => h i.castSucc) hnz hdist

/-- **Patched Theorem 4B-1, Statement 2 over `𝔽₂[X]` (`q = 2` fixed, unconditional & uniform in `N`)**:
there exists `C > 0` such that for all `n ≥ 4`, `2 ≤ B`, `100 * B ≤ n - 1 - B`, and **every**
monic polynomial `N ∈ ℳ_n(𝔽₂)`:
`|(I₂(n-1-B) I₂(B))⁻¹ ∑_{P ∈ I_{n-1-B}} ∑_{Q ∈ I_B} μ(N + P Q)| ≤ C * (√(n B / 2^B) + (B + log n) / √n)`.
In particular, for any `B = B(n)` with `3 log₂ n ≤ B = o(√n)`, the RHS is `o(1)` uniformly in `N`! -/
theorem thm_q2_binary_goldbach_mobius_uniform :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n B : ℕ), 4 ≤ n → 2 ≤ B → 100 * B ≤ n - 1 - B →
      ∀ (N : MonicDegK (ZMod 2) n),
        |(1 / ((Iq (ZMod 2) (n - 1 - B) : ℝ) * (Iq (ZMod 2) B : ℝ))) *
          ∑ P ∈ monicIrredFinsetK (ZMod 2) (n - 1 - B), ∑ Q ∈ monicIrredFinsetK (ZMod 2) B,
            (muK (N.1 + P * Q) : ℝ)| ≤
          C * (Real.sqrt ((n : ℝ) * (B : ℝ) / (2 : ℝ) ^ B) +
            ((B : ℝ) + Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
  have hq2 : (qK (ZMod 2) : ℝ) = 2 := by unfold qK; norm_num
  simpa [hq2] using thm_Fq_binary_goldbach_mobius_uniform (K := ZMod 2)

end SuperPolyChar2.Part33c
