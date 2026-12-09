import SuperPolyChar2.Part36b2bLiouvilleOffDiag

/-!
# Frontier 5B v2 — Part 36b: Zero-Weil-RH General Bilinear Type II Cancellation on All Sublinear `B = o(n)`

Assembles the main general bilinear Type II cancellation theorems (**Patched Theorem 5B-1, Statements 1 & 2**)
over every characteristic-2 finite field `K = 𝔽_{2^r}` (and explicit fixed `q = 2`, `K = ZMod 2`),
completely unconditionally and **without Weil RH**:

For every `ε > 0`, there exists `C = C(K, ε) > 0` such that for all `A, B ≥ 1` (with `n = A + B`),
all nonzero `h ∈ K[X]` of degree `≤ A + B + 1` (covering simultaneously fixed shifts `h ≠ 0` and
arbitrary moving shifts `N ∈ ℳ_n(K)`!), and all arbitrary `1`-bounded real weights `|α(a)|, |β(b)| ≤ 1`:
```
|(q^A q^B)⁻¹ ∑_{a ∈ ℳ_A} ∑_{b ∈ ℳ_B} α(a) β(b) f(a b + h)|
  ≤ C * (q^(-(1/2 - ε) B) + (B + log(A + B)) / (A + B))
```
for BOTH `f = muK` (`thm_general_typeII_mu_uniform_Fq`, `thm_general_typeII_mu_uniform_F2`)
and `f = lambdaK` (`thm_general_typeII_lambda_uniform_Fq`, `thm_general_typeII_lambda_uniform_F2`),
giving uniform `o(1)` cancellation throughout the entire sublinear range `ω(1) ≤ B = o(n)`!

All proofs rely strictly on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace SuperPolyChar2.Part36b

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
open SuperPolyChar2.Part36b1b
open SuperPolyChar2.Part36b2a
open SuperPolyChar2.Part36b2b
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Reusable Cauchy–Schwarz assembly lemma for general `1`-bounded bilinear Type II sums:
lifts any off-diagonal pair correlation bound (weighted by `(fBadModK b₁ + fBadModK b₂)^2`)
to a uniform `C * (q^(-(1/2 - ε) B) + (B + log(A + B)) / (A + B))` bound over all `A, B ≥ 1`,
all nonzero `h` with `deg h ≤ A + B + 1`, and all `1`-bounded weights `α, β`. -/
private theorem general_typeII_avg_le_of_offdiag
    (f : K[X] → ℤ) (hf_bdd : ∀ p, |f p| ≤ 1)
    {A₀ c_BA : ℕ} (hcBA : 1 ≤ c_BA) {C_off : ℝ} (hCoff : 0 < C_off)
    (hoff : ∀ (A B : ℕ), A₀ ≤ A → 1 ≤ B → c_BA * B ≤ A →
      ∀ (b₁ b₂ h : K[X]),
        b₁.Monic → b₂.Monic → b₁.natDegree = B → b₂.natDegree = B →
        h ≠ 0 → h.natDegree ≤ A + B + 1 →
        (∀ U : K[X], b₁ * b₂ * (b₁ + b₂) * h ≠ U ^ 2) →
        (∀ V : K[X], Polynomial.X * (b₁ * b₂ * (b₁ + b₂) * h) ≠ V ^ 2) →
        letI : Fintype (MonicDegK K A) := fintypeMonicDegK K A
        |(1 / (qK K : ℝ) ^ A) *
          ∑ a : MonicDegK K A, ((f (b₁ * a.1 + h) * f (b₂ * a.1 + h) : ℤ) : ℝ)| ≤
          C_off * (fBadModK (K := K) b₁ + fBadModK (K := K) b₂) ^ 2 *
            (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B : ℕ), 1 ≤ A → 1 ≤ B →
      ∀ (h : K[X]), h ≠ 0 → h.natDegree ≤ A + B + 1 →
      ∀ (α β : K[X] → ℝ), (∀ a, |α a| ≤ 1) → (∀ b, |β b| ≤ 1) →
      letI : Fintype (MonicDegK K A) := fintypeMonicDegK K A
      letI : Fintype (MonicDegK K B) := fintypeMonicDegK K B
      |(1 / ((qK K : ℝ) ^ A * (qK K : ℝ) ^ B)) *
        ∑ a : MonicDegK K A, ∑ b : MonicDegK K B, α a.1 * β b.1 * (f (a.1 * b.1 + h) : ℝ)| ≤
        C * ((qK K : ℝ) ^ (-(1 / 2 - ε) * (B : ℝ)) +
          ((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / ((A + B : ℕ) : ℝ)) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by linarith only [hqge2]
  set ε' : ℝ := min ε (1 / 4)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left ε (1 / 4)
  have h2ε'_pos : 0 < 2 * ε' := by linarith only [hε'_pos]
  obtain ⟨C_rare, hCrare_pos, hrare⟩ := card_rare_sq_pairs_le (K := K) h2ε'_pos
  set C₁ : ℝ := Real.sqrt (1 + 2 * C_rare)
  set C₂ : ℝ := 2 * Real.sqrt (4 * Real.exp 3 * C_off)
  set C₃ : ℝ := (A₀ : ℝ) + (c_BA : ℝ) + 2
  set C : ℝ := max (max C₁ C₂) C₃
  have hC3_pos : 0 < C₃ := by dsimp only [C₃]; positivity
  have hC_pos : 0 < C := lt_of_lt_of_le hC3_pos (le_max_right _ _)
  refine ⟨C, hC_pos, fun A B hA1 hB1 h hh0 hhd α β hα hβ => ?_⟩
  let _ : Fintype (MonicDegK K A) := fintypeMonicDegK K A
  let _ : Fintype (MonicDegK K B) := fintypeMonicDegK K B
  have hqA_pos : (0 : ℝ) < (qK K : ℝ) ^ A := pow_pos hqpos A
  have hqB_pos : (0 : ℝ) < (qK K : ℝ) ^ B := pow_pos hqpos B
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hn_pos : (0 : ℝ) < ((A + B : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < A + B)
  have hlogn_nn : 0 ≤ Real.log ((A + B : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ A + B))
  have hrpow_nn : 0 ≤ (qK K : ℝ) ^ (-(1 / 2 - ε) * (B : ℝ)) := Real.rpow_nonneg hqpos.le _
  have hfrac_nn : 0 ≤ ((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / ((A + B : ℕ) : ℝ) :=
    div_nonneg (add_nonneg hBpos.le hlogn_nn) hn_pos.le
  have hf_le1 : ∀ p : K[X], |(f p : ℝ)| ≤ 1 := fun p => by exact_mod_cast hf_bdd p
  -- Trivial `1`-boundedness of the bilinear average
  have htriv : |(1 / ((qK K : ℝ) ^ A * (qK K : ℝ) ^ B)) *
      ∑ a : MonicDegK K A, ∑ b : MonicDegK K B, α a.1 * β b.1 * (f (a.1 * b.1 + h) : ℝ)| ≤ 1 := by
    rw [one_div_mul_eq_div, abs_div, abs_of_pos (mul_pos hqA_pos hqB_pos), div_le_one (mul_pos hqA_pos hqB_pos)]
    calc |∑ a : MonicDegK K A, ∑ b : MonicDegK K B, α a.1 * β b.1 * (f (a.1 * b.1 + h) : ℝ)|
        ≤ ∑ a : MonicDegK K A, |∑ b : MonicDegK K B, α a.1 * β b.1 * (f (a.1 * b.1 + h) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : MonicDegK K A, ∑ _b : MonicDegK K B, (1 : ℝ) :=
          Finset.sum_le_sum (fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun b _ => by
            rw [abs_mul, abs_mul]
            have h1 : |α a.1| * |β b.1| ≤ 1 := by
              nlinarith only [hα a.1, hβ b.1, abs_nonneg (α a.1), abs_nonneg (β b.1)]
            nlinarith only [h1, hf_le1 (a.1 * b.1 + h), abs_nonneg (α a.1), abs_nonneg (β b.1),
              abs_nonneg (f (a.1 * b.1 + h) : ℝ)])))
      _ = (qK K : ℝ) ^ A * (qK K : ℝ) ^ B := by
          simp only [Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, mul_one, Nat.cast_pow]
  -- Case 1: `A < A₀` or `A < c_BA * B` (trivial bound is absorbed by `C₃ * (B + log(A + B)) / (A + B)`)
  by_cases hreg : A < A₀ ∨ A < c_BA * B
  · have hn_le_CB : ((A + B : ℕ) : ℝ) ≤ C₃ * (B : ℝ) := by
      have hnat : A + B ≤ (A₀ + c_BA + 2) * B := by
        rcases hreg with hlt | hlt
        · have h1 : A ≤ A₀ * B := (le_of_lt hlt).trans (Nat.le_mul_of_pos_right A₀ (by omega))
          have h2 : A + B ≤ (A₀ + 1) * B := by
            calc A + B ≤ A₀ * B + 1 * B := by omega
              _ = (A₀ + 1) * B := by ring
          exact h2.trans (Nat.mul_le_mul_right B (by omega))
        · have h2 : A + B ≤ (c_BA + 1) * B := by
            calc A + B ≤ c_BA * B + 1 * B := by omega
              _ = (c_BA + 1) * B := by ring
          exact h2.trans (Nat.mul_le_mul_right B (by omega))
      have hR : ((A + B : ℕ) : ℝ) ≤ ((A₀ + c_BA + 2 : ℕ) : ℝ) * (B : ℝ) := by exact_mod_cast hnat
      have hC3_eq : C₃ = ((A₀ + c_BA + 2 : ℕ) : ℝ) := by dsimp only [C₃]; push_cast; ring
      rwa [hC3_eq]
    have h1_le : (1 : ℝ) ≤ C₃ * (((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / ((A + B : ℕ) : ℝ)) := by
      rw [← mul_div_assoc, one_le_div hn_pos]
      have hmul : C₃ * (B : ℝ) ≤ C₃ * ((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlogn_nn]) hC3_pos.le
      exact hn_le_CB.trans hmul
    have hC3_le_C : C₃ ≤ C := le_max_right _ _
    refine htriv.trans (h1_le.trans ?_)
    have hstep1 : C₃ * (((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / ((A + B : ℕ) : ℝ)) ≤
        C * (((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / ((A + B : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hC3_le_C hfrac_nn
    have hstep2 : (0 : ℝ) ≤ C * (qK K : ℝ) ^ (-(1 / 2 - ε) * (B : ℝ)) :=
      mul_nonneg hC_pos.le hrpow_nn
    linarith only [hstep1, hstep2]
  -- Case 2: Main regime `A₀ ≤ A` and `c_BA * B ≤ A`
  · push Not at hreg
    obtain ⟨hA0_le, hcBA_le⟩ := hreg
    have hB_le_A : B ≤ A := (Nat.le_mul_of_pos_left B (by omega : 0 < c_BA)).trans hcBA_le
    set S_tot : ℝ := ∑ a : MonicDegK K A, ∑ b : MonicDegK K B, α a.1 * β b.1 * (f (a.1 * b.1 + h) : ℝ)
    -- Step 2a: Cauchy–Schwarz in `a : MonicDegK K A`
    have hcs_sq : S_tot ^ 2 ≤ (qK K : ℝ) ^ A *
        ∑ a : MonicDegK K A, (∑ b : MonicDegK K B, β b.1 * (f (a.1 * b.1 + h) : ℝ)) ^ 2 := by
      have hS_rew : S_tot = ∑ a : MonicDegK K A, α a.1 * (∑ b : MonicDegK K B, β b.1 * (f (a.1 * b.1 + h) : ℝ)) := by
        dsimp only [S_tot]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun b _ => by ring)
      rw [hS_rew]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (MonicDegK K A))
        (fun a => α a.1) (fun a => ∑ b : MonicDegK K B, β b.1 * (f (a.1 * b.1 + h) : ℝ))
      have hα_sum : ∑ a : MonicDegK K A, (α a.1) ^ 2 ≤ (qK K : ℝ) ^ A := by
        calc ∑ a : MonicDegK K A, (α a.1) ^ 2
            ≤ ∑ _a : MonicDegK K A, (1 : ℝ) := Finset.sum_le_sum (fun a _ => by
              rw [← sq_abs]
              nlinarith only [hα a.1, abs_nonneg (α a.1)])
          _ = (qK K : ℝ) ^ A := by
              simp only [Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, mul_one, Nat.cast_pow]
      exact hcs.trans (mul_le_mul_of_nonneg_right hα_sum (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    -- Step 2b: Expand square in `b₁, b₂` and interchange summation
    have hexpand : ∑ a : MonicDegK K A, (∑ b : MonicDegK K B, β b.1 * (f (a.1 * b.1 + h) : ℝ)) ^ 2 ≤
        (qK K : ℝ) ^ A * ∑ p : MonicDegK K B × MonicDegK K B,
          |(1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A, ((f (p.1.1 * a.1 + h) * f (p.2.1 * a.1 + h) : ℤ) : ℝ)| := by
      have hrew : ∑ a : MonicDegK K A, (∑ b : MonicDegK K B, β b.1 * (f (a.1 * b.1 + h) : ℝ)) ^ 2 =
          ∑ p : MonicDegK K B × MonicDegK K B,
            (β p.1.1 * β p.2.1) * ∑ a : MonicDegK K A, ((f (p.1.1 * a.1 + h) * f (p.2.1 * a.1 + h) : ℤ) : ℝ) := by
        have hinner : ∀ a : MonicDegK K A,
            (∑ b : MonicDegK K B, β b.1 * (f (a.1 * b.1 + h) : ℝ)) ^ 2 =
            ∑ p : MonicDegK K B × MonicDegK K B,
              (β p.1.1 * β p.2.1) * ((f (p.1.1 * a.1 + h) * f (p.2.1 * a.1 + h) : ℤ) : ℝ) := fun a => by
          rw [sq, Finset.sum_mul_sum, ← Finset.univ_product_univ, ← Finset.sum_product']
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Int.cast_mul, mul_comm a.1 p.1.1, mul_comm a.1 p.2.1]; ring
        rw [Finset.sum_congr rfl (fun a _ => hinner a), Finset.sum_comm]
        exact Finset.sum_congr rfl (fun p _ => by rw [Finset.mul_sum])
      rw [hrew, Finset.mul_sum]
      refine Finset.sum_le_sum (fun p _ => ?_)
      have hβ_le : |β p.1.1 * β p.2.1| ≤ 1 := by
        rw [abs_mul]; nlinarith only [hβ p.1.1, hβ p.2.1, abs_nonneg (β p.1.1), abs_nonneg (β p.2.1)]
      set innerSum : ℝ := ∑ a : MonicDegK K A, ((f (p.1.1 * a.1 + h) * f (p.2.1 * a.1 + h) : ℤ) : ℝ)
      have h1 : (β p.1.1 * β p.2.1) * innerSum ≤ |innerSum| := by
        calc (β p.1.1 * β p.2.1) * innerSum ≤ |(β p.1.1 * β p.2.1) * innerSum| := le_abs_self _
          _ = |β p.1.1 * β p.2.1| * |innerSum| := abs_mul _ _
          _ ≤ 1 * |innerSum| := mul_le_mul_of_nonneg_right hβ_le (abs_nonneg _)
          _ = |innerSum| := one_mul _
      have h2 : (qK K : ℝ) ^ A * |(1 / (qK K : ℝ) ^ A) * innerSum| = |innerSum| := by
        rw [abs_mul, abs_of_pos (div_pos one_pos hqA_pos), ← mul_assoc, mul_one_div_cancel hqA_pos.ne', one_mul]
      linarith only [h1, h2]
    -- Step 2c: Divide by `(q^A * q^B)^2`
    have havg_sq : (|(1 / ((qK K : ℝ) ^ A * (qK K : ℝ) ^ B)) * S_tot|) ^ 2 ≤
        (1 / (qK K : ℝ) ^ (2 * B)) * ∑ p : MonicDegK K B × MonicDegK K B,
          |(1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A, ((f (p.1.1 * a.1 + h) * f (p.2.1 * a.1 + h) : ℤ) : ℝ)| := by
      rw [sq_abs, mul_pow, one_div_pow, mul_pow, one_div_mul_eq_div]
      have hdenom : ((qK K : ℝ) ^ A) ^ 2 * ((qK K : ℝ) ^ B) ^ 2 = ((qK K : ℝ) ^ A) ^ 2 * (qK K : ℝ) ^ (2 * B) := by
        rw [two_mul, pow_add]; ring
      rw [hdenom]
      calc S_tot ^ 2 / (((qK K : ℝ) ^ A) ^ 2 * (qK K : ℝ) ^ (2 * B))
          ≤ ((qK K : ℝ) ^ A * ((qK K : ℝ) ^ A * ∑ p : MonicDegK K B × MonicDegK K B,
              |(1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A, ((f (p.1.1 * a.1 + h) * f (p.2.1 * a.1 + h) : ℤ) : ℝ)|)) /
              (((qK K : ℝ) ^ A) ^ 2 * (qK K : ℝ) ^ (2 * B)) :=
            div_le_div_of_nonneg_right (hcs_sq.trans (mul_le_mul_of_nonneg_left hexpand hqA_pos.le))
              (mul_nonneg (sq_nonneg _) (pow_nonneg hqpos.le _))
        _ = (1 / (qK K : ℝ) ^ (2 * B)) * ∑ p : MonicDegK K B × MonicDegK K B,
              |(1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A, ((f (p.1.1 * a.1 + h) * f (p.2.1 * a.1 + h) : ℤ) : ℝ)| := by
            field_simp [hqA_pos.ne', (pow_pos hqpos (2 * B)).ne']
    -- Step 2d: Partition `(b₁, b₂)` into diagonal + rare degenerate pairs vs. non-degenerate pairs
    set isBadPair : MonicDegK K B × MonicDegK K B → Prop := fun p =>
      p.1 = p.2 ∨
      (∃ U : K[X], p.1.1 * p.2.1 * (p.1.1 + p.2.1) * h = U ^ 2) ∨
      (∃ V : K[X], Polynomial.X * (p.1.1 * p.2.1 * (p.1.1 + p.2.1) * h) = V ^ 2)
    set P_bad := (Finset.univ : Finset (MonicDegK K B × MonicDegK K B)).filter isBadPair
    set P_good := (Finset.univ : Finset (MonicDegK K B × MonicDegK K B)).filter (fun p => ¬ isBadPair p)
    have hbad_part : (1 / (qK K : ℝ) ^ (2 * B)) * ∑ p ∈ P_bad,
        |(1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A, ((f (p.1.1 * a.1 + h) * f (p.2.1 * a.1 + h) : ℤ) : ℝ)| ≤
        (1 + 2 * C_rare) * (qK K : ℝ) ^ (-(1 - 2 * ε') * (B : ℝ)) := by
      have hterm1 : ∀ p ∈ P_bad,
          |(1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A, ((f (p.1.1 * a.1 + h) * f (p.2.1 * a.1 + h) : ℤ) : ℝ)| ≤ 1 := fun p _ => by
        rw [one_div_mul_eq_div, abs_div, abs_of_pos hqA_pos, div_le_one hqA_pos]
        calc _ ≤ ∑ a : MonicDegK K A, |((f (p.1.1 * a.1 + h) * f (p.2.1 * a.1 + h) : ℤ) : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _a : MonicDegK K A, (1 : ℝ) := Finset.sum_le_sum (fun a _ => by
              rw [Int.cast_mul, abs_mul]
              nlinarith only [hf_le1 (p.1.1 * a.1 + h), hf_le1 (p.2.1 * a.1 + h),
                abs_nonneg (f (p.1.1 * a.1 + h) : ℝ), abs_nonneg (f (p.2.1 * a.1 + h) : ℝ)])
          _ = (qK K : ℝ) ^ A := by
              simp only [Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, mul_one, Nat.cast_pow]
      set P_diag := (Finset.univ : Finset (MonicDegK K B × MonicDegK K B)).filter (fun p => p.1 = p.2)
      set P_sq1 := (Finset.univ : Finset (MonicDegK K B × MonicDegK K B)).filter
        (fun p => p.1 ≠ p.2 ∧ ∃ U : K[X], p.1.1 * p.2.1 * (p.1.1 + p.2.1) * h = U ^ 2)
      set P_sq2 := (Finset.univ : Finset (MonicDegK K B × MonicDegK K B)).filter
        (fun p => p.1 ≠ p.2 ∧ ∃ V : K[X], p.1.1 * p.2.1 * (p.1.1 + p.2.1) * (Polynomial.X * h) = V ^ 2)
      have hcov : P_bad ⊆ (P_diag ∪ P_sq1) ∪ P_sq2 := fun p hp => by
        have hbad := (Finset.mem_filter.mp hp).2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P_diag, P_sq1, P_sq2]
        by_cases heq : p.1 = p.2
        · exact Or.inl (Or.inl heq)
        · rcases hbad with h1 | ⟨U, hU⟩ | ⟨V, hV⟩
          · exact absurd h1 heq
          · exact Or.inl (Or.inr ⟨heq, U, hU⟩)
          · exact Or.inr ⟨heq, V, by rw [← hV]; ring⟩
      have hcard_cov : (P_bad.card : ℝ) ≤ (P_diag.card : ℝ) + (P_sq1.card : ℝ) + (P_sq2.card : ℝ) := by
        have hnat : P_bad.card ≤ P_diag.card + P_sq1.card + P_sq2.card :=
          (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        exact_mod_cast hnat
      have hdiag_card : (P_diag.card : ℝ) / (qK K : ℝ) ^ (2 * B) ≤ (qK K : ℝ) ^ (-(1 - 2 * ε') * (B : ℝ)) := by
        have hd_le : P_diag.card ≤ qK K ^ B := by
          have hinj : P_diag.card ≤ Fintype.card (MonicDegK K B) :=
            Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
              (fun p₁ hp₁ p₂ hp₂ hfst => Prod.ext hfst
                ((Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2.symm.trans
                  (hfst.trans (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2)))
          rwa [card_monicDegK] at hinj
        calc (P_diag.card : ℝ) / (qK K : ℝ) ^ (2 * B)
            ≤ (qK K : ℝ) ^ B / (qK K : ℝ) ^ (2 * B) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hd_le) (pow_nonneg hqpos.le _)
          _ = ((qK K : ℝ) ^ B)⁻¹ := by
              rw [two_mul, pow_add, div_mul_eq_div_div, div_self hqB_pos.ne', one_div]
          _ = (qK K : ℝ) ^ (-(B : ℝ)) := by rw [Real.rpow_neg hqpos.le, Real.rpow_natCast]
          _ ≤ (qK K : ℝ) ^ (-(1 - 2 * ε') * (B : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hqge1 (by nlinarith only [h2ε'_pos, hBpos])
      have hsq1_le : (P_sq1.card : ℝ) / (qK K : ℝ) ^ (2 * B) ≤ C_rare * (qK K : ℝ) ^ (-(1 - 2 * ε') * (B : ℝ)) :=
        hrare B hB1 h hh0
      have hsq2_le : (P_sq2.card : ℝ) / (qK K : ℝ) ^ (2 * B) ≤ C_rare * (qK K : ℝ) ^ (-(1 - 2 * ε') * (B : ℝ)) :=
        hrare B hB1 (Polynomial.X * h) (mul_ne_zero Polynomial.X_ne_zero hh0)
      calc (1 / (qK K : ℝ) ^ (2 * B)) * ∑ p ∈ P_bad,
              |(1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A, ((f (p.1.1 * a.1 + h) * f (p.2.1 * a.1 + h) : ℤ) : ℝ)|
          ≤ (1 / (qK K : ℝ) ^ (2 * B)) * ∑ _p ∈ P_bad, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm1) (div_nonneg zero_le_one (pow_nonneg hqpos.le _))
        _ = (P_bad.card : ℝ) / (qK K : ℝ) ^ (2 * B) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, one_div_mul_eq_div]
        _ ≤ ((P_diag.card : ℝ) + (P_sq1.card : ℝ) + (P_sq2.card : ℝ)) / (qK K : ℝ) ^ (2 * B) :=
            div_le_div_of_nonneg_right hcard_cov (pow_nonneg hqpos.le _)
        _ = (P_diag.card : ℝ) / (qK K : ℝ) ^ (2 * B) + (P_sq1.card : ℝ) / (qK K : ℝ) ^ (2 * B) +
              (P_sq2.card : ℝ) / (qK K : ℝ) ^ (2 * B) := by ring
        _ ≤ (qK K : ℝ) ^ (-(1 - 2 * ε') * (B : ℝ)) + C_rare * (qK K : ℝ) ^ (-(1 - 2 * ε') * (B : ℝ)) +
              C_rare * (qK K : ℝ) ^ (-(1 - 2 * ε') * (B : ℝ)) :=
            add_le_add (add_le_add hdiag_card hsq1_le) hsq2_le
        _ = (1 + 2 * C_rare) * (qK K : ℝ) ^ (-(1 - 2 * ε') * (B : ℝ)) := by ring
    have hgood_part : (1 / (qK K : ℝ) ^ (2 * B)) * ∑ p ∈ P_good,
        |(1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A, ((f (p.1.1 * a.1 + h) * f (p.2.1 * a.1 + h) : ℤ) : ℝ)| ≤
        4 * Real.exp 3 * C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2 := by
      have hper : ∀ p ∈ P_good,
          |(1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A, ((f (p.1.1 * a.1 + h) * f (p.2.1 * a.1 + h) : ℤ) : ℝ)| ≤
          (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) *
            (fBadModK (K := K) p.1.1 + fBadModK (K := K) p.2.1) ^ 2 := fun p hp => by
        have hng := (Finset.mem_filter.mp hp).2
        have hnd1 : ∀ U : K[X], p.1.1 * p.2.1 * (p.1.1 + p.2.1) * h ≠ U ^ 2 := fun U hU =>
          hng (Or.inr (Or.inl ⟨U, hU⟩))
        have hnd2 : ∀ V : K[X], Polynomial.X * (p.1.1 * p.2.1 * (p.1.1 + p.2.1) * h) ≠ V ^ 2 := fun V hV =>
          hng (Or.inr (Or.inr ⟨V, hV⟩))
        have ho := hoff A B hA0_le hB1 hcBA_le p.1.1 p.2.1 h p.1.2.1 p.2.2.1 p.1.2.2 p.2.2.2
          hh0 hhd hnd1 hnd2
        exact ho.trans_eq (by ring)
      have havg_fB : (1 / (qK K : ℝ) ^ (2 * B)) * ∑ p : MonicDegK K B × MonicDegK K B,
          (fBadModK (K := K) p.1.1 + fBadModK (K := K) p.2.1) ^ 2 ≤ 4 * Real.exp 3 := by
        have h2sq : ∑ p : MonicDegK K B × MonicDegK K B, (fBadModK (K := K) p.1.1 + fBadModK (K := K) p.2.1) ^ 2 ≤
            ∑ p : MonicDegK K B × MonicDegK K B,
              (2 * (fBadModK (K := K) p.1.1) ^ 2 + 2 * (fBadModK (K := K) p.2.1) ^ 2) :=
          Finset.sum_le_sum (fun p _ => by nlinarith only [sq_nonneg (fBadModK (K := K) p.1.1 - fBadModK (K := K) p.2.1)])
        have hclean_sum : ∑ p : MonicDegK K B × MonicDegK K B,
            (2 * (fBadModK (K := K) p.1.1) ^ 2 + 2 * (fBadModK (K := K) p.2.1) ^ 2) =
            4 * (qK K : ℝ) ^ B * ∑ b : MonicDegK K B, (fBadModK (K := K) b.1) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_product]
          have h1 : ∑ b₁ : MonicDegK K B, ∑ _b₂ : MonicDegK K B, 2 * (fBadModK (K := K) b₁.1) ^ 2 =
              2 * (qK K : ℝ) ^ B * ∑ b : MonicDegK K B, (fBadModK (K := K) b.1) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, Nat.cast_pow]
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
          have h2 : ∑ _b₁ : MonicDegK K B, ∑ b₂ : MonicDegK K B, 2 * (fBadModK (K := K) b₂.1) ^ 2 =
              2 * (qK K : ℝ) ^ B * ∑ b : MonicDegK K B, (fBadModK (K := K) b.1) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
            ring
          rw [h1, h2]; ring
        have havg1 := avg_fBadModK_sq_le (K := K) B
        calc (1 / (qK K : ℝ) ^ (2 * B)) * ∑ p : MonicDegK K B × MonicDegK K B,
                (fBadModK (K := K) p.1.1 + fBadModK (K := K) p.2.1) ^ 2
            ≤ (1 / (qK K : ℝ) ^ (2 * B)) * (4 * (qK K : ℝ) ^ B * ∑ b : MonicDegK K B, (fBadModK (K := K) b.1) ^ 2) :=
              mul_le_mul_of_nonneg_left (h2sq.trans_eq hclean_sum) (div_nonneg zero_le_one (pow_nonneg hqpos.le _))
          _ = 4 * ((1 / (qK K : ℝ) ^ B) * ∑ b : MonicDegK K B, (fBadModK (K := K) b.1) ^ 2) := by
              rw [two_mul, pow_add]; field_simp [hqB_pos.ne']
          _ ≤ 4 * Real.exp 3 := mul_le_mul_of_nonneg_left havg1 (by norm_num)
      calc (1 / (qK K : ℝ) ^ (2 * B)) * ∑ p ∈ P_good,
              |(1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A, ((f (p.1.1 * a.1 + h) * f (p.2.1 * a.1 + h) : ℤ) : ℝ)|
          ≤ (1 / (qK K : ℝ) ^ (2 * B)) * ∑ p ∈ P_good,
              (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) *
                (fBadModK (K := K) p.1.1 + fBadModK (K := K) p.2.1) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper) (div_nonneg zero_le_one (pow_nonneg hqpos.le _))
        _ = (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) *
              ((1 / (qK K : ℝ) ^ (2 * B)) * ∑ p ∈ P_good, (fBadModK (K := K) p.1.1 + fBadModK (K := K) p.2.1) ^ 2) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) *
              ((1 / (qK K : ℝ) ^ (2 * B)) * ∑ p : MonicDegK K B × MonicDegK K B,
                (fBadModK (K := K) p.1.1 + fBadModK (K := K) p.2.1) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _))
                (div_nonneg zero_le_one (pow_nonneg hqpos.le _)))
              (mul_nonneg hCoff.le (sq_nonneg _))
        _ ≤ (C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2) * (4 * Real.exp 3) :=
            mul_le_mul_of_nonneg_left havg_fB (mul_nonneg hCoff.le (sq_nonneg _))
        _ = 4 * Real.exp 3 * C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2 := by ring
    -- Step 2e: Combine and take square root
    have hsplit_sum : (1 / (qK K : ℝ) ^ (2 * B)) * ∑ p : MonicDegK K B × MonicDegK K B,
        |(1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A, ((f (p.1.1 * a.1 + h) * f (p.2.1 * a.1 + h) : ℤ) : ℝ)| =
        (1 / (qK K : ℝ) ^ (2 * B)) * ∑ p ∈ P_bad,
          |(1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A, ((f (p.1.1 * a.1 + h) * f (p.2.1 * a.1 + h) : ℤ) : ℝ)| +
        (1 / (qK K : ℝ) ^ (2 * B)) * ∑ p ∈ P_good,
          |(1 / (qK K : ℝ) ^ A) * ∑ a : MonicDegK K A, ((f (p.1.1 * a.1 + h) * f (p.2.1 * a.1 + h) : ℤ) : ℝ)| := by
      rw [← mul_add, Finset.sum_filter_add_sum_filter_not Finset.univ isBadPair]
    set u_term : ℝ := C₁ * (qK K : ℝ) ^ (-(1 / 2 - ε') * (B : ℝ))
    set v_term : ℝ := Real.sqrt (4 * Real.exp 3 * C_off) * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ))
    have hu_nn : 0 ≤ u_term := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hqpos.le _)
    have hlogA_nn : 0 ≤ Real.log (A : ℝ) := Real.log_nonneg (by exact_mod_cast hA1)
    have hv_nn : 0 ≤ v_term := mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (add_nonneg hBpos.le hlogA_nn) hApos.le)
    have hu_sq : u_term ^ 2 = (1 + 2 * C_rare) * (qK K : ℝ) ^ (-(1 - 2 * ε') * (B : ℝ)) := by
      dsimp only [u_term, C₁]
      rw [mul_pow, Real.sq_sqrt (by linarith only [hCrare_pos]), ← Real.rpow_natCast ((qK K : ℝ) ^ _),
        ← Real.rpow_mul hqpos.le]
      congr 2; push_cast; ring
    have hv_sq : v_term ^ 2 = 4 * Real.exp 3 * C_off * (((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ)) ^ 2 := by
      dsimp only [v_term]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 3).le) hCoff.le)]
    have hsq_bound : (|(1 / ((qK K : ℝ) ^ A * (qK K : ℝ) ^ B)) * S_tot|) ^ 2 ≤ (u_term + v_term) ^ 2 := by
      have h1 : (|(1 / ((qK K : ℝ) ^ A * (qK K : ℝ) ^ B)) * S_tot|) ^ 2 ≤ u_term ^ 2 + v_term ^ 2 := by
        rw [hu_sq, hv_sq]
        exact havg_sq.trans (by rw [hsplit_sum]; exact add_le_add hbad_part hgood_part)
      nlinarith only [h1, hu_nn, hv_nn]
    have habs_le : |(1 / ((qK K : ℝ) ^ A * (qK K : ℝ) ^ B)) * S_tot| ≤ u_term + v_term := by
      nlinarith only [hsq_bound, hu_nn, hv_nn, abs_nonneg ((1 / ((qK K : ℝ) ^ A * (qK K : ℝ) ^ B)) * S_tot)]
    -- Step 2f: Convert `u_term + v_term` to `C * (q^(-(1/2 - ε) B) + (B + log(A + B)) / (A + B))`
    have hu_le : u_term ≤ C₁ * (qK K : ℝ) ^ (-(1 / 2 - ε) * (B : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hqge1 (by nlinarith only [hε'_le, hBpos]))
        (Real.sqrt_nonneg _)
    have hv_le : v_term ≤ C₂ * (((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / ((A + B : ℕ) : ℝ)) := by
      have hlog_le : Real.log (A : ℝ) ≤ Real.log ((A + B : ℕ) : ℝ) :=
        Real.log_le_log hApos (by exact_mod_cast (by omega : A ≤ A + B))
      have hn_le_2A : ((A + B : ℕ) : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast (by omega : A + B ≤ 2 * A)
      have hfrac_le : ((B : ℝ) + Real.log (A : ℝ)) / (A : ℝ) ≤
          2 * (((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / ((A + B : ℕ) : ℝ)) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hApos hn_pos]
        have hnum : (B : ℝ) + Real.log (A : ℝ) ≤ (B : ℝ) + Real.log ((A + B : ℕ) : ℝ) := by linarith only [hlog_le]
        have h1 := mul_le_mul hnum hn_le_2A hn_pos.le (add_nonneg hBpos.le hlogn_nn)
        linarith only [h1]
      calc v_term ≤ Real.sqrt (4 * Real.exp 3 * C_off) * (2 * (((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / ((A + B : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hfrac_le (Real.sqrt_nonneg _)
        _ = C₂ * (((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / ((A + B : ℕ) : ℝ)) := by dsimp only [C₂]; ring
    have hC1_le : C₁ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
    have hC2_le : C₂ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
    have hfin1 : C₁ * (qK K : ℝ) ^ (-(1 / 2 - ε) * (B : ℝ)) ≤ C * (qK K : ℝ) ^ (-(1 / 2 - ε) * (B : ℝ)) :=
      mul_le_mul_of_nonneg_right hC1_le hrpow_nn
    have hfin2 : C₂ * (((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / ((A + B : ℕ) : ℝ)) ≤
        C * (((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / ((A + B : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hC2_le hfrac_nn
    calc |(1 / ((qK K : ℝ) ^ A * (qK K : ℝ) ^ B)) * S_tot|
        ≤ u_term + v_term := habs_le
      _ ≤ C * (qK K : ℝ) ^ (-(1 / 2 - ε) * (B : ℝ)) +
            C * (((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / ((A + B : ℕ) : ℝ)) :=
          add_le_add (hu_le.trans hfin1) (hv_le.trans hfin2)
      _ = C * ((qK K : ℝ) ^ (-(1 / 2 - ε) * (B : ℝ)) +
            ((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / ((A + B : ℕ) : ℝ)) := by ring

/-- **Patched Theorem 5B-1, Statement 1 (Zero-Weil-RH General Bilinear Type II Möbius Cancellation over `K = 𝔽_{2^r}`)**:
for every `ε > 0`, there exists `C > 0` (depending only on `K` and `ε`) such that uniformly over ALL
`A, B ≥ 1`, ALL nonzero `h ∈ K[X]` with `deg h ≤ A + B + 1` (covering both fixed `h ≠ 0` and
arbitrary moving `N ∈ ℳ_{A+B}(K)` or `ℳ_{A+B+1}(K)`), and ALL `1`-bounded real weights `|α(a)|, |β(b)| ≤ 1`:
`|(q^A q^B)⁻¹ ∑_{a ∈ ℳ_A} ∑_{b ∈ ℳ_B} α(a) β(b) μ_K(a b + h)| ≤ C * (q^(-(1/2 - ε) B) + (B + log(A + B)) / (A + B))`. -/
theorem thm_general_typeII_mu_uniform_Fq {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B : ℕ), 1 ≤ A → 1 ≤ B →
      ∀ (h : K[X]), h ≠ 0 → h.natDegree ≤ A + B + 1 →
      ∀ (α β : K[X] → ℝ), (∀ a, |α a| ≤ 1) → (∀ b, |β b| ≤ 1) →
      letI : Fintype (MonicDegK K A) := fintypeMonicDegK K A
      letI : Fintype (MonicDegK K B) := fintypeMonicDegK K B
      |(1 / ((qK K : ℝ) ^ A * (qK K : ℝ) ^ B)) *
        ∑ a : MonicDegK K A, ∑ b : MonicDegK K B, α a.1 * β b.1 * (muK (a.1 * b.1 + h) : ℝ)| ≤
        C * ((qK K : ℝ) ^ (-(1 / 2 - ε) * (B : ℝ)) +
          ((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / ((A + B : ℕ) : ℝ)) := by
  obtain ⟨A₀, _hA0, C_off, hCoff, hoff_mu⟩ := abs_offdiag_general_mu_corr_le (K := K)
  exact general_typeII_avg_le_of_offdiag (K := K) muK abs_muK_le_one
    (A₀ := A₀) (c_BA := 1000) (by decide) hCoff
    (fun A B hA hB1 hBA b₁ b₂ h hb₁m hb₂m hb₁B hb₂B _hh0 hhd hnd1 hnd2 => by
      have hmul_eq : b₁ * b₂ * (b₁ * h + b₂ * h) = b₁ * b₂ * (b₁ + b₂) * h := by ring
      exact hoff_mu A B hA hB1 hBA b₁ b₂ h h hb₁m hb₂m (by omega) (by omega)
        (by omega) (by omega)
        (fun U hU => hnd1 U (by rwa [← hmul_eq]))
        (fun V hV => hnd2 V (by rwa [← hmul_eq])))
    hε

/-- **Patched Theorem 5B-1, Statement 2 (Zero-Weil-RH General Bilinear Type II Liouville Cancellation over `K = 𝔽_{2^r}`)**:
for every `ε > 0`, there exists `C > 0` (depending only on `K` and `ε`) such that uniformly over ALL
`A, B ≥ 1`, ALL nonzero `h ∈ K[X]` with `deg h ≤ A + B + 1` (covering both fixed `h ≠ 0` and
arbitrary moving `N ∈ ℳ_{A+B}(K)` or `ℳ_{A+B+1}(K)`), and ALL `1`-bounded real weights `|α(a)|, |β(b)| ≤ 1`:
`|(q^A q^B)⁻¹ ∑_{a ∈ ℳ_A} ∑_{b ∈ ℳ_B} α(a) β(b) λ_K(a b + h)| ≤ C * (q^(-(1/2 - ε) B) + (B + log(A + B)) / (A + B))`. -/
theorem thm_general_typeII_lambda_uniform_Fq {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B : ℕ), 1 ≤ A → 1 ≤ B →
      ∀ (h : K[X]), h ≠ 0 → h.natDegree ≤ A + B + 1 →
      ∀ (α β : K[X] → ℝ), (∀ a, |α a| ≤ 1) → (∀ b, |β b| ≤ 1) →
      letI : Fintype (MonicDegK K A) := fintypeMonicDegK K A
      letI : Fintype (MonicDegK K B) := fintypeMonicDegK K B
      |(1 / ((qK K : ℝ) ^ A * (qK K : ℝ) ^ B)) *
        ∑ a : MonicDegK K A, ∑ b : MonicDegK K B, α a.1 * β b.1 * (lambdaK (a.1 * b.1 + h) : ℝ)| ≤
        C * ((qK K : ℝ) ^ (-(1 / 2 - ε) * (B : ℝ)) +
          ((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / ((A + B : ℕ) : ℝ)) := by
  obtain ⟨A₀, _hA0, C_off, hCoff, hoff_lam⟩ := abs_offdiag_general_lambda_corr_le (K := K)
  have hlam_bdd : ∀ p : K[X], |lambdaK p| ≤ 1 := fun p => by
    unfold lambdaK; split_ifs <;> simp
  exact general_typeII_avg_le_of_offdiag (K := K) lambdaK hlam_bdd
    (A₀ := A₀) (c_BA := 2000) (by decide) hCoff hoff_lam hε

/-- Explicit moving-`N ∈ ℳ_n(K)` corollary of `thm_general_typeII_mu_uniform_Fq` (`n = A + B`). -/
theorem cor_general_typeII_mu_movingN_Fq {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n B : ℕ), 2 ≤ n → 1 ≤ B → B < n →
      ∀ (N : MonicDegK K n) (α β : K[X] → ℝ), (∀ a, |α a| ≤ 1) → (∀ b, |β b| ≤ 1) →
      letI : Fintype (MonicDegK K (n - B)) := fintypeMonicDegK K (n - B)
      letI : Fintype (MonicDegK K B) := fintypeMonicDegK K B
      |(1 / ((qK K : ℝ) ^ (n - B) * (qK K : ℝ) ^ B)) *
        ∑ a : MonicDegK K (n - B), ∑ b : MonicDegK K B, α a.1 * β b.1 * (muK (a.1 * b.1 + N.1) : ℝ)| ≤
        C * ((qK K : ℝ) ^ (-(1 / 2 - ε) * (B : ℝ)) + ((B : ℝ) + Real.log (n : ℝ)) / (n : ℝ)) := by
  obtain ⟨C, hC, hthm⟩ := thm_general_typeII_mu_uniform_Fq (K := K) hε
  refine ⟨C, hC, fun n B _hn2 hB1 hBn N α β hα hβ => ?_⟩
  have hsum : n - B + B = n := Nat.sub_add_cancel hBn.le
  have h1 := hthm (n - B) B (by omega) hB1 N.1 N.2.1.ne_zero (by rw [N.2.2]; omega) α β hα hβ
  simpa [hsum] using h1

/-- Explicit moving-`N ∈ ℳ_n(K)` corollary of `thm_general_typeII_lambda_uniform_Fq` (`n = A + B`). -/
theorem cor_general_typeII_lambda_movingN_Fq {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n B : ℕ), 2 ≤ n → 1 ≤ B → B < n →
      ∀ (N : MonicDegK K n) (α β : K[X] → ℝ), (∀ a, |α a| ≤ 1) → (∀ b, |β b| ≤ 1) →
      letI : Fintype (MonicDegK K (n - B)) := fintypeMonicDegK K (n - B)
      letI : Fintype (MonicDegK K B) := fintypeMonicDegK K B
      |(1 / ((qK K : ℝ) ^ (n - B) * (qK K : ℝ) ^ B)) *
        ∑ a : MonicDegK K (n - B), ∑ b : MonicDegK K B, α a.1 * β b.1 * (lambdaK (a.1 * b.1 + N.1) : ℝ)| ≤
        C * ((qK K : ℝ) ^ (-(1 / 2 - ε) * (B : ℝ)) + ((B : ℝ) + Real.log (n : ℝ)) / (n : ℝ)) := by
  obtain ⟨C, hC, hthm⟩ := thm_general_typeII_lambda_uniform_Fq (K := K) hε
  refine ⟨C, hC, fun n B _hn2 hB1 hBn N α β hα hβ => ?_⟩
  have hsum : n - B + B = n := Nat.sub_add_cancel hBn.le
  have h1 := hthm (n - B) B (by omega) hB1 N.1 N.2.1.ne_zero (by rw [N.2.2]; omega) α β hα hβ
  simpa [hsum] using h1

end GeneralChar2Field

/-! ## Explicit Fixed-`q = 2` (`K = ZMod 2`) Main Theorems -/

/-- **Patched Theorem 5B-1, Statement 1 over `𝔽₂[X]` (`q = 2` fixed, unconditional, zero Weil RH)**:
uniform general bilinear Type II Möbius cancellation on ALL sublinear `ω(1) ≤ B = o(A + B)`
for arbitrary `1`-bounded weights `α, β` and arbitrary nonzero `h` with `deg h ≤ A + B + 1`. -/
theorem thm_general_typeII_mu_uniform_F2 {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B : ℕ), 1 ≤ A → 1 ≤ B →
      ∀ (h : (ZMod 2)[X]), h ≠ 0 → h.natDegree ≤ A + B + 1 →
      ∀ (α β : (ZMod 2)[X] → ℝ), (∀ a, |α a| ≤ 1) → (∀ b, |β b| ≤ 1) →
      letI : Fintype (MonicDegK (ZMod 2) A) := fintypeMonicDegK (ZMod 2) A
      letI : Fintype (MonicDegK (ZMod 2) B) := fintypeMonicDegK (ZMod 2) B
      |(1 / ((2 : ℝ) ^ A * (2 : ℝ) ^ B)) *
        ∑ a : MonicDegK (ZMod 2) A, ∑ b : MonicDegK (ZMod 2) B, α a.1 * β b.1 * (muK (a.1 * b.1 + h) : ℝ)| ≤
        C * ((2 : ℝ) ^ (-(1 / 2 - ε) * (B : ℝ)) +
          ((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / ((A + B : ℕ) : ℝ)) := by
  have hq2 : (qK (ZMod 2) : ℝ) = 2 := by unfold qK; norm_num
  simpa [hq2] using thm_general_typeII_mu_uniform_Fq (K := ZMod 2) hε

/-- **Patched Theorem 5B-1, Statement 2 over `𝔽₂[X]` (`q = 2` fixed, unconditional, zero Weil RH)**:
uniform general bilinear Type II Liouville cancellation on ALL sublinear `ω(1) ≤ B = o(A + B)`
for arbitrary `1`-bounded weights `α, β` and arbitrary nonzero `h` with `deg h ≤ A + B + 1`. -/
theorem thm_general_typeII_lambda_uniform_F2 {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A B : ℕ), 1 ≤ A → 1 ≤ B →
      ∀ (h : (ZMod 2)[X]), h ≠ 0 → h.natDegree ≤ A + B + 1 →
      ∀ (α β : (ZMod 2)[X] → ℝ), (∀ a, |α a| ≤ 1) → (∀ b, |β b| ≤ 1) →
      letI : Fintype (MonicDegK (ZMod 2) A) := fintypeMonicDegK (ZMod 2) A
      letI : Fintype (MonicDegK (ZMod 2) B) := fintypeMonicDegK (ZMod 2) B
      |(1 / ((2 : ℝ) ^ A * (2 : ℝ) ^ B)) *
        ∑ a : MonicDegK (ZMod 2) A, ∑ b : MonicDegK (ZMod 2) B, α a.1 * β b.1 * (lambdaK (a.1 * b.1 + h) : ℝ)| ≤
        C * ((2 : ℝ) ^ (-(1 / 2 - ε) * (B : ℝ)) +
          ((B : ℝ) + Real.log ((A + B : ℕ) : ℝ)) / ((A + B : ℕ) : ℝ)) := by
  have hq2 : (qK (ZMod 2) : ℝ) = 2 := by unfold qK; norm_num
  simpa [hq2] using thm_general_typeII_lambda_uniform_Fq (K := ZMod 2) hε

end SuperPolyChar2.Part36b
