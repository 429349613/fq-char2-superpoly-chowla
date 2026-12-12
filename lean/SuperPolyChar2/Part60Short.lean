import SuperPolyChar2.Part59Progressions
import SuperPolyChar2.Part60Exponent

/-!
# The short-divisor range for marked divisors

Only reduced squarefree classes require a progression estimate. The same
finite summation lemma applies to both cutoffs.
-/

namespace SuperPolyChar2.Part60

open Polynomial Finset Filter Char2Chowla.Part27a1 Part46f Part47e Part59
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K]

/-- Single-modulus von Mangoldt estimate including the unit restriction at h. -/
def LambdaProgressions (h : K[X]) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
    ∀ j : ℕ, 1 ≤ j → j ≤ 7 * n / 10 → ∀ C ∈ monics K j,
      Squarefree C → IsCoprime h C →
        |unitProgression h C n - (qK K : ℝ)^n / (residueUnitCount C : ℝ)| ≤
          A * (qK K : ℝ)^((n : ℝ) - j) * (78 : ℝ)^(n - j) *
            (qK K : ℝ)^(-((n - j : ℕ) : ℝ) / 2)

/-- Summed normalized error for all degrees through the sharp cutoff. -/
theorem short_error {h : K[X]} (hq : 8192 ≤ qK K) (hp : LambdaProgressions h) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      |shortContribution h n (7 * n / 10) / (qK K : ℝ)^n - progressionMain h (7 * n / 10)| ≤
        A * ((n : ℝ)^2 * ((qK K : ℝ)^(-(3 : ℝ) / 10000))^n) := by
  have hqr : (8192 : ℝ) ≤ qK K := by exact_mod_cast hq
  obtain ⟨A, hA, hb⟩ := hp
  refine ⟨2 * A, by positivity, ?_⟩
  filter_upwards [hb, eventually_ge_atTop 1] with n hn hn1
  refine shortContribution_error_of_pointwise hn1 (by omega) hA (by positivity) ?_
  intro j hj hj' C hC hs hc
  have he := hn j hj hj' C hC hs hc
  rw [← Nat.cast_sub (by omega : j ≤ n), Real.rpow_natCast, mul_assoc] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (ap_saving hqr (m := n - j) (by omega))
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)

end SuperPolyChar2.Part60
