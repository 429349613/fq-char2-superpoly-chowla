import SuperPolyChar2.Part59Product
import SuperPolyChar2.Part59Tail

/-!
# Part 59: a two-input reduction for large finite fields of characteristic two

The progression estimate and the relative sign profiles are explicit
hypotheses. In particular this module makes no claim of unconditional
prime pairs over the binary field.
-/
namespace SuperPolyChar2.Part59

open Polynomial Filter Char2Chowla.Part27a1
open scoped Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- The signed endpoint term at the sharp divisor cutoff is included.
The bound holds with a fixed series for all sufficiently large degrees. -/
theorem finite_main_tail {h : K[X]} (h0 : h ≠ 0) (hd : h.natDegree ≤ 2)
    (hq : 16384 ≤ qK K) :
    ∀ᶠ n : ℕ in atTop,
      |progressionMain h (18*n/25) - shortSeries h| ≤
      ((qK K:ℝ)^(-(1:ℝ)/4000))^n := by
  have hp : (16384:ℝ) ≤ qK K := by exact_mod_cast hq
  have hr : (qK K:ℝ)^(-(1:ℝ)/4) ≤ 1/2 :=
    (shortRatio_le (by linarith : (4096:ℝ) ≤ qK K)).trans (by norm_num)
  filter_upwards [tail_saving hp] with n hn
  change |shortMain h (18*n/25) - shortSeries h| ≤ _
  rw [shortMain_formula, shortSeries]
  exact (series_truncation (by positivity) hr (shortKernel_cum_q_bound h0 hd (by omega)) _).trans hn

variable [CharP K 2]

/-- The quantitative ordered count, conditional on the two explicit inputs.
The constant is the positive series of cumulative divisor coefficients. -/
theorem ordered_count_of_inputs {h : K[X]} (h0 : h ≠ 0) (hd : h.natDegree ≤ 2)
    (hq : 16384 ≤ qK K) (ap : ProgressionBound h) (profiles : SignProfiles h) :
    ∀ᶠ n : ℕ in atTop,
      |(n:ℝ)^2 * (primePairs h n).card - (qK K:ℝ)^n * shortSeries h| ≤
        4 * (qK K:ℝ)^(((1:ℝ) - 1/4000) * n) := by
  have hp : (0:ℝ) < qK K := by exact_mod_cast (show 0 < qK K by omega)
  filter_upwards [ordered_count_vs_truncation h0 hd hq ap profiles,
    finite_main_tail h0 hd hq] with n h₁ h₂
  apply (abs_sub_le _ ((qK K:ℝ)^n * progressionMain h (18*n/25)) _).trans
  rw [← mul_sub, abs_mul, abs_of_pos (pow_pos hp n)]
  apply (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (pow_pos hp n).le)).trans_eq
  have e : (qK K:ℝ)^n * ((qK K:ℝ)^(-(1:ℝ)/4000))^n =
      (qK K:ℝ)^(((1:ℝ) - 1/4000)*n) := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast _ n, ← Real.rpow_add hp]
    congr 1
    ring
  rw [e]
  ring


/-- Under the two local inputs, the limit is the same positive number
as for the elementary normalized divisor main term. -/
theorem positive_limit_of_inputs {h : K[X]} (h0 : h ≠ 0) (hd : h.natDegree ≤ 2)
    (hq : 16384 ≤ qK K) (ap : ProgressionBound h) (profiles : SignProfiles h) :
    ∃ S : ℝ, 0 < S ∧ Tendsto (progressionMain h) atTop (𝓝 S) ∧
      Tendsto (fun n : ℕ => unitCorrelation h n / (qK K:ℝ)^n) atTop (𝓝 S) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^2 * (primePairs h n).card / (qK K:ℝ)^n)
        atTop (𝓝 S) := by
  obtain ⟨S, hS, hm⟩ := shortMain_tendsto_pos h0 hd (by omega)
  have hmain : Tendsto (progressionMain h) atTop (𝓝 S) := hm
  have hcorr := correlation_of_limit hd hq ap profiles hmain
  exact ⟨S,hS,hmain,hcorr,primePairs_tendsto h0 hcorr⟩

/-- Quantitative count with the limiting constant identified by the actual
prime factors. The progression and profile estimates are explicit inputs. -/
theorem euler_product_count_of_inputs {h : K[X]} (h0 : h ≠ 0) (hd : h.natDegree ≤ 2)
    (hq : 16384 ≤ qK K) (ap : ProgressionBound h) (profiles : SignProfiles h) :
    ∃ S : ℝ, 1/2 ≤ S ∧ Tendsto (singularPrefix h) atTop (𝓝 S) ∧
      ∀ᶠ n : ℕ in atTop,
        |(n:ℝ)^2 * (primePairs h n).card - (qK K:ℝ)^n * S| ≤
          4 * (qK K:ℝ)^(((1:ℝ) - 1/4000) * n) :=
  ⟨shortSeries h, shortSeries_lower h0 hd (by omega), singularPrefix_tendsto h0 hd (by omega),
    ordered_count_of_inputs h0 hd hq ap profiles⟩

/-- The fixed quadratic shift over a field of size at least 2^14.
Both external hypotheses refer to explicitly defined finite sums. -/
theorem quadratic_shift_of_inputs (hq : 16384 ≤ qK K)
    (ap : ProgressionBound (X^2 + X : K[X]))
    (profiles : SignProfiles (X^2 + X : K[X])) :
    ∀ᶠ n : ℕ in atTop, ∃ P : K[X], P.Monic ∧ P.natDegree = n ∧
      Irreducible P ∧ Irreducible (P + (X^2 + X)) := by
  have hd : (X^2 + X : K[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
  have h0 : (X^2 + X : K[X]) ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hd
    omega
  obtain ⟨_, hS, _, hc, _⟩ := positive_limit_of_inputs h0 hd.le hq ap profiles
  exact primePairs_eventually h0 hS hc

end
end SuperPolyChar2.Part59
