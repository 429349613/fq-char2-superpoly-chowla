import SuperPolyChar2.Part62Gap
import SuperPolyChar2.Part62Local
import SuperPolyChar2.Part62Outer
import SuperPolyChar2.Part62Rows
import SuperPolyChar2.Part62Trunc
import SuperPolyChar2.Part62Mid
import SuperPolyChar2.Part62MarkCenter
import SuperPolyChar2.Part62Screen

/-!
# Binary prime shifts below the scale of the prime density

The two means are over all monic irreducibles of exactly the specified
degree. The modulus and inverse-sum bounds used here are proved in this
library. No distribution hypothesis is needed.
-/

namespace SuperPolyChar2.Part62

open Filter Asymptotics Polynomial Char2Chowla.Part27a1 Part47h
open scoped Topology
noncomputable section

theorem screened_cross_bound : CrossBound :=
  cross_of_fixed fixed_cells

theorem rough_center_bound : CenterBound :=
  center_of_bounds third_bound bare_bound (marked_contrast screened_cross_bound)
    truncation_error

theorem balanced_prime_bound : PairBound :=
  pair_of_center third_bound rough_center_bound

theorem binary_prime_bound : PrimeBound :=
  prime_of_outer (outer_of_third third_bound) balanced_prime_bound

def signedRate (n : ℕ) : ℝ := (Real.log n)^15 / (n:ℝ)^2

theorem log_upper {n : ℕ} (hn : 2 ≤ n) :
    (lg n : ℝ) ≤ (2 / Real.log 2) * Real.log n := by
  have hp : 1 < n := hn
  have h : (2:ℝ)^(lg n) ≤ (n:ℝ)^2 := by
    have h' : 2^lg n ≤ n^2 := (lg_bound hp).trans (by rw [pow_two]; gcongr)
    exact_mod_cast h'
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Real.log_pow] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
  simpa using hh

/-- A common implied constant for both signs at the fixed shift. -/
theorem binary_signed_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ f : Pol → ℤ, SignFn f →
      |primeMean f shift n| ≤ C * signedRate n := by
  obtain ⟨C,hC,H⟩ := binary_prime_bound
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C * (2 / Real.log 2)^15,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop 2] with n h hn
  intro f hf
  apply (h f hf).trans
  rw [signedRate,←mul_div_assoc,mul_assoc C,←mul_pow]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (log_upper hn) 15) hC)
    (by positivity)

/-- Both normalized averages with the original quadratic shift. -/
theorem mobius_liouville_binary_prime_shift :
    (primeMean muK (X^2+X : Pol) =O[atTop] signedRate) ∧
    (primeMean lambdaK (X^2+X : Pol) =O[atTop] signedRate) := by
  obtain ⟨C,hC,H⟩ := binary_signed_rate
  have both (f : Pol → ℤ) (hf : SignFn f) : primeMean f shift =O[atTop] signedRate := by
    apply IsBigO.of_bound C
    filter_upwards [H] with n h
    simp only [Real.norm_eq_abs]
    exact (h f hf).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC)
  exact ⟨both _ (Or.inl rfl),both _ (Or.inr rfl)⟩

private theorem scaled_rate_zero :
    Tendsto (fun n : ℕ => (n:ℝ)*signedRate n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop ((15:ℕ):ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  have t := h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n from hn)
  simp only [Function.comp_apply,Real.rpow_one,Real.rpow_natCast,signedRate]
  field_simp

/-- An error smaller than the prime density, expressed without big-O notation. -/
theorem binary_signed_below_prime_scale :
    Tendsto (fun n : ℕ => (n:ℝ) *
      (|primeMean muK (X^2+X : Pol) n| + |primeMean lambdaK (X^2+X : Pol) n|))
      atTop (𝓝 0) := by
  obtain ⟨C,_,H⟩ := binary_signed_rate
  have ht := scaled_rate_zero.const_mul (C+C)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ ht
  filter_upwards [H] with n h
  change (n:ℝ) * (|primeMean muK shift n| + |primeMean lambdaK shift n|) ≤ _
  apply (mul_le_mul_of_nonneg_left (add_le_add (h muK (Or.inl rfl))
    (h lambdaK (Or.inr rfl))) (Nat.cast_nonneg n : (0:ℝ) ≤ n)).trans
  exact le_of_eq (by ring)

end
end SuperPolyChar2.Part62
