import SuperPolyChar2.Part62ScreenCells

/-!
# From the four fixed sieve moduli to the off-diagonal estimate

The count of all four supports is paid for after applying the estimate to
the combined difference. It does not enter the separate diagonal bound.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter UniqueFactorizationMonoid
open Part46a Part46f Part46h1 Part36b1b Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section


private theorem screen_coeff_abs (p : ScreenPair) : |screenCoeff p| = 1 := by
  simp [screenCoeff, screenSign, abs_mul]

/-- The two ordered pairs of sieve supports have room in the exponent
between the fixed cell estimate and the off-diagonal target. -/
theorem screen_pay {n : ℕ} (hr : RangeData n) (N : ℕ) :
    ((screenPairs n).card:ℝ)^2 * ((2:ℝ)^N / (2:ℝ)^(n/1000)) ≤
      (2:ℝ)^N / (2:ℝ)^(n/2000) := by
  have h4 : ((screenPairs n).card:ℝ)^2 ≤ ((2:ℝ)^(n/100000+1))^4 := by
    rw [screenPairs, card_product, Nat.cast_mul, ← sq, ← pow_mul]
    exact pow_le_pow_left₀ (by positivity) (screen_supports_card hr) 4
  apply (mul_le_mul_of_nonneg_right h4 (by positivity :
    0 ≤ (2:ℝ)^N / (2:ℝ)^(n/1000))).trans
  rw [← pow_mul, ← mul_div_assoc, ← pow_add, div_le_div_iff₀ (by positivity) (by positivity),
    ← pow_add, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have := hr.big
  omega

/-- Given the uniform bound at fixed short moduli, the two truncated
contrasts satisfy the mixed moment bound for distinct prime multipliers. -/
theorem cross_of_fixed (hf : FixedCells) : CrossBound := by
  filter_upwards [hf, range_data] with n hx hr
  intro m hm d hlo hhi D hD E hE hne
  have hcell := hx m hm d hlo hhi D hD E hE hne
  rw [screen_cross_identity hr hm]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _p ∈ screenPairs n, ∑ _q ∈ screenPairs n,
        (2:ℝ)^(n-d) / (2:ℝ)^(n/1000) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hu,hv⟩ := mem_product.mp hp
      obtain ⟨um,ud⟩ := screen_mod_spec hr hu
      obtain ⟨vm,vd⟩ := screen_mod_spec hr hv
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro q hq
      obtain ⟨hu',hv'⟩ := mem_product.mp hq
      obtain ⟨rm,rd⟩ := screen_mod_spec hr hu'
      obtain ⟨sm,sd⟩ := screen_mod_spec hr hv'
      rw [abs_mul, abs_mul, screen_coeff_abs, screen_coeff_abs, one_mul, one_mul]
      exact hcell _ _ _ _ um ud vm vd rm rd sm sd
    _ ≤ _ := by
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← sq]
      exact screen_pay hr (n-d)

end
end SuperPolyChar2.Part62
