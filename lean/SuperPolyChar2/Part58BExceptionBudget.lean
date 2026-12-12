import SuperPolyChar2.Part58Euler

/-! # From block exponents to an absolute weighted exception budget -/
namespace SuperPolyChar2.Part58BExceptions
open Filter Finset
open scoped Topology
noncomputable section

def blockMass (N : ℕ → ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), (i:ℝ)*(j:ℝ)*N n i j

/-- A fixed saving at each degree block pays for both degree sums and
both complementary degree weights. This lemma makes no arithmetic claim
about which raw or completed exceptional counts satisfy its premise. -/
theorem weighted_exception_budget {N : ℕ → ℕ → ℕ → ℝ} {C ρ : ℝ}
    (r0 : 0 ≤ ρ) (r1 : ρ < 1) (A : ℕ)
    (nn : ∀ n i j, 0 ≤ N n i j)
    (row : ∀ᶠ n : ℕ in atTop, ∀ i ≤ n, ∀ j ≤ n,
      N n i j / (2:ℝ)^n ≤ C*((n:ℝ)+1)^A*ρ^n) :
    Tendsto (fun n : ℕ => blockMass N n / (2:ℝ)^n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => C*((n:ℝ)+1)^(A+4)*ρ^n) atTop (𝓝 0) := by
    have hh := (tendsto_pow_const_mul_const_pow_of_lt_one (A+4) r0 r1).comp
      (tendsto_add_atTop_nat 1)
    have hh' := hh.const_mul C
    rw [mul_zero] at hh'
    have H := hh'.const_mul (ρ⁻¹)
    by_cases hr : ρ = 0
    · exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)).congr'
        (by filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn; simp [hr,zero_pow hn.ne'])
    · rw [mul_zero] at H
      convert H using 1
      ext n
      dsimp
      rw [Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
      simp only [pow_succ,mul_assoc]
  refine squeeze_zero' (Eventually.of_forall (fun n => ?_)) ?_ hlim
  · unfold blockMass
    exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (nn n i j)) (by positivity)
  filter_upwards [row] with n hn
  unfold blockMass
  rw [sum_div]
  have bd (i : ℕ) (hi : i ∈ range (n+1)) : (i:ℝ) ≤ (n:ℝ)+1 := by
    exact_mod_cast (Nat.le_of_lt (mem_range.mp hi))
  calc
    _ ≤ ∑ _i ∈ range (n+1), ∑ _j ∈ range (n+1),
      ((n:ℝ)+1)^2*(C*((n:ℝ)+1)^A*ρ^n) := by
      apply sum_le_sum
      intro i hi
      rw [sum_div]
      apply sum_le_sum
      intro j hj
      rw [mul_div_assoc]
      refine mul_le_mul ?_ (hn i (by have := mem_range.mp hi; omega)
        j (by have := mem_range.mp hj; omega)) (by positivity [nn n i j]) (by positivity)
      rw [sq]
      exact mul_le_mul (bd i hi) (bd j hj) (by positivity) (by positivity)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,pow_add]; ring

end
end SuperPolyChar2.Part58BExceptions
#print axioms SuperPolyChar2.Part58BExceptions.weighted_exception_budget
