import SuperPolyChar2.Part36b1bRarePairsAndDivisors

/-!
# Divisor growth and the two square-coordinate counts

The critical polynomial need not be monic. Normalization preserves exactly
its monic divisors, including the case of a nonzero constant.
-/

namespace SuperPolyChar2.Part61

open Polynomial Filter Part36b1b Char2Chowla.Part27a1
open scoped Classical
noncomputable section

/-- Uniform divisor bound for all nonzero polynomials in the degree range.
Half of the exponent absorbs the field-dependent constant. -/
theorem tau_small (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∀ᶠ n : ℕ in atTop, ∀ J : K[X], J ≠ 0 → J.natDegree ≤ 5*n →
      ((monicDivisorsK J).card : ℝ) ≤ (qK K : ℝ)^((n:ℝ)/240000) := by
  have hq : (1:ℝ) < qK K := by exact_mod_cast (Fintype.one_lt_card (α := K))
  have hp : (0:ℝ) < qK K := zero_lt_one.trans hq
  obtain ⟨A, _, hA⟩ := tauK_le_const_mul_rpow (K := K) (ε := 1/2400000) (by norm_num)
  have hb : 1 < (qK K : ℝ)^((1:ℝ)/480000) := Real.one_lt_rpow hq (by norm_num)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hb).eventually_ge_atTop A] with n hn
  intro J hJ hd
  have hm := Polynomial.monic_normalize hJ
  have he : monicDivisorsK (normalize J) = monicDivisorsK J := by
    ext D
    rw [mem_monicDivisorsK hm.ne_zero, mem_monicDivisorsK hJ, dvd_normalize_iff]
  have h := hA (normalize J) hm
  rw [he, natDegree_normalize] at h
  apply h.trans
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  have hdeg : (J.natDegree : ℝ) ≤ 5*(n:ℝ) := by exact_mod_cast hd
  linarith only [hdeg]

/-- The zero derivative and the nonzero derivative cases together.
Both integer halves and the strict integer cutoff are retained. -/
theorem box_square_budget {q : ℝ} {n N : ℕ} (hq : 1 < q) (hn : 20000 ≤ n)
    (hN : n ≤ 6*N) :
    q^((N+1)/2) + q^(N/2) * (q^((n:ℝ)/240000) * q^((N+1)/2-(n/60000+1))) ≤
      2 * q^N * (q^(-(1:ℝ)/80000))^n := by
  have hp : 0 < q := zero_lt_one.trans hq
  have ht : q^N * (q^(-(1:ℝ)/80000))^n = q^((N:ℝ)-(n:ℝ)/80000) := by
    rw [← Real.rpow_natCast q N, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    congr 1
    ring
  rw [mul_assoc (2:ℝ), ht, two_mul]
  apply add_le_add
  · rw [← Real.rpow_natCast q ((N+1)/2)]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    have h1 : 80000 * (((N+1)/2 : ℕ) : ℝ) + n ≤ 80000 * (N:ℝ) := by
      exact_mod_cast (show 80000 * ((N+1)/2) + n ≤ 80000 * N by omega)
    linarith only [h1]
  · rw [← Real.rpow_natCast q (N/2), ← Real.rpow_natCast q ((N+1)/2-(n/60000+1)),
      ← Real.rpow_add hp, ← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    have h2 : 60000 * ((N/2 : ℕ) : ℝ) + 60000 * (((N+1)/2-(n/60000+1) : ℕ) : ℝ)
        + n ≤ 60000 * (N:ℝ) := by
      exact_mod_cast (show 60000*(N/2) + 60000*((N+1)/2-(n/60000+1)) + n ≤ 60000*N by omega)
    linarith only [h2]

end
end SuperPolyChar2.Part61
