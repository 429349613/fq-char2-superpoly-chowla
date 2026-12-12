import SuperPolyChar2.Part59Rows
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Summing the long-divisor range

Rows with large repeated factors are paid for by a direct square-divisor
count. The remaining rows use only the explicitly stated sign profiles.
-/

namespace SuperPolyChar2.Part59

open Polynomial Finset Filter Part46f Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

private theorem multiplier_budget {q : ℝ} {n k b L : ℕ} (hq : 1 ≤ q)
    (hn : k+b+L = n) :
    q^(k+b) * (2 * (n:ℝ)^2 * (((L:ℝ)+1) * q^((L:ℝ)+1-3*(n:ℝ)/10000))) +
    (((k+1:ℕ):ℝ) * ((b+1:ℕ):ℝ) * q^((k:ℝ)+b-(n:ℝ)/3000)) *
        (2 * (n:ℝ)^2 * q^L) ≤
      4 * ((n:ℝ)+1)^4 * q^((n:ℝ)+1-3*(n:ℝ)/10000) := by
  have hp : 0 < q := by linarith
  have hn' : (k:ℝ) + (b:ℝ) + (L:ℝ) = (n:ℝ) := by exact_mod_cast hn
  have a : (k:ℝ)+1 ≤ n+1 := by linarith [Nat.cast_nonneg (α:=ℝ) b, Nat.cast_nonneg (α:=ℝ) L]
  have b' : (b:ℝ)+1 ≤ n+1 := by linarith [Nat.cast_nonneg (α:=ℝ) k, Nat.cast_nonneg (α:=ℝ) L]
  have c : (L:ℝ)+1 ≤ n+1 := by linarith [Nat.cast_nonneg (α:=ℝ) k, Nat.cast_nonneg (α:=ℝ) b]
  have d : (n:ℝ) ≤ n+1 := by linarith
  have e : (1:ℝ) ≤ n+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  let U := q^((n:ℝ)+1-3*(n:ℝ)/10000)
  have pow1 : q^(k+b) * q^((L:ℝ)+1-3*(n:ℝ)/10000) = U := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hp, Nat.cast_add]
    unfold U
    congr 1
    linarith
  have pow2 : q^((k:ℝ)+b-(n:ℝ)/3000) * q^L ≤ U := by
    rw [← Real.rpow_natCast q L, ← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hq
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have u0 : 0 ≤ U := Real.rpow_nonneg hp.le _
  have pm : (L:ℝ)+1 ≤ ((n:ℝ)+1)^2 := c.trans (by rw [sq]; exact le_mul_of_one_le_right (by positivity) e)
  have pn : ((k+1:ℕ):ℝ) * ((b+1:ℕ):ℝ) ≤ ((n:ℝ)+1)^2 := by
    rw [sq, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul a b' (by positivity) (by positivity)
  calc
    _ = 2 * (n:ℝ)^2 * (((L:ℝ)+1) * (q^(k+b) * q^((L:ℝ)+1-3*(n:ℝ)/10000)) +
         ((k+1:ℕ):ℝ) * ((b+1:ℕ):ℝ) * (q^((k:ℝ)+b-(n:ℝ)/3000) * q^L)) := by ring
    _ ≤ 2 * ((n:ℝ)+1)^2 * ((((n:ℝ)+1)^2 * U) + (((n:ℝ)+1)^2 * U)) := by
      rw [pow1]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d _) (by norm_num))
        (add_le_add (mul_le_mul_of_nonneg_right pm u0)
         (mul_le_mul pn pow2 (by positivity) (by positivity))) (by positivity) (by positivity)
    _ = _ := by unfold U; ring

/-- Joint multiplier estimate for any row weight satisfying the two
bounds. Only the incidence count is used for the exceptional set. -/
theorem sum_multiplier_rows {n k b L : ℕ} (hn : k+b+L=n) (f : K[X] → K[X] → ℝ)
    (triv : ∀ Q ∈ monics K k, ∀ B ∈ monics K b,
      |f Q B| ≤ 2 * (n:ℝ)^2 * (qK K:ℝ)^L)
    (good : ∀ Q ∈ monics K k, ∀ B ∈ monics K b, 1000 * (rho Q + rho B) ≤ n →
      |f Q B| ≤ 2 * (n:ℝ)^2 * (((L:ℝ)+1) * (qK K:ℝ)^((L:ℝ)+1-3*(n:ℝ)/10000))) :
    |∑ Q ∈ monics K k, ∑ B ∈ monics K b, f Q B| ≤
      4 * ((n:ℝ)+1)^4 * (qK K:ℝ)^((n:ℝ)+1-3*(n:ℝ)/10000) := by
  let T := (monics K k) ×ˢ (monics K b)
  let W : K[X] × K[X] → ℝ := fun p => f p.1 p.2
  let U := 2 * (n:ℝ)^2 * (qK K:ℝ)^L
  let V := 2 * (n:ℝ)^2 * (((L:ℝ) + 1) *
      (qK K:ℝ) ^ ((L:ℝ) + 1 - 3 * (n:ℝ) / 10000))
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have split_budget (p : K[X] × K[X]) (hp : p ∈ T) :
      |W p| ≤ V + if n < 1000 * (rho p.1 + rho p.2) then U else 0 := by
    obtain ⟨hQ, hB⟩ := mem_product.mp hp
    split
    · exact (triv _ hQ _ hB).trans (le_add_of_nonneg_left hV)
    · rename_i hr
      rw [add_zero]
      exact good _ hQ _ hB (le_of_not_gt hr)
  have hc : (T.card:ℝ) = (qK K:ℝ)^(k+b) := by
    simp only [T, card_product, monics_size, Nat.cast_mul, Nat.cast_pow, pow_add]
  have hs : (∑ Q ∈ monics K k, ∑ B ∈ monics K b, f Q B) = ∑ p ∈ T, W p := by
    unfold T W
    rw [sum_product]
  rw [hs]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum split_budget).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hc]
  have hq' : (1:ℝ) ≤ qK K := by exact_mod_cast (Fintype.card_pos : 1 ≤ qK K)
  refine (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (badMultipliers_card K n k b) hU)).trans ?_
  exact multiplier_budget hq' hn

/-- The estimate is uniform in each admissible pair of degrees. -/
theorem degreeBlock_le {h : K[X]} {n j k : ℕ}
    (d : LongDegrees n j k) (hh : h.natDegree ≤ 2) (hq : 16384 ≤ qK K)
    (profiles : SignProfiles h) :
    |degreeBlock h n j k| ≤
      4 * ((n:ℝ)+1)^4 * (qK K:ℝ)^((n:ℝ)+1-3*(n:ℝ)/10000) := by
  have hj := d.upper
  have hkj := d.free.1
  exact sum_multiplier_rows (show k + (n-j) + (j-k) = n by omega) (relativeRow h n j k)
    (fun _ hQ _ hB => relativeRow_trivial d hh hQ hB)
    (fun _ hQ _ hB => relativeRow_bound d hh hq profiles hQ hB)

/-- Explicit estimate for the entire long range, including the middle degree
when n is even. -/
theorem longContribution_le {h : K[X]} {n : ℕ} (hn : 41 ≤ n)
    (hh : h.natDegree ≤ 2) (hq : 16384 ≤ qK K) (profiles : SignProfiles h) :
    |longContribution h n (18*n/25)| ≤
      4 * ((n:ℝ)+1)^6 * (qK K:ℝ)^((n:ℝ)+1-3*(n:ℝ)/10000) := by
  let V := 4 * ((n:ℝ)+1)^4 * (qK K:ℝ)^((n:ℝ)+1-3*(n:ℝ)/10000)
  have hV : 0 ≤ V := by unfold V; positivity
  have r1 : (↑(n - 18*n/25 : ℕ) : ℝ) ≤ (n:ℝ)+1 := by
    exact_mod_cast (show n - 18*n/25 ≤ n+1 by omega)
  have r2 : (↑(n/2 + 1 : ℕ) : ℝ) ≤ (n:ℝ)+1 := by
    exact_mod_cast (show n/2 + 1 ≤ n+1 by omega)
  unfold longContribution
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _j ∈ Ioc (18*n/25) n, ∑ _k ∈ range (n/2+1), V := by
      apply sum_le_sum
      intro j hj
      obtain ⟨jl, ju⟩ := mem_Ioc.mp hj
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro k hk
      exact degreeBlock_le ⟨hn,jl,ju,Nat.le_of_lt_succ (mem_range.mp hk)⟩ hh hq profiles
    _ ≤ ((n:ℝ)+1)*(((n:ℝ)+1)*V) := by
      rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul r1 (mul_le_mul_of_nonneg_right r2 hV) (by positivity) (by positivity)
    _ = _ := by unfold V; ring

theorem normalized_long_le {h : K[X]} {n : ℕ} (hn : 41 ≤ n)
    (hh : h.natDegree ≤ 2) (hq : 16384 ≤ qK K) (profiles : SignProfiles h) :
    |longContribution h n (18*n/25) / (qK K:ℝ)^n| ≤
      (256 * (qK K:ℝ)) * ((n:ℝ)^6 * ((qK K:ℝ)^(-(3:ℝ)/10000))^n) := by
  have hq0 : (0:ℝ) < qK K := by exact_mod_cast (show 0 < qK K by omega)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (qK K:ℝ)^n), div_le_iff₀ (by positivity)]
  apply (longContribution_le hn hh hq profiles).trans
  calc
    _ ≤ 4 * (2 * (n:ℝ))^6 * (qK K:ℝ)^((n:ℝ)+1-3*(n:ℝ)/10000) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 6)
          (by norm_num)) (by positivity)
    _ = _ := by
      rw [show (n:ℝ)+1-3*(n:ℝ)/10000 = (n:ℝ)+1 + (-(3:ℝ)/10000)*n by ring,
        Real.rpow_add hq0, Real.rpow_add hq0, Real.rpow_natCast, Real.rpow_one,
        Real.rpow_mul_natCast hq0.le]
      ring

/-- The multiplier sum is negligible after normalization. -/
theorem longContribution_tendsto {h : K[X]} (hh : h.natDegree ≤ 2)
    (hq : 16384 ≤ qK K) (profiles : SignProfiles h) :
    Tendsto (fun n : ℕ => longContribution h n (18*n/25) / (qK K:ℝ)^n)
      atTop (𝓝 0) := by
  have hq1 : (1:ℝ) < qK K := by exact_mod_cast (show 1 < qK K by omega)
  have hr : |(qK K:ℝ)^(-(3:ℝ)/10000)| < 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq1 (by norm_num)
  have hz := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 6 hr).const_mul (256 * (qK K:ℝ))
  rw [mul_zero] at hz
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [eventually_ge_atTop 41] with n hn
  rw [Real.norm_eq_abs]
  exact normalized_long_le hn hh hq profiles

end
end SuperPolyChar2.Part59
