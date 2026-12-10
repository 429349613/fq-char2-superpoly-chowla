import SuperPolyChar2.Part37dSemiprimeTransfer

/-! # Degree bandwidth and the normalized diagonal in semiprime estimates -/

namespace SuperPolyChar2.Part37

/-- The logarithm of the polynomial prefactor is required at the lower
bandwidth endpoint, when the claimed exponential rate has no slack. -/
theorem diagonal_le_exp_iff {a b q R : ℝ} {B : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) :
    a * b / q ^ B ≤ Real.exp (-R) ↔
      Real.log (a * b) + R ≤ (B : ℝ) * Real.log q := by
  rw [← Real.log_le_log_iff (div_pos (mul_pos ha hb) (pow_pos hq _)) (Real.exp_pos _),
      Real.log_exp, Real.log_div (mul_ne_zero ha.ne' hb.ne') (pow_ne_zero B hq.ne'),
      Real.log_pow]
  constructor <;> intro h <;> linarith

/-- A depth at least k log log a and base at most exp(-c log a/log log a)
give a power saving after paying the long-prime density a, precisely when
k c > 1. The estimate is stated with an arbitrary positive log scale L. -/
theorem density_times_power_le_of_bandwidth {a x c k L : ℝ} {d : ℕ}
    (ha : 1 ≤ a) (hx : 0 ≤ x) (hc : 0 ≤ c) (hL : 0 < L)
    (hd : k * L ≤ (d : ℝ)) (hbase : x ≤ Real.exp (-c * Real.log a / L)) :
    a * x ^ d ≤ Real.exp (- (k * c - 1) * Real.log a) := by
  have ha0 : 0 < a := by linarith
  have hlog : 0 ≤ Real.log a := Real.log_nonneg ha
  have hmul := mul_le_mul_of_nonneg_right hd (show 0 ≤ c * Real.log a / L by positivity)
  have hex : (d : ℝ) * (-c * Real.log a / L) ≤ -(k * c) * Real.log a := by
    have hcancel : k * L * (c * Real.log a / L) = k * c * Real.log a := by
      field_simp
    rw [hcancel] at hmul
    simpa only [neg_mul, neg_div, mul_neg] using neg_le_neg hmul
  calc
    a * x ^ d ≤ a * (Real.exp (-c * Real.log a / L)) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hbase d) ha0.le
    _ = Real.exp (Real.log a + (d : ℝ) * (-c * Real.log a / L)) := by
      rw [Real.exp_add, Real.exp_log ha0, Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- The first-order threshold c > log 2 leaves a positive power after
taking any slightly subcritical relative depth k < 1/log 2. -/
theorem exists_depth_coefficient {c : ℝ} (hc : Real.log 2 < c) :
    ∃ k : ℝ, 0 < k ∧ k < 1 / Real.log 2 ∧ 1 < k * c := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 < c := lt_trans hl hc
  have hinv : 1 / c < 1 / Real.log 2 := by
    rw [div_lt_div_iff₀ hc0 hl]
    simpa using hc
  obtain ⟨k,hk₁,hk₂⟩ := exists_between hinv
  exact ⟨k, lt_trans (by positivity) hk₁, hk₂, (div_lt_iff₀ hc0).mp hk₁⟩

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b1 Char2Chowla.Part27b2A Char2Chowla.Part27b2C
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance fintypePart37cBandwidth1 (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

/-- Apply the depth and bandwidth inequality to the actual normalized prime
sums. The off-diagonal hypothesis is explicit; the logarithmic lower
endpoint accounts for the entire prime-density prefactor. -/
theorem semiprime_avg_le_of_bandwidth {A B d : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (S : Finset K[X]) (hS : S ⊆ monicIrredFinsetK K B)
    (f : K[X] → K[X] → ℝ) (hf : ∀ a q, |f a q| ≤ 1)
    {x C c k L R : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C) (hc : 0 ≤ c) (hL : 0 < L)
    (hd : k * L ≤ (d : ℝ)) (hbase : x ≤ Real.exp (-c * Real.log (A : ℝ) / L))
    (hlower : Real.log ((A : ℝ) * (B : ℝ)) + R ≤ (B : ℝ) * Real.log (qK K : ℝ))
    (hoff : ∀ q ∈ S, ∀ v ∈ S, q ≠ v →
      |(∑ a : MonicDegK K A, f a.1 q * f a.1 v) / (qK K : ℝ)^A| ≤ C * x ^ d) :
    |(∑ p ∈ monicIrredFinsetK K A, ∑ q ∈ S, f p q) /
      ((Iq K A : ℝ) * (Iq K B : ℝ))| ≤
      Real.sqrt (4 * Real.exp (-R) + 2 * C * Real.exp (-(k*c-1) * Real.log (A : ℝ))) := by
  have ha : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have ha0 : (0 : ℝ) < A := by linarith
  have hb0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hdiag := (diagonal_le_exp_iff ha0 hb0 (qK_cast_pos (K := K))).mpr hlower
  have hpow := density_times_power_le_of_bandwidth ha hx hc hL hd hbase
  apply (Part37d.cs_semiprime_avg_le_gen hA hB S hS f hf (by positivity) hoff).trans
  apply Real.sqrt_le_sqrt
  calc _ = 4 * ((A : ℝ) * (B : ℝ) / (qK K : ℝ)^B) +
           (2*C) * ((A : ℝ) * x^d) := by ring
       _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hdiag (by norm_num))
           (mul_le_mul_of_nonneg_left hpow (by positivity))

end SuperPolyChar2.Part37
