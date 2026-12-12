import SuperPolyChar2.Part59Coefficients
import SuperPolyChar2.Part59Exponent

/-!
# Relative sign estimates: the complete numerical trace bound

The finite sum below uses the coefficient ceiling and the actual lower
cutoff, including the loss for fixed repeated multiplier roots. All sums
and bounds in this file are numerical. Realization by a geometric family
is a separate input.
-/

namespace SuperPolyChar2.Part59

open Finset

noncomputable section

/-- The weight of degree 2L-i expressed using the square root of q. -/
theorem weight_identity {q : ℝ} {L i : ℕ} (hq : 0 < q) (hi : i ≤ L) :
    Real.sqrt q ^ (2 * L - i) = q ^ L * q ^ (-(i:ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hq.le,
    ← Real.rpow_natCast q L, ← Real.rpow_add hq, Nat.cast_sub (by omega : i ≤ 2 * L)]
  push_cast
  congr 1
  ring

/-- The support cutoff on the actual degree i, with ρ the total loss. -/
def survives (L ρ i : ℕ) : Prop := L ≤ 4 * (i + ρ + 2)

instance (L ρ i : ℕ) : Decidable (survives L ρ i) := by
  unfold survives
  infer_instance

/-- A finite polynomial in the square root of q with explicit coefficients. -/
def traceBudget (q : ℝ) (ν R L ρ : ℕ) : ℝ :=
  ∑ i ∈ range (L + 1),
    if survives L ρ i then coeffCap ν R i * Real.sqrt q ^ (2 * L - i) else 0

theorem traceBudget_nonneg (q : ℝ) (ν R L ρ : ℕ) :
    0 ≤ traceBudget q ν R L ρ := by
  apply sum_nonneg
  intro i _
  split
  · exact mul_nonneg (coeffCap_nonneg _ _ _) (pow_nonneg (Real.sqrt_nonneg _) _)
  · exact le_rfl

/-- Uniform estimate for every integer input in the long-divisor range.
There are no unknown dimensions, geometric hypotheses, or implicit constants. -/
theorem traceBudget_le {q : ℝ} {ν R n L ρ : ℕ} (hq : 16384 ≤ q)
    (hν : ν ≤ R) (hL : 11 * n ≤ 50 * L) (hR : R ≤ n + L) (hρ : 1000 * ρ ≤ n) :
    traceBudget q ν R L ρ ≤
      (L + 1 : ℝ) * q ^ ((L:ℝ) + 1 - 3 * (n:ℝ) / 10000) := by
  have hq0 : 0 < q := by linarith
  let U := q ^ ((L:ℝ) + 1 - 3 * (n:ℝ) / 10000)
  have hterm (i : ℕ) (hi : i ∈ range (L + 1)) :
      (if survives L ρ i then coeffCap ν R i * Real.sqrt q ^ (2 * L - i) else 0) ≤ U := by
    split
    · rename_i hs
      unfold survives at hs
      have hd : 250 * L ≤ 1000 * (i + 2) + n := by omega
      rw [weight_identity hq0 (Nat.le_of_lt_succ (mem_range.mp hi)), mul_left_comm]
      calc
        _ ≤ q ^ L * (q ^ (1 - 3 * (n:ℝ) / 10000)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (mul_le_mul_of_nonneg_right (coeffCap_le hν) (by positivity)).trans
            (normalized_degree_bound hq hL hR hd)
        _ = U := by
          unfold U
          rw [← Real.rpow_natCast q L, ← Real.rpow_add hq0, ← add_sub_assoc]
    · exact Real.rpow_nonneg hq0.le _
  calc
    _ ≤ ∑ _i ∈ range (L + 1), U := sum_le_sum hterm
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- A dimension profile with no mass below the support cutoff. -/
structure Profile (ν R L ρ : ℕ) (b : ℕ → ℕ) : Prop where
  upper (i : ℕ) (hi : i ≤ L) : (b i : ℝ) ≤ coeffCap ν R i
  vanish (i : ℕ) (hi : i ≤ L) (h : 4 * (i + ρ + 2) < L) : b i = 0

theorem Profile.weighted_le {q : ℝ} {ν R L ρ : ℕ} {b : ℕ → ℕ}
    (hb : Profile ν R L ρ b) :
    (∑ i ∈ range (L + 1), (b i : ℝ) * Real.sqrt q ^ (2 * L - i)) ≤
      traceBudget q ν R L ρ := by
  apply sum_le_sum
  intro i hi
  have h : i ≤ L := Nat.le_of_lt_succ (mem_range.mp hi)
  split
  · exact mul_le_mul_of_nonneg_right (hb.upper i h) (by positivity)
  · rename_i hzero
    simp [hb.vanish i h (lt_of_not_ge hzero)]

/-- Normalized weight sum for any profile satisfying the two separate estimates. -/
theorem Profile.normalized_le {q : ℝ} {ν R n L ρ : ℕ} {b : ℕ → ℕ}
    (hb : Profile ν R L ρ b) (hq : 16384 ≤ q)
    (hν : ν ≤ R) (hL : 11 * n ≤ 50 * L) (hR : R ≤ n + L) (hρ : 1000 * ρ ≤ n) :
    (∑ i ∈ range (L + 1), (b i : ℝ) * Real.sqrt q ^ (2 * L - i)) / q^L ≤
      (L + 1 : ℝ) * q ^ (1 - 3 * (n:ℝ) / 10000) := by
  have hq0 : 0 < q := by linarith
  rw [div_le_iff₀ (by positivity)]
  refine (hb.weighted_le.trans (traceBudget_le hq hν hL hR hρ)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_natCast q L, ← Real.rpow_add hq0, add_comm (1 - _),
      ← add_sub_assoc]

end

end SuperPolyChar2.Part59
