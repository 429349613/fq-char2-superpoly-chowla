import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The canonical S85 Q3a split. This bounds the numerical majorant for
the Euler correction; it is not a bound on the correction until the
arithmetic Euler product is connected to that majorant. -/

namespace SuperPolyChar2.Part63

theorem moving_euler_log_cut_bounds {q n : ℕ} (hq : 1 < q) (hn : n ≠ 0) :
    q ^ Nat.log q n ≤ n ∧ n < q * q ^ Nat.log q n := by
  exact ⟨Nat.pow_log_le_self q hn, by
    simpa only [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self hq n⟩

theorem moving_euler_log_cut_budget {q n : ℕ} (hq : 1 < q) (hn : n ≠ 0) :
    let D := Nat.log q n
    let R := (q:ℝ) ^ ((1:ℝ)/4)
    R^D + (n:ℝ)*(R/(q:ℝ))^D ≤ ((q:ℝ)+1) * (n:ℝ)^((1:ℝ)/4) := by
  dsimp only
  let D := Nat.log q n
  let R := (q:ℝ) ^ ((1:ℝ)/4)
  change R^D + (n:ℝ)*(R/(q:ℝ))^D ≤ ((q:ℝ)+1) * (n:ℝ)^((1:ℝ)/4)
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hq)
  have hqD : 0 < (q:ℝ)^D := pow_pos hq0 _
  obtain ⟨hsmall,hlarge⟩ := moving_euler_log_cut_bounds hq hn
  have hsmall' : (q:ℝ)^D ≤ n := by exact_mod_cast hsmall
  have hlarge' : (n:ℝ) < (q:ℝ)*(q:ℝ)^D := by exact_mod_cast hlarge
  have hmax : R^D ≤ (n:ℝ)^((1:ℝ)/4) := by
    calc
      R^D = ((q:ℝ)^D)^((1:ℝ)/4) := by
        dsimp [R]
        rw [← Real.rpow_mul_natCast hq0.le, mul_comm, Real.rpow_natCast_mul hq0.le]
      _ ≤ _ := Real.rpow_le_rpow hqD.le hsmall' (by norm_num)
  have hratio : (n:ℝ)/(q:ℝ)^D ≤ q := (div_le_iff₀ hqD).mpr hlarge'.le
  calc
    R^D + (n:ℝ)*(R/(q:ℝ))^D = R^D + R^D*((n:ℝ)/(q:ℝ)^D) := by
      rw [div_pow]
      ring
    _ ≤ (n:ℝ)^((1:ℝ)/4) + (n:ℝ)^((1:ℝ)/4)*(q:ℝ) := by
      exact add_le_add hmax (mul_le_mul hmax hratio (by positivity) (by positivity))
    _ = _ := by ring

end SuperPolyChar2.Part63