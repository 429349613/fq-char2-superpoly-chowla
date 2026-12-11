import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A concrete binary logarithmic cut for the actual minor/mixed split -/
namespace SuperPolyChar2.Part53LogSchedule
open Filter Asymptotics

def rankCut (n : ℕ) : ℕ := 12*((Nat.log 2 (n+1)).succ)
def window (n : ℕ) : ℕ := 2*rankCut n

theorem lower_power (n : ℕ) : (n+1)^12 ≤ 2^rankCut n := by
  unfold rankCut
  rw [mul_comm 12, pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) (n+1)).le _

theorem upper_window (n : ℕ) : 2^window n ≤ (2*(n+1))^24 := by
  have h := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have E : window n = ((Nat.log 2 (n+1)).succ)*24 := by unfold window rankCut; omega
  rw [E,pow_mul]
  have U : 2^((Nat.log 2 (n+1)).succ) ≤ 2*(n+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 h
  exact Nat.pow_le_pow_left U 24

theorem minor_polynomial_budget (n : ℕ) :
    (n:ℝ)^2 * (((n+1:ℕ):ℝ)^7/(2:ℝ)^rankCut n) ≤ 1/(((n+1:ℕ):ℝ)^3) := by
  let x : ℝ := (n+1:ℕ)
  let r : ℝ := (2:ℝ)^rankCut n
  have h : x^12≤r := by dsimp [x,r]; exact_mod_cast lower_power n
  have xp : 0<x := by dsimp [x]; positivity
  have rp : 0<r := by dsimp [r]; positivity
  have N : (n:ℝ)^2≤x^2 := by
    apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ 2
    dsimp [x]
    exact_mod_cast Nat.le_succ n
  change (n:ℝ)^2 * (x^7/r)≤1/x^3
  calc
    _ ≤ x^2 * (x^7/r) := mul_le_mul_of_nonneg_right N (by positivity)
    _ = x^9/r := by ring
    _ ≤ x^9/x^12 := div_le_div_of_nonneg_left (by positivity) (by positivity) h
    _ = _ := by field_simp [xp.ne']

end SuperPolyChar2.Part53LogSchedule
#print axioms SuperPolyChar2.Part53LogSchedule.lower_power
#print axioms SuperPolyChar2.Part53LogSchedule.upper_window
#print axioms SuperPolyChar2.Part53LogSchedule.minor_polynomial_budget

