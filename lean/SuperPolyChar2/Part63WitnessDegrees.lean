import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin

/-! Integer degrees for the long-axis prime witnesses.
Start with a consecutive run of length J, then increase its last s entries
by one, where s is the remainder after subtracting the staircase. Thus a
nonzero remainder creates one gap, not a repeated degree. -/

namespace SuperPolyChar2.Part63

open Finset

/-- The i-th degree, indexed from zero. The total t must be at least the
staircase J(J-1)/2 for this to have the prescribed sum. -/
def witnessDegree (J t : ℕ) (i : Fin J) : ℕ :=
  let T := t - J * (J-1) / 2
  T / J + i.val + (if J - T % J ≤ i.val then 1 else 0)

/-- The remainder is distributed at the *upper* end, preserving strict order. -/
theorem witnessDegree_strictMono (J t : ℕ) : StrictMono (witnessDegree J t) := by
  intro i j hij
  have hv : i.val < j.val := hij
  simp only [witnessDegree]
  split <;> split <;> omega

private theorem suffix_sum (J s : ℕ) (hs : s ≤ J) :
    (∑ i ∈ range J, if J-s ≤ i then 1 else 0) = s := by
  let f (i : ℕ) : ℕ := if J-s ≤ i then 1 else 0
  have he := sum_range_add f (J-s) s
  rw [Nat.sub_add_cancel hs] at he
  have hzero : ∑ i ∈ range (J-s), f i = 0 := by
    exact sum_eq_zero fun i hi => ite_eq_right (not_le_of_gt (mem_range.mp hi))
  have hone : ∑ i ∈ range s, f (J-s+i) = s := by
    have h (i : ℕ) : f (J-s+i) = 1 := ite_eq_left (by omega)
    simp only [h, sum_const, card_range, smul_eq_mul, Nat.mul_one]
  rw [hzero, hone, zero_add] at he
  exact he

theorem witnessDegree_sum {J t : ℕ} (hJ : 0 < J) (ht : J * (J-1) / 2 ≤ t) :
    (∑ i : Fin J, witnessDegree J t i) = t := by
  let T := t - J * (J-1) / 2
  change (∑ i : Fin J, (T/J + i.val + if J-T%J ≤ i.val then 1 else 0)) = t
  rw [Fin.sum_univ_eq_sum_range (fun i => T/J + i + if J-T%J ≤ i then 1 else 0) J,
    sum_add_distrib, sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_range_id,
    suffix_sum J (T%J) (Nat.mod_lt T hJ).le]
  rw [add_right_comm, Nat.div_add_mod]
  exact Nat.sub_add_cancel ht

private theorem staircase_double (J : ℕ) :
    J * (J-1) / 2 * 2 + J = J * J := by
  have h := sum_range_id_mul_two J
  rw [sum_range_id] at h
  rw [h, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hJ : J ≤ J * J := Nat.le_mul_self J
  omega

/-- Both sharp packing inequalities for the closed integer window [L,U]
suffice, including equality at either endpoint. -/
theorem witnessDegree_window {J t L U : ℕ} (hJ : 0 < J)
    (hlo : J * L + J * (J-1) / 2 ≤ t)
    (hhi : t + J * (J-1) / 2 ≤ J * U) (i : Fin J) :
    L ≤ witnessDegree J t i ∧ witnessDegree J t i ≤ U := by
  let T := t - J * (J-1) / 2
  have hT : T + J * (J-1) / 2 = t := Nat.sub_add_cancel (by omega)
  have hde := Nat.div_add_mod T J
  have hd := staircase_double J
  have hb : L ≤ T/J := by
    rw [Nat.le_div_iff_mul_le hJ, Nat.mul_comm L J]
    omega
  change L ≤ T/J + i.val + (if J - T%J ≤ i.val then 1 else 0) ∧
    T/J + i.val + (if J - T%J ≤ i.val then 1 else 0) ≤ U
  by_cases h : T%J = 0
  · have hu : T/J+J ≤ U+1 := by
      apply Nat.le_of_mul_le_mul_left _ hJ
      rw [Nat.mul_add, Nat.mul_add J U, Nat.mul_one]
      omega
    rw [ite_eq_right (by omega : ¬ J - T%J ≤ i.val)]
    omega
  · have hu : T/J+J ≤ U := by
      have hx : T/J+(J-1) < U := by
        apply Nat.lt_of_mul_lt_mul_left (a := J)
        rw [Nat.mul_add, Nat.mul_sub_left_distrib, Nat.mul_one]
        omega
      omega
    split <;> omega

/-- Uniform O(J) proximity to the floor of the mean, even for varying J. -/
theorem witnessDegree_centered {J t : ℕ} (hJ : 0 < J) (ht : J * (J-1) / 2 ≤ t)
    (i : Fin J) :
    t/J ≤ witnessDegree J t i + J ∧ witnessDegree J t i ≤ t/J + J := by
  have hd := staircase_double J
  have hp := Nat.div_add_mod t J
  have hr := Nat.mod_lt t hJ
  have h₁ : J * (t/J-J) + J * (J-1) / 2 ≤ t := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have h₂ : t + J * (J-1) / 2 ≤ J * (t/J+J) := by
    rw [Nat.mul_add]
    omega
  have hw := witnessDegree_window hJ h₁ h₂ i
  omega

/-- The actual long-axis constraints: positive, different degrees, none
equal to the prime-axis degree r, with no rounding loss in the total. -/
theorem exists_longAxis_witnessDegrees {J t L U r m : ℕ} (hJ : 0 < J) (hL : 0 < L)
    (hlo : J * L + J * (J-1) / 2 ≤ t) (hhi : t + J * (J-1) / 2 ≤ J * U)
    (hm : 3*U < m) (hr : 2*U < r) :
    ∃ ρ : Fin J → ℕ, StrictMono ρ ∧ Function.Injective ρ ∧ (∑ i, ρ i) = t ∧
      ∀ i, L ≤ ρ i ∧ ρ i ≤ U ∧ 0 < ρ i ∧ 3*ρ i < m ∧ 2*ρ i < r ∧ ρ i ≠ r ∧
        t/J ≤ ρ i + J ∧ ρ i ≤ t/J + J := by
  have ht : J * (J-1) / 2 ≤ t := by omega
  refine ⟨witnessDegree J t, witnessDegree_strictMono J t,
    (witnessDegree_strictMono J t).injective, witnessDegree_sum hJ ht, ?_⟩
  intro i
  have h := witnessDegree_window hJ hlo hhi i
  have hc := witnessDegree_centered hJ ht i
  omega

/-- Integer, denominator-cleared bound around the true mean.
The constant J²+J-2 is attained when the remainder is 1 or J-1. -/
theorem witnessDegree_scaled_deviation {J t : ℕ} (hJ : 0 < J)
    (ht : J * (J-1) / 2 ≤ t) (i : Fin J) :
    2*t+2 ≤ 2*(J*witnessDegree J t i) + J*J + J ∧
    2*(J*witnessDegree J t i)+2 ≤ 2*t + J*J + J := by
  let T := t - J * (J-1) / 2
  have hT : T + J * (J-1) / 2 = t := Nat.sub_add_cancel ht
  have hde := Nat.div_add_mod T J
  have hd := staircase_double J
  have hs := Nat.mod_lt T hJ
  have hb : T/J ≤ witnessDegree J t i := by
    change T/J ≤ T/J + i.val + (if J - T%J ≤ i.val then 1 else 0)
    omega
  have hl := Nat.mul_le_mul_left J hb
  by_cases h : T%J = 0
  · have hu : witnessDegree J t i < T/J + J := by
      change T/J + i.val + (if J - T%J ≤ i.val then 1 else 0) < T/J + J
      rw [ite_eq_right (by omega : ¬ J - T%J ≤ i.val)]
      omega
    have hh := Nat.mul_le_mul_left J (Nat.succ_le_of_lt hu)
    rw [Nat.mul_succ, Nat.mul_add] at hh
    omega
  · have hu : witnessDegree J t i ≤ T/J + J := by
      change T/J + i.val + (if J - T%J ≤ i.val then 1 else 0) ≤ T/J + J
      split <;> omega
    have hh := Nat.mul_le_mul_left J hu
    rw [Nat.mul_add] at hh
    omega

/-- A direct application without an auxiliary window. In the long-axis
regime the three numerical tests on t imply all required strict margins. -/
theorem longAxis_witnessDegrees_of_budget {J t r m : ℕ} (hJ : 0 < J)
    (ht : J*J + J ≤ t) (hm : 9*t ≤ 2*(J*m)) (hr : 3*t ≤ J*r) :
    StrictMono (witnessDegree J t) ∧ Function.Injective (witnessDegree J t) ∧
    (∑ i, witnessDegree J t i) = t ∧
    ∀ i, let d := witnessDegree J t i
         0 < d ∧ t < 2*(J*d) ∧ 2*(J*d) < 3*t ∧ 3*d < m ∧ 2*d < r ∧ d ≠ r := by
  have hd := staircase_double J
  have ht' : J * (J-1) / 2 ≤ t := by omega
  refine ⟨witnessDegree_strictMono J t, (witnessDegree_strictMono J t).injective,
    witnessDegree_sum hJ ht', ?_⟩
  intro i
  dsimp only
  have hc := witnessDegree_scaled_deviation hJ ht' i
  have h₁ : 0 < witnessDegree J t i := by
    apply Nat.lt_of_mul_lt_mul_left (a := J)
    rw [Nat.mul_zero]
    omega
  have h₂ : 3*witnessDegree J t i < m := by
    apply Nat.lt_of_mul_lt_mul_left (a := J)
    rw [Nat.mul_left_comm J 3]
    omega
  have h₃ : 2*witnessDegree J t i < r := by
    apply Nat.lt_of_mul_lt_mul_left (a := J)
    rw [Nat.mul_left_comm J 2]
    omega
  omega

end SuperPolyChar2.Part63
