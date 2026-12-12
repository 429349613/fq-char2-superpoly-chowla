import SuperPolyChar2.Part59Exponent

/-!
# Coefficients and normalized trace bounds for the rational phase graph

The graph estimate has one factor (1 - X²)/(1 - 2X) for each denominator.
The initial row accounts for the extra factor 1/(1 - X). Bounding this row
coefficient by coefficient avoids a further constant in the majorant.
-/

namespace SuperPolyChar2.Part61

open Finset

/-- Coefficients of one denominator factor. -/
def atom : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | i + 2 => 3 * 2 ^ i

/-- The nonnegative convolution for the graph coefficient of degree i. -/
def graphCapacity : ℕ → ℕ → ℕ
  | 0, _ => 1
  | N + 1, i => ∑ r ∈ range (i + 1), atom r * graphCapacity N (i - r)

noncomputable section

/-- The remaining mass after the first i + 2 coefficients at radius 1/22. -/
theorem atom_partial_exact (i : ℕ) :
    (∑ r ∈ range (i + 2), (atom r : ℝ) / 22 ^ r) +
      (3 / 440 : ℝ) * (2 / 22) ^ i = 483 / 440 := by
  induction i with
  | zero => norm_num [sum_range_succ, atom]
  | succ i ih =>
    rw [show i.succ + 2 = i + 2 + 1 by omega, sum_range_succ, add_assoc, ← ih]
    congr 1
    rw [atom, Nat.cast_mul, Nat.cast_pow, pow_add, pow_succ (2 / 22 : ℝ), div_pow]
    push_cast
    ring

/-- Every finite truncation is bounded by the same rational constant. -/
theorem atom_partial_bound (i : ℕ) :
    (∑ r ∈ range (i + 1), (atom r : ℝ) / 22 ^ r) ≤ 483 / 440 := by
  rw [← atom_partial_exact i]
  conv_rhs => rw [sum_range_succ]
  have ha : 0 ≤ (atom (i + 1) : ℝ) / 22 ^ (i + 1) := by positivity
  have hb : 0 ≤ (3 / 440 : ℝ) * (2 / 22) ^ i := by positivity
  exact (le_add_of_nonneg_right ha).trans (le_add_of_nonneg_right hb)

/-- Uniform majorant, including the empty list of denominators. -/
theorem graphCapacity_majorant (N i : ℕ) :
    (graphCapacity N i : ℝ) ≤ 22 ^ i * (483 / 440) ^ N := by
  induction N generalizing i with
  | zero =>
    rw [graphCapacity, Nat.cast_one, pow_zero, mul_one]
    exact one_le_pow₀ (by norm_num)
  | succ N ih =>
    rw [graphCapacity, Nat.cast_sum]
    calc
      _ ≤ ∑ r ∈ range (i + 1),
          ((atom r : ℝ) / 22 ^ r) * (22 ^ i * (483 / 440) ^ N) := by
        refine sum_le_sum fun r hr => ?_
        have hri : r ≤ i := Nat.le_of_lt_succ (mem_range.mp hr)
        have hpow : (22 : ℝ) ^ i = 22 ^ r * 22 ^ (i - r) := by
          rw [← pow_add, Nat.add_sub_of_le hri]
        rw [Nat.cast_mul]
        apply (mul_le_mul_of_nonneg_left (ih (i - r)) (Nat.cast_nonneg (atom r))).trans
        rw [hpow, mul_assoc ((22 : ℝ) ^ r), ← mul_assoc ((atom r : ℝ) / 22 ^ r),
          div_mul_cancel₀ _ (by positivity)]
      _ ≤ (483 / 440) * (22 ^ i * (483 / 440 : ℝ) ^ N) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (atom_partial_bound i) (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem graph_cost_certificate :
    (22 : ℕ)^89 * 483^1000 < 63^89 * 440^1000 := by
  decide +kernel

theorem graph_field_certificate : (63 : ℕ)^600 < 4096^299 := by
  decide +kernel

theorem graph_radius : (22 : ℝ)^89 * (483 / 440)^1000 ≤ 63^89 := by
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < 440^1000)]
  exact_mod_cast graph_cost_certificate.le

/-- The support inequality offsets the cost of n denominator factors. -/
theorem graph_radius_power {n i : ℕ} (hi : 89 * n ≤ 1000 * i) :
    (22 : ℝ)^i * (483 / 440)^n ≤ 63^i := by
  apply le_of_pow_le_pow_left₀ (by decide : (89 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
    Nat.mul_comm i 89, Nat.mul_comm n 89]
  calc
    _ ≤ (22 : ℝ)^(89*i) * (483 / 440)^(1000*i) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
    _ = ((22 : ℝ)^89 * (483 / 440)^1000)^i := by rw [mul_pow, pow_mul, pow_mul]
    _ ≤ (63^89 : ℝ)^i := pow_le_pow_left₀ (by positivity) graph_radius i
    _ = _ := (pow_mul _ _ _).symm

/-- The two additional denominator slots are covered by a factor of two. -/
theorem graphCapacity_le {N n i : ℕ} (hN : N ≤ n + 2) (hi : 89 * n ≤ 1000 * i) :
    (graphCapacity N i : ℝ) ≤ 2 * 63^i := by
  calc
    _ ≤ 22^i * (483 / 440 : ℝ)^N := graphCapacity_majorant N i
    _ ≤ 22^i * (483 / 440 : ℝ)^(n+2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hN) (by positivity)
    _ = (483 / 440 : ℝ)^2 * (22^i * (483 / 440)^n) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul (by norm_num) (graph_radius_power hi) (by positivity) (by norm_num)

theorem graph_field_saving {q : ℝ} (hq : 4096 ≤ q) : 63 ≤ q ^ (299/600 : ℝ) := by
  have hq0 : 0 < q := by linarith
  apply le_of_pow_le_pow_left₀ (by decide : (600 : ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast hq0.le,
    show (299/600 : ℝ) * (↑(600 : ℕ)) = (↑(299 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact le_trans (by exact_mod_cast graph_field_certificate.le :
    (63 : ℝ)^600 ≤ 4096^299) (pow_le_pow_left₀ (by norm_num) hq _)

/-- A common exponential factor for every supported degree. -/
theorem graph_ap_saving {q : ℝ} {n i : ℕ} (hq : 4096 ≤ q) (hi : 89*n ≤ 1000*i) :
    (63 : ℝ)^i * q^(-(i : ℝ)/2) ≤ (q^(-(1 : ℝ)/80000))^n := by
  have hq0 : 0 < q := by linarith
  have hi' : 89 * (n : ℝ) ≤ 1000 * i := by exact_mod_cast hi
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (graph_field_saving hq) i) (by positivity)).trans
  rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_add hq0, ← Real.rpow_mul_natCast hq0.le]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The numerical data supplied by the phase graph and its support theorem. -/
def HasGraphProfile (q : ℝ) (n m : ℕ) (s : ℝ) : Prop :=
  ∃ (N : ℕ) (b : ℕ → ℕ), N ≤ n + 2 ∧
    (∀ i, b i ≤ graphCapacity N i) ∧
    (∀ i, b i ≠ 0 → 89*n ≤ 1000*i) ∧
    |s| ≤ q^m * ∑ i ∈ range (m + 1), (b i : ℝ) * q^(-(i : ℝ)/2)

/-- The entire trace budget for one frozen class of dimension m. -/
theorem graph_budget {q s : ℝ} {n m : ℕ} (hq : 4096 ≤ q) (hm : m ≤ n)
    (hp : HasGraphProfile q n m s) :
    |s| ≤ 2*((n : ℝ)+1) * q^m * (q^(-(1 : ℝ)/80000))^n := by
  have hq0 : 0 < q := by linarith
  obtain ⟨N, b, hN, hcap, hsupport, hs⟩ := hp
  let U := (q^(-(1 : ℝ)/80000))^n
  have hU : 0 ≤ U := by unfold U; positivity
  have step (i : ℕ) : (b i : ℝ) * q^(-(i : ℝ)/2) ≤ 2 * U := by
    by_cases hz : b i = 0
    · rw [hz, Nat.cast_zero, zero_mul]
      positivity
    have hi := hsupport i hz
    have hb : (b i : ℝ) ≤ 2 * 63^i :=
      le_trans (by exact_mod_cast hcap i : (b i : ℝ) ≤ graphCapacity N i) (graphCapacity_le hN hi)
    calc
      _ ≤ (2 * 63^i) * q^(-(i : ℝ)/2) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ ≤ 2 * U := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (graph_ap_saving hq hi) (by norm_num)
  calc
    _ ≤ q^m * ∑ i ∈ range (m + 1), (b i : ℝ) * q^(-(i : ℝ)/2) := hs
    _ ≤ q^m * ∑ _i ∈ range (m + 1), 2 * U :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => step i) (by positivity)
    _ = q^m * (((m : ℝ)+1) * (2 * U)) := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ q^m * (((n : ℝ)+1) * (2 * U)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (add_le_add_left (by exact_mod_cast hm) _) (by positivity))
        (by positivity)
    _ = _ := by unfold U; ring

end
end SuperPolyChar2.Part61
