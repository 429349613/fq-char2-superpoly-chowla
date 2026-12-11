import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Deterministic aggregation of the expanded strip table

This layer neither proves a polynomial box completion nor presumes a
prime-sieve main term. Both enter as explicit finite row hypotheses.
-/
namespace SuperPolyChar2.Part54CStripAggregation

open Finset Filter
open scoped Topology

variable {I J K X Y Z : Type*}

def coeff (a : I → ℝ) (b : J → ℝ) (c : K → ℝ) (ijk : I × J × K) : ℝ :=
  a ijk.1 * b ijk.2.1 * c ijk.2.2

def expand (I₀ : Finset I) (J₀ : Finset J) (K₀ : Finset K)
    (a : I → ℝ) (b : J → ℝ) (c : K → ℝ) (t : I × J × K → ℝ) : ℝ :=
  ∑ ijk ∈ I₀ ×ˢ (J₀ ×ˢ K₀), coeff a b c ijk * t ijk

/-- Exact exchange between the box sum of three divisor expansions
and the signed row table. -/
theorem expansion_identity (I₀ : Finset I) (J₀ : Finset J) (K₀ : Finset K)
    (S : Finset Z) (a : I → ℝ) (b : J → ℝ) (c : K → ℝ)
    (f : I → Z → ℝ) (g : J → Z → ℝ) (h : K → Z → ℝ) :
    (∑ z ∈ S, (∑ i ∈ I₀, a i * f i z) * (∑ j ∈ J₀, b j * g j z) *
        (∑ k ∈ K₀, c k * h k z)) =
      expand I₀ J₀ K₀ a b c (fun ijk =>
        ∑ z ∈ S, f ijk.1 z * g ijk.2.1 z * h ijk.2.2 z) := by
  have P (z : Z) : (∑ i ∈ I₀, a i * f i z) * (∑ j ∈ J₀, b j * g j z) *
      (∑ k ∈ K₀, c k * h k z) =
      ∑ ijk ∈ I₀ ×ˢ (J₀ ×ˢ K₀), coeff a b c ijk *
        (f ijk.1 z * g ijk.2.1 z * h ijk.2.2 z) := by
    simp only [sum_product, coeff]
    simp_rw [sum_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    ring
  simp_rw [P]
  unfold expand
  rw [sum_comm]
  simp_rw [mul_sum]

/-- Mixed completion regimes can be aggregated with any per-row
nonnegative error tariff. No sign changes are made in the main term. -/
theorem error_le (I₀ : Finset I) (J₀ : Finset J) (K₀ : Finset K)
    (a : I → ℝ) (b : J → ℝ) (c : K → ℝ)
    (count main tariff : I × J × K → ℝ)
    (err : ∀ ijk ∈ I₀ ×ˢ (J₀ ×ˢ K₀), |count ijk - main ijk| ≤ tariff ijk) :
    |expand I₀ J₀ K₀ a b c count - expand I₀ J₀ K₀ a b c main| ≤
      ∑ ijk ∈ I₀ ×ˢ (J₀ ×ˢ K₀), |coeff a b c ijk| * tariff ijk := by
  unfold expand
  rw [←sum_sub_distrib]
  simp_rw [←mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro ijk hm
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (err ijk hm) (abs_nonneg _)

/-- A common error bound and bounded sieve coefficients yield the exact
cardinality tariff of the three supports. -/
theorem error_le_card (I₀ : Finset I) (J₀ : Finset J) (K₀ : Finset K)
    (a : I → ℝ) (b : J → ℝ) (c : K → ℝ)
    (count main : I × J × K → ℝ) (E : ℝ) (E0 : 0 ≤ E)
    (ha : ∀ i ∈ I₀, |a i| ≤ 1) (hb : ∀ j ∈ J₀, |b j| ≤ 1)
    (hc : ∀ k ∈ K₀, |c k| ≤ 3)
    (err : ∀ ijk ∈ I₀ ×ˢ (J₀ ×ˢ K₀), |count ijk - main ijk| ≤ E) :
    |expand I₀ J₀ K₀ a b c count - expand I₀ J₀ K₀ a b c main| ≤
      (I₀.card : ℝ) * J₀.card * K₀.card * (3*E) := by
  refine (error_le I₀ J₀ K₀ a b c count main (fun _ => E) err).trans ?_
  calc
    _ ≤ ∑ _ijk ∈ I₀ ×ˢ (J₀ ×ˢ K₀), (3*E) := by
      apply sum_le_sum
      intro ijk hm
      simp only [mem_product] at hm
      apply mul_le_mul_of_nonneg_right _ E0
      simp only [coeff, abs_mul]
      calc
        _ ≤ (1*1)*(3:ℝ) := by
          apply mul_le_mul _ (hc _ hm.2.2) (abs_nonneg _) (by norm_num)
          exact mul_le_mul (ha _ hm.1) (hb _ hm.2.1) (abs_nonneg _) zero_le_one
        _ = 3 := by norm_num
    _ = _ := by simp only [sum_const, card_product, nsmul_eq_mul, Nat.cast_mul, mul_assoc]

/-- Sum an upper bound over the actual finite list of boxes. -/
theorem strip_le_boxes (S : Finset Z) (actual main : Z → ℝ) (strip M E : ℝ)
    (hstrip : strip ≤ ∑ z ∈ S, actual z)
    (hM : ∀ z ∈ S, main z ≤ M) (hE : ∀ z ∈ S, |actual z-main z| ≤ E) :
    strip ≤ (S.card : ℝ) * (M+E) := by
  refine hstrip.trans ?_
  calc
    _ ≤ ∑ _z ∈ S, (M+E) := by
      apply sum_le_sum
      intro z hz
      linarith [(le_abs_self (actual z-main z)).trans (hE z hz), hM z hz]
    _ = _ := by simp [nsmul_eq_mul, mul_add]

/-- The real-scale conversion: any exponential saving per box absorbs
the three powers of n. The main-term input remains an explicit hypothesis. -/
theorem eventually_strip_bound {q b C : ℝ} (q0 : 0 ≤ q) (hb : 1 < b)
    (width : ℕ → ℕ) (strip : ℕ → ℝ)
    (finite_bound : ∀ᶠ n : ℕ in atTop, strip n ≤
      (width n + 1 : ℕ) * (C * q^n / (n:ℝ)^3 + q^n / b^n)) :
    ∀ᶠ n : ℕ in atTop, strip n ≤ (width n+1 : ℕ) * ((C+1)*q^n/(n:ℝ)^3) := by
  have lim : Tendsto (fun n : ℕ => (n:ℝ)^3 / b^n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 3 hb
  filter_upwards [finite_bound, eventually_ge_atTop (1:ℕ), lim.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n H npos small
  have N : (0:ℝ)<(n:ℝ)^3 := pow_pos (by exact_mod_cast (show 0<n by omega)) _
  have B : 0<b^n := pow_pos (by linarith) _
  have E : q^n / b^n ≤ q^n / (n:ℝ)^3 := by
    apply div_le_div_of_nonneg_left (pow_nonneg q0 _) N
    exact (div_lt_iff₀ B).mp small |>.le.trans_eq (one_mul _)
  apply H.trans
  rw [add_mul, add_div, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_right E _) (by positivity)

/-- With sublinear width the strip is negligible at scale q^n/n².
The input includes, rather than asserts, the actual finite-box bound. -/
theorem strip_normalized_tendsto {q b C : ℝ} (q0 : 0 < q) (hb : 1 < b)
    (width : ℕ → ℕ) (strip : ℕ → ℝ)
    (width_small : Tendsto (fun n : ℕ => ((width n+1 : ℕ):ℝ) / n) atTop (𝓝 0))
    (strip_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ strip n)
    (finite_bound : ∀ᶠ n : ℕ in atTop, strip n ≤
      (width n+1 : ℕ) * (C * q^n/(n:ℝ)^3 + q^n/b^n)) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * strip n / q^n) atTop (𝓝 0) := by
  have eq := tendsto_const_nhds (x:=C+1) |>.mul width_small
  rw [mul_zero] at eq
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds eq
  · filter_upwards [strip_nonneg] with n hn
    exact div_nonneg (mul_nonneg (by positivity) hn) (by positivity)
  · filter_upwards [eventually_strip_bound q0.le hb width strip finite_bound,
      eventually_ge_atTop (1:ℕ)] with n H hn
    have N : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have Q : q^n ≠ 0 := pow_ne_zero _ q0.ne'
    calc
      _ ≤ (n:ℝ)^2 * ((width n+1:ℕ) * ((C+1)*q^n/(n:ℝ)^3)) / q^n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H (by positivity)) (by positivity)
      _ = _ := by field_simp

end SuperPolyChar2.Part54CStripAggregation

#print axioms SuperPolyChar2.Part54CStripAggregation.expansion_identity
#print axioms SuperPolyChar2.Part54CStripAggregation.error_le_card
#print axioms SuperPolyChar2.Part54CStripAggregation.strip_le_boxes
#print axioms SuperPolyChar2.Part54CStripAggregation.eventually_strip_bound
#print axioms SuperPolyChar2.Part54CStripAggregation.strip_normalized_tendsto
