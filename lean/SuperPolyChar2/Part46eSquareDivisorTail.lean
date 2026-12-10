import SuperPolyChar2.Part33aSelberg1DApModQ

/-! # The large-square error with multiplicities

In a truncated squarefree expansion, several omitted divisors may occur
on the same polynomial. The estimate sums their contributions before
bounding the remainder; it applies on every subset of the degree layer.
-/

namespace SuperPolyChar2.Part46e

open Polynomial Finset Char2Chowla.Part27a1 SuperPolyChar2.Part33a
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

/-- Exact number of incidences (F,d) counted with multiplicity at one
divisor degree, allowing any shift h. -/
theorem square_incidence_exact (h : K[X]) {n j : ℕ} (hj : 2*j ≤ n) :
    (∑ d : MonicDegK K j, ((univ : Finset (MonicDegK K n)).filter
      (fun F => d.val ^ 2 ∣ F.val + h)).card) = qK K ^ (n-j) := by
  classical
  have hd (d : MonicDegK K j) : ((univ : Finset (MonicDegK K n)).filter
      (fun F => d.val ^ 2 ∣ F.val+h)).card = qK K ^ (n-2*j) := by
    have deg : (d.val ^ 2).natDegree = 2*j := by rw [d.2.1.natDegree_pow, d.2.2]
    simpa [deg] using (card_monicDegK_ap_dvd (N := n) (Q := 1) (C := h)
      (d.2.1.pow 2) isCoprime_one_left (deg ▸ hj))
  simp only [hd, sum_const, card_univ, card_monicDegK, nsmul_eq_mul, Nat.cast_id, ← pow_add]
  congr 1
  omega

/-- The normalized total number of omitted square divisors on any subset
of degree-n monics is at most q^(-k)/(1-1/q), starting at divisor degree k.
For shifts below degree n there are no square divisors of degree above n/2. -/
theorem square_incidence_tail (h : K[X]) (n k : ℕ) (S : Finset (MonicDegK K n)) :
    (∑ j ∈ Icc k (n/2), ∑ d : MonicDegK K j,
      ((S.filter (fun F => d.val ^ 2 ∣ F.val+h)).card : ℝ)) / (qK K : ℝ)^n ≤
        ((qK K : ℝ)⁻¹)^k / (1-(qK K : ℝ)⁻¹) := by
  classical
  let q : ℝ := qK K
  have hq : 1 < q := by
    have hc := Fintype.one_lt_card (α := K)
    change (1 : ℝ) < (Fintype.card K : ℝ)
    exact_mod_cast hc
  have hpos : 0 < q := by linarith
  have hi : q⁻¹ < 1 := (inv_lt_one₀ hpos).mpr hq
  change _ / q^n ≤ q⁻¹^k / (1-q⁻¹)
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ j ∈ Icc k (n/2), q⁻¹^j := by
      apply sum_le_sum
      intro j hj
      have hdeg : 2*j ≤ n := by have := (mem_Icc.mp hj).2; omega
      have h₁ : (∑ d : MonicDegK K j, (S.filter (fun F => d.val^2 ∣ F.val+h)).card)
          ≤ qK K ^ (n-j) := by
        rw [← square_incidence_exact h hdeg]
        exact sum_le_sum fun d _ => card_le_card
          (filter_subset_filter _ (subset_univ S))
      apply (div_le_iff₀ (pow_pos hpos n)).mpr
      calc _ ≤ q ^ (n-j) := by dsimp [q]; exact_mod_cast h₁
           _ = q⁻¹ ^ j * q^n := by
             rw [inv_pow, inv_mul_eq_div, eq_div_iff (pow_ne_zero _ hpos.ne'), ← pow_add]
             congr 1; omega
    _ ≤ q⁻¹^k / (1-q⁻¹) := by
      by_cases hk : k ≤ n/2
      · rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
        simp only [pow_add, ← mul_sum]
        rw [geom_sum_eq hi.ne]
        have hs : ((q⁻¹)^(n/2+1-k)-1)/(q⁻¹-1) ≤ 1/(1-q⁻¹) := by
          rw [← neg_div_neg_eq, neg_sub, neg_sub]
          apply div_le_div_of_nonneg_right _ (by linarith)
          linarith [pow_nonneg (inv_nonneg.mpr hpos.le) (n/2+1-k)]
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hs (pow_nonneg (inv_nonneg.mpr hpos.le) k)
      · rw [Icc_eq_empty_of_lt (by omega), sum_empty]
        exact div_nonneg (pow_nonneg (inv_nonneg.mpr hpos.le) k) (by linarith)

end SuperPolyChar2.Part46e
