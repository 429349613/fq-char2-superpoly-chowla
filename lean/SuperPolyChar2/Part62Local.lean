import SuperPolyChar2.Part62LocalProducts
import SuperPolyChar2.Part62Schedule

/-!
# The unmarked contribution on two rough factors

Sieve the inner factor in the presence of the outer rough multiplier,
then sum the resulting uniform bound over that multiplier. The combined
density is bounded by a constant times the lower cutoff divided by the
cube of the screen.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter Part46a Part46f Part46h1 Part46i Part55SwitchProfile
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section

private theorem local_rescale {n j : ℕ} (hj : j ≤ n) (hn : 0 < n)
    (hs : 0 < screen n) (hsize : n ≤ 2 * screen n * (lg n)^3) (c : ℝ) :
    (2:ℝ)^j * (c * screen n / (screen n:ℝ)^2) *
      ((2:ℝ)^(n-j) * (c * cut n / (screen n:ℝ)^2)) ≤
        8*c^2 * (2:ℝ)^n * (lg n:ℝ)^11 / (n:ℝ)^3 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs' : (0:ℝ) < screen n := by exact_mod_cast hs
  have hq : (2:ℝ)^j * 2^(n-j) = 2^n := by rw [← pow_add,Nat.add_sub_of_le hj]
  have hsize' : (n:ℝ) ≤ 2 * screen n * (lg n:ℝ)^3 := by exact_mod_cast hsize
  calc
    _ = (2:ℝ)^n * c^2 * (lg n:ℝ)^2 / (screen n:ℝ)^3 := by
      rw [← hq,cut,Nat.cast_pow]
      field_simp
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn'.le hsize' 3)
        (by positivity : 0 ≤ (2:ℝ)^n * c^2 * (lg n:ℝ)^2)).trans_eq
      ring

/-- The unmarked part on every layer between the lower and central degrees. -/
theorem bare_bound : BareBound := by
  obtain ⟨c,hc,hm⟩ := local_mertens_window
  refine ⟨8*(localScale c)^2,by positivity,?_⟩
  filter_upwards [range_data, factorial_pay 3, cut_tendsto.eventually hm,
    screen_tendsto.eventually hm, cut_tendsto.eventually_ge_atTop 3]
    with n hd hf hb hs hcut
  intro j hlo hhi
  have hn := hd.big
  have hmid := hd.mid
  have hsmall := hd.small
  have hlen := hd.len
  have hS : 3 ≤ screen n := hcut.trans hmid.le
  have hj : j ≤ n := by omega
  have hSN : screen n ≤ n := by omega
  have hk : depth n * screen n ≤ j := by unfold low at hlo; omega
  have hk' : depth n * screen n ≤ n-j := by omega
  let U := (2:ℝ)^(n-j) * (localScale c * cut n / (screen n:ℝ)^2)
  have hu : 0 ≤ U := by unfold U localScale; positivity
  have hrow (B : Pol) (hB : B ∈ monics K j) :
      (∑ A ∈ monics K (n-j),
        if bare n (B*A+shift) then rwgt (screen n) B * rwgt (screen n) A else 0) ≤
      rwgt (screen n) B * U := by
    by_cases hr : Rough (screen n) B
    · rw [show rwgt (screen n) B = 1 from ite_eq_left hr,one_mul]
      apply le_trans _ (local_survivor_bound hc hcut hmid.le hSN hk' hb.1 hs.2 hf
        (mem_monic_layer.mp hB).1.ne_zero hr)
      apply sum_le_sum
      intro A hA
      rw [one_mul]
      exact local_pair_le hcut (mem_monic_layer.mp hA).1.ne_zero
        (local_product_nonzero (by omega) hj hB hA)
    · simp [rwgt,hr]
  calc
    _ ≤ ∑ B ∈ monics K j, rwgt (screen n) B * U := sum_le_sum hrow
    _ = (∑ B ∈ monics K j, rwgt (screen n) B) * U := (sum_mul ..).symm
    _ ≤ (2:ℝ)^j * (localScale c * screen n / (screen n:ℝ)^2) * U :=
      mul_le_mul_of_nonneg_right (local_rough_bound hc hS hSN hk hs.1 hs.2 hf) hu
    _ ≤ _ := local_rescale hj (by omega) (by omega) hd.screenLower _

end
end SuperPolyChar2.Part62
