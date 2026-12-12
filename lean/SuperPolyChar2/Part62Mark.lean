import SuperPolyChar2.Part62MarkBounds
import SuperPolyChar2.Part62Schedule
import SuperPolyChar2.Part62Moments

/-!
# Replacing the central rough pair and the outer Buchstab weights

Both long sides may carry a marked cofactor weight. The divisor bound
allows a common Type II estimate before summing over the short degree.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter UniqueFactorizationMonoid Part36b1b
open Part46a Part46f Part46g Part46h Part46h1 Part49a Part49b
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section

private theorem mark_pair_allowance {n : ℕ} (hn : 8 ≤ n) (hl : 1 ≤ lg n) :
    (2 : ℝ)^n / (n : ℝ)^5 ≤ 2^n * (lg n : ℝ)^11 / (n : ℝ)^3 := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : 0 < (n : ℝ) := zero_lt_one.trans_le h1
  have log : (1 : ℝ) ≤ lg n := by exact_mod_cast hl
  calc
    _ ≤ (2 : ℝ)^n / (n : ℝ)^3 := div_le_div_of_nonneg_left
      (by positivity) (by positivity) (pow_le_pow_right₀ h1 (by decide))
    _ ≤ _ := div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ log)) (by positivity)

private theorem mark_combine {a b c r t : ℝ}
    (ha : |a| ≤ t) (hab : |a-b| ≤ r) (hbc : |b-c| ≤ r) :
    |c| ≤ t + 2*r := by
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp ha, abs_le.mp hab, abs_le.mp hbc]

/-- On the central strip, a composite in either position has a prime
factor of degree at most half the larger strip endpoint. -/
theorem pair_of_center (ht : ThirdBound) (hc : CenterBound) : PairBound := by
  obtain ⟨C, hC, rough⟩ := hc
  refine ⟨C+2, by positivity, ?_⟩
  filter_upwards [range_data, cut_pay 10 0, mark_prime_replace ht, rough] with n hr hp rep hrough
  intro f hf m hm
  obtain ⟨lo, hi⟩ := hm
  have big := hr.big
  have third := hr.trip
  have upper := hr.third_le
  have sc : screen n ≤ n/10 := hr.small
  have slice := hr.splice
  have nn : 8 ≤ n := by omega
  have mn : m ≤ n := by omega
  have first := rep nn hp f hf m (screen n) (by omega) mn hr.mid.le
    (by omega) (by omega) (rwgt (screen n)) (by
      intro a
      unfold rwgt
      split <;> norm_num)
  have second := rep nn hp f hf (n-m) (screen n) (by omega) (by omega) hr.mid.le
    (by omega) (by omega) pwgt (by
      intro a
      unfold pwgt
      split <;> norm_num)
  rw [← mark_shift_swap f mn pwgt (rwgt (screen n)), ← mark_shift_swap f mn pwgt pwgt] at second
  have log := hr.logBig
  have pay := mark_pair_allowance nn (by omega)
  apply (mark_combine (hrough f hf m ⟨lo, hi⟩) (first.trans pay) (second.trans pay)).trans_eq
  ring

/-- After fractional least-factor removal, both marked rows have a
divisor-bounded weight. Only the two signed low-cutoff sums remain. -/
theorem outer_replace (ht : ThirdBound) :
    ∀ᶠ n : ℕ in atTop, ∀ f : Pol → ℤ, SignFn f →
      |(sieveSum f shift n (third n) (edge n) : ℝ) -
        ((baseRough f shift n (cut n) : ℝ) -
          (markedBaseRough f shift n (cut n) (third n) (edge n) : ℝ))| ≤
        (2 : ℝ)^n / (n : ℝ)^5 := by
  filter_upwards [range_data, cut_pay 10 0, mark_rows ht] with n hr hp rows
  intro f hf
  have big := hr.big
  have small := hr.short
  have side := hr.side
  have gap := hr.gap
  have top := hr.edge_lt
  have hn : 8 ≤ n := by omega
  have zpos : 0 < third n := by omega
  have R := rows f hf (cut n) (third n) le_rfl (by omega) (by omega)
  have h₀ := R (fun d => cofactorWeight d)
    (fun d x hx => (mark_cofactor_bound d x).trans (one_le_divs hx))
  have h₁ := R (markedCofactorWeight (third n) (edge n))
    (fun d _ hx => mark_band_bound _ _ d hx)
  have width := Part47h.marked_width_le zpos (by omega : edge n ≤ n) hr.trip
  have splitSum := fractional_sieve (n := n) (y := edge n) f (mark_sign_bound hf)
    shift side zpos (by omega)
  rw [show (qK K : ℝ) = 2 by norm_num [qK, K, ZMod.card]] at splitSum
  exact mark_sieve_error hn splitSum h₀ h₁ (by positivity) width (mark_tail hn le_rfl hp)

end
end SuperPolyChar2.Part62
