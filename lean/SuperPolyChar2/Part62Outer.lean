import SuperPolyChar2.Part62OuterPrime
import SuperPolyChar2.Part62OuterUnmarked
import SuperPolyChar2.Part62OuterMarked
import SuperPolyChar2.Part62Mark

/-!
# The outer sieve and the two remaining low-cutoff sums

The unmarked term uses the elementary individual progression estimate.
The marked term uses the averaged estimate at each pair of degrees.
Both are evaluated at the original binary shift.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter UniqueFactorizationMonoid
open Part46a Part46b Part46d Part46f Part46h1 Part47d Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section
open Part46h Part46i Part46j2 Part47e

private theorem inverse_power_step {n X C : ℝ} (hn : 0 < n)
    (hx : 0 ≤ X) (hc : C ≤ n) (t : ℕ) :
    C*(X/n^(t+1)) ≤ X/n^t := by
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ X/n^(t+1))).trans_eq
  rw [pow_succ]
  field_simp

private theorem approximation_budget :
    ∀ᶠ n : ℕ in atTop,
      (1+((Icc (third n) (edge n)).card:ℝ)/(third n:ℝ)) * (2:ℝ)^n *
        ((primeMass K (cut n))^(depth n) / ((depth n).factorial:ℝ)) ≤
          (2:ℝ)^n/(n:ℝ)^6 := by
  filter_upwards [range_data, factorial_pay 7] with n hr hp
  have hshort := hr.short
  have hthird := hshort.trans hr.side
  have htop := hr.edge_lt
  have hbig := hr.big
  have hn : (5:ℝ) ≤ n := by exact_mod_cast (by omega : 5 ≤ n)
  have hn0 : (0:ℝ) < n := by linarith
  have width := Part47h.marked_width_le hthird (by omega : edge n ≤ n) hr.trip
  have hm : 0 ≤ primeMass K (cut n) := by unfold primeMass; positivity
  have hl : Real.log (cut n) ≤ Real.log n := Real.log_le_log
    (by exact_mod_cast (show 0 < cut n from hshort)) (by
      exact_mod_cast (show cut n ≤ n by have := hr.gap; omega))
  have hbound : primeMass K (cut n) ≤ 3*(1+Real.log n) := by
    linarith only [prime_mass_le_log K hshort, hm, hl]
  have hfac : (primeMass K (cut n))^(depth n) / ((depth n).factorial:ℝ) ≤
      1/(n:ℝ)^7 := by
    calc
      _ ≤ (3*(1+Real.log n))^(depth n) / ((depth n).factorial:ℝ) := by gcongr
      _ ≤ 1/((n:ℝ)+1)^7 := hp
      _ ≤ _ := by gcongr; linarith
  have hwidth : 1 + ((Icc (third n) (edge n)).card:ℝ)/(third n:ℝ) ≤ 5 := by
    linarith only [width]
  calc
    _ ≤ 5 * (2:ℝ)^n * (1/(n:ℝ)^7) := by gcongr
    _ = 5 * ((2:ℝ)^n/(n:ℝ)^7) := by ring
    _ ≤ _ := inverse_power_step hn0 (by positivity) hn 6

private theorem outer_typeI_mass :
    ∀ᶠ n : ℕ in atTop, ∀ f : Pol → ℤ, SignFn f →
      roughTypeIMass K f shift n (cut n) (depth n) (third n) (edge n) ≤
        (2:ℝ)^n/(n:ℝ)^6 + (2:ℝ)^n/(n:ℝ)^6 := by
  have hd : shift.natDegree = 2 := by
    unfold shift
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  have hne : shift ≠ 0 := by
    intro h
    simp [h] at hd
  filter_upwards [outer_unmarked mobius_elementary_ap shift 6,
    outer_unmarked liouville_elementary_ap shift 6, outer_marked hne hd.le] with n hm hl hmark
  intro f hf
  unfold roughTypeIMass
  refine add_le_add ?_ (hmark f hf)
  rcases hf with rfl | rfl
  · exact hm
  · exact hl

/-- Joint bound for the two actual sums with a roughness condition on
the cofactor, before using cancellation between the two sums. -/
theorem outer_base_bound :
    ∀ᶠ n : ℕ in atTop, ∀ f : Pol → ℤ, SignFn f →
      |(baseRough f shift n (cut n) : ℝ)| +
        |(markedBaseRough f shift n (cut n) (third n) (edge n) : ℝ)| ≤
          (2:ℝ)^n / (n:ℝ)^5 := by
  filter_upwards [range_data, approximation_budget, outer_typeI_mass] with n hr app mass
  intro f hf
  have hbig := hr.big
  have htop := hr.edge_lt
  have hn : (3:ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
  have hsum := total_rough_typeI_approx f (mark_sign_bound hf) shift
    (z₀:=cut n) (k:=depth n) (hr.short.trans hr.side) (by omega : edge n ≤ n)
  rw [show (qK K:ℝ) = 2 by norm_num [qK,K,ZMod.card]] at hsum
  apply hsum.trans
  apply (add_le_add (mass f hf) app).trans
  apply le_trans _ (inverse_power_step (by linarith) (by positivity : (0:ℝ) ≤ 2^n) hn 5)
  exact le_of_eq (by ring)

/-- The near-third Type II estimate closes the entire outer sieve.
No upper bound on the central prime strip is used in this step. -/
theorem outer_of_third (ht : ThirdBound) : OuterBound := by
  filter_upwards [outer_replace ht, outer_base_bound, eventually_ge_atTop 2] with n rep base hn
  intro f hf
  have h := rep f hf
  have hs := (abs_sub ..).trans (base f hf)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hbudget := inverse_power_step (by linarith) (by positivity : (0:ℝ) ≤ 2^n) hn' 4
  apply le_trans _ hbudget
  linarith only [h, hs, abs_sub_abs_le_abs_sub (sieveSum f shift n (third n) (edge n) : ℝ)
    ((baseRough f shift n (cut n) : ℝ) -
      (markedBaseRough f shift n (cut n) (third n) (edge n) : ℝ))]

end
end SuperPolyChar2.Part62
