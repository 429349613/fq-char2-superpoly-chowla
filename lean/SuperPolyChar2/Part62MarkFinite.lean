import SuperPolyChar2.Part62MarkRows
import SuperPolyChar2.Part59Rows

/-!
# Fractional marking on one side of a two-factor sum

The cofactor weights use the number of occurrences with multiplicity.
The sign of the shifted product is kept through the change of variables.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter UniqueFactorizationMonoid Part36b1b
open Part46a Part46f Part46g Part46h Part46h1 Part49a Part49b
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section

theorem mark_shift_swap (f : Pol → ℤ) {n j : ℕ} (hj : j ≤ n) (u v : Pol → ℝ) :
    shiftSum f n j u v = shiftSum f n (n-j) v u := by
  rw [shiftSum, shiftSum, Nat.sub_sub_self hj, sum_comm]
  exact sum_congr rfl fun C _ => sum_congr rfl fun A _ => by
    rw [mul_comm (u A) (v C), mul_comm A C]

private theorem rough_cast (s : ℕ) (x : Pol) :
    (roughIndicator s x : ℝ) = rwgt s x := by
  simp only [roughIndicator, rwgt, Int.cast_ite, Int.cast_one, Int.cast_zero]

/-- Remove the rough composite first factors. The remaining short variable
is a prime of degree at most half the original first degree. -/
theorem mark_separate {f : Pol → ℤ} (hf : SignFn f)
    {v : Pol → ℝ} (hv : ∀ a, |v a| ≤ 1) {n j s : ℕ}
    (jp : 0 < j) (jn : j ≤ n) (hs : s ≤ j/2+1) :
    |shiftSum f n j (rwgt s) v - shiftSum f n j pwgt v -
      ∑ d ∈ Ico s (j/2+1), realPrimeLayer f shift n d
        (markLong (j-d) (cofactorWeight d) v)| ≤ (2 : ℝ)^n * squareTail K s := by
  let S (u : Pol → ℝ) (C : Pol) := ∑ B ∈ monics K j, u B * v C * (f (B*C+shift) : ℝ)
  let R (C : Pol) (d : ℕ) :=
    v C * weightedPrimeSum (fun X => (f (X*C+shift) : ℝ)) j d
  have hS (u : Pol → ℝ) :
      shiftSum f n j u v = ∑ C ∈ monics K (n-j), S u C := by
    unfold shiftSum S
    rw [sum_comm]
  have hR : (∑ d ∈ Ico s (j/2+1), realPrimeLayer f shift n d
      (markLong (j-d) (cofactorWeight d) v)) =
      ∑ C ∈ monics K (n-j), ∑ d ∈ Ico s (j/2+1), R C d := by
    rw [sum_comm (s := monics K (n-j))]
    apply sum_congr rfl
    intro d hd
    have := mem_Ico.mp hd
    exact (mark_reindex f v (by omega : d ≤ j) jn).symm
  have point (C : Pol) (_ : C ∈ monics K (n-j)) :
      |S (rwgt s) C - S pwgt C - ∑ d ∈ Ico s (j/2+1), R C d| ≤
        (qK K : ℝ)^j * squareTail K s := by
    let φ (X : Pol) := (f (X*C+shift) : ℝ)
    have hφ (X : Pol) : |φ X| ≤ 1 := by
      unfold φ
      exact_mod_cast mark_sign_bound hf (X*C+shift)
    have bound := weighted_rough_levels φ hφ hs (by omega : j/2+1 ≤ j)
    have diff : S (rwgt s) C - S pwgt C =
        v C * ∑ B ∈ monics K j,
          ((roughIndicator s B : ℝ) - roughIndicator (j/2+1) B) * φ B := by
      unfold S φ
      rw [← sum_sub_distrib, mul_sum]
      apply sum_congr rfl
      intro B hB
      rw [rough_cast, rough_cast, mark_half_prime jp hB]
      ring
    unfold R
    rw [diff, ← mul_sum, ← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hv C)).trans bound
  rw [hS, hS, hR, ← sum_sub_distrib, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum point).trans_eq
  have q : qK K = 2 := by simp [K, qK, ZMod.card]
  rw [sum_const, nsmul_eq_mul, Part59.monics_size, Nat.cast_pow, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel jn, q, Nat.cast_ofNat]

/-- A sum over a short prime-degree interval costs at most one power of n.
All long weights are supported on the actual monic layer and bounded by
the number of monic divisors there. -/
theorem mark_rows (ht : ThirdBound) :
    ∀ᶠ n : ℕ in atTop, ∀ f : Pol → ℤ, SignFn f →
      ∀ s z : ℕ, cut n ≤ s → z ≤ n → 3*(z-1)+cut n ≤ n →
      ∀ w : ℕ → Pol → ℝ, (∀ d : ℕ, ∀ x : Pol, x.Monic → |w d x| ≤ divs x) →
      |∑ d ∈ Ico s z, realPrimeLayer f shift n d (w d)| ≤ (2 : ℝ)^n / (n : ℝ)^7 := by
  filter_upwards [ht 8, eventually_ge_atTop (1 : ℕ)] with n bound hn
  intro f hf s z hs hz hfit w hw
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have point (d : ℕ) (hd : d ∈ Ico s z) :
      |realPrimeLayer f shift n d (w d)| ≤ (2 : ℝ)^n / (n : ℝ)^8 := by
    obtain ⟨lo, hi⟩ := mem_Ico.mp hd
    have h := bound f hf d (hs.trans lo) (by omega) (w d) pwgt
      (fun x hx => hw d x (mem_monic_layer.mp hx).1)
      (fun x _ => by unfold pwgt; split <;> norm_num)
    have E : bilinearSum f shift n d (w d) pwgt = realPrimeLayer f shift n d (w d) :=
      prime_mask f shift n d (w d)
    rwa [E] at h
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum point).trans
  rw [sum_const, nsmul_eq_mul]
  have card : ((Ico s z).card : ℝ) ≤ (n : ℝ) := by
    rw [Nat.card_Ico]
    exact_mod_cast (show z-s ≤ n by omega)
  exact (mul_le_mul_of_nonneg_right card (by positivity)).trans_eq (by field_simp)

end
end SuperPolyChar2.Part62
