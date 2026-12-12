import SuperPolyChar2.Part62MarkFinite

/-!
# Error budgets for positive marks

The loss of each fractional mark is paid for at the lower degree cutoff.
The same tail estimate applies to the two one-sided prime replacements
and to the fractional Buchstab identity.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter UniqueFactorizationMonoid Part36b1b
open Part46a Part46f Part46g Part46h Part46h1 Part49a Part49b
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section

theorem mark_tail {n s : ℕ} (hn : 8 ≤ n) (hs : cut n ≤ s)
    (hp : ((n : ℝ)+1)^10 ≤ (2 : ℝ)^(cut n / (0+1))) :
    squareTail K s ≤ 1 / (n : ℝ)^7 := by
  have np : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have two : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have pay : 2 * (n : ℝ)^7 ≤ 2^s := by
    calc
      _ ≤ (n : ℝ)^7 * n := by
        rw [mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left two (by positivity)
      _ = (n : ℝ)^8 := by ring
      _ ≤ ((n : ℝ)+1)^8 := pow_le_pow_left₀ np.le (by linarith) _
      _ ≤ ((n : ℝ)+1)^10 := pow_le_pow_right₀ (by linarith) (by decide)
      _ ≤ _ := hp.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have q : (qK K : ℝ) = 2 := by norm_num [K, qK, ZMod.card]
  have eq : ((2 : ℝ)^s)⁻¹ / (1 - (2 : ℝ)⁻¹) = 2 / (2 : ℝ)^s := by
    rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, div_inv_eq_mul, mul_comm, div_eq_mul_inv]
  rw [squareTail, q, inv_pow, eq, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact pay

private theorem power_allowance {n : ℕ} (hn : 8 ≤ n) :
    7 * ((2 : ℝ)^n / (n : ℝ)^7) ≤ (2 : ℝ)^n / (n : ℝ)^5 := by
  have h8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n : ℝ) := by linarith
  have aux : (7 : ℝ) ≤ (n : ℝ)^2 := by nlinarith
  calc
    _ ≤ (n : ℝ)^2 * ((2 : ℝ)^n / (n : ℝ)^7) :=
      mul_le_mul_of_nonneg_right aux (by positivity)
    _ = _ := by field_simp

private theorem short_error {n : ℕ} (hn : 8 ≤ n) {x y z tail : ℝ}
    (h : |x - y - z| ≤ (2 : ℝ)^n * tail)
    (hz : |z| ≤ (2 : ℝ)^n / (n : ℝ)^7) (htail : tail ≤ 1 / (n : ℝ)^7) :
    |x - y| ≤ (2 : ℝ)^n / (n : ℝ)^5 := by
  have he : |x - y - z| ≤ (2 : ℝ)^n / (n : ℝ)^7 :=
    h.trans ((mul_le_mul_of_nonneg_left htail (by positivity)).trans_eq (by ring))
  have nn : 0 ≤ (2 : ℝ)^n / (n : ℝ)^7 := by positivity
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp he, abs_le.mp hz, power_allowance hn, nn]

theorem mark_sieve_error {n : ℕ} (hn : 8 ≤ n) {x y z t ratio tail : ℝ}
    (h : |x - (y - z + t)| ≤ (1 + ratio) * (2 : ℝ)^n * tail)
    (hz : |z| ≤ (2 : ℝ)^n / (n : ℝ)^7)
    (ht : |t| ≤ (2 : ℝ)^n / (n : ℝ)^7)
    (hr : 0 ≤ ratio) (hr' : ratio ≤ 4) (htail : tail ≤ 1 / (n : ℝ)^7) :
    |x - y| ≤ (2 : ℝ)^n / (n : ℝ)^5 := by
  have he : |x - (y - z + t)| ≤ 5 * ((2 : ℝ)^n / (n : ℝ)^7) := by
    apply h.trans
    calc
      _ ≤ (1 + ratio) * (2 : ℝ)^n * (1 / (n : ℝ)^7) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      _ = (1 + ratio) * ((2 : ℝ)^n / (n : ℝ)^7) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp he, abs_le.mp hz, abs_le.mp ht, power_allowance hn]

/-- Uniform replacement of the first rough factor by a prime. The other
factor can carry a completely arbitrary real weight bounded by one. -/
theorem mark_prime_replace (ht : ThirdBound) :
    ∀ᶠ n : ℕ in atTop, 8 ≤ n → ((n : ℝ)+1)^10 ≤ (2 : ℝ)^(cut n / (0+1)) →
      ∀ f : Pol → ℤ, SignFn f → ∀ j s : ℕ, 0 < j → j ≤ n → cut n ≤ s →
      s ≤ j/2+1 → 3*(j/2)+cut n ≤ n →
      ∀ v : Pol → ℝ, (∀ a, |v a| ≤ 1) →
      |shiftSum f n j (rwgt s) v - shiftSum f n j pwgt v| ≤
        (2 : ℝ)^n / (n : ℝ)^5 := by
  filter_upwards [mark_rows ht] with n rows
  intro hn hp f hf j s jp jn hs htop hgap v hv
  have layer := rows f hf s (j/2+1) hs (by omega) (by omega)
    (fun d => markLong (j-d) (cofactorWeight d) v)
    (fun d _ hx => markLong_le _ (mark_cofactor_bound d) hv hx)
  exact short_error hn (mark_separate hf hv jp jn htop) layer (mark_tail hn hs hp)

end
end SuperPolyChar2.Part62
