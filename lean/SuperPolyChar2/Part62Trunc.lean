import SuperPolyChar2.Part62Schedule
import SuperPolyChar2.Part62MarkRows

/-!
# Truncating the roughness weights on both divisor factors

The two factors range over independent full monic layers. The absolute
error of their product is bounded by the two individual errors and
their product, without a sign condition on the truncated weights.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter Part46a Part46f Part46i Char2Chowla.Part27a1
open scoped Classical Topology

section General

variable {F : Type*} [Field F] [Fintype F]
attribute [local instance] fintypeMonicDegK

private theorem trunc_monic_error (s k j : ℕ) :
    (∑ A ∈ monics F j,
      |roughWeight F s k A - (if Rough s A then (1:ℝ) else 0)|) ≤
      (qK F:ℝ)^j * (primeMass F s)^k / k.factorial := by
  rw [monics, Finset.sum_image (fun _ _ _ _ he => Subtype.ext he)]
  simpa only [abs_sub_comm (roughWeight F s k _)] using rough_weight_L1 F s k j

private theorem trunc_card (j : ℕ) : (monics F j).card = qK F ^ j := by
  rw [monics,card_image_of_injective _ Subtype.val_injective,card_univ,card_monicDegK]

end General

private noncomputable def truncErr (n : ℕ) (A : Pol) :=
  |approx n A - rwgt (screen n) A|

private theorem trunc_single {n : ℕ} (hn : RangeData n)
    (pay : (3 * (1+Real.log n))^(depth n) / ((depth n).factorial : ℝ) ≤
      1 / ((n:ℝ)+1)^6) (j : ℕ) :
    (∑ A ∈ monics K j, truncErr n A) ≤ (2:ℝ)^j * (1/((n:ℝ)+1)^6) := by
  have hs : 0 < screen n := lt_of_le_of_lt (Nat.zero_le _) hn.mid
  have hsR : 0 < (screen n:ℝ) := by exact_mod_cast hs
  have hsn : (screen n:ℝ) ≤ n := by exact_mod_cast hn.small.trans (Nat.div_le_self _ _)
  have hlog := Real.log_le_log hsR hsn
  have hnn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := hn.big; omega)
  have hm : primeMass K (screen n) ≤ 3*(1+Real.log n) :=
    (prime_mass_le_log K hs).trans (by linarith [Real.log_nonneg hnn])
  have hpos : 0 ≤ primeMass K (screen n) := by unfold primeMass; positivity
  have hcost := (div_le_div_of_nonneg_right (pow_le_pow_left₀ hpos hm (depth n))
    (by positivity : 0 ≤ ((depth n).factorial:ℝ))).trans pay
  have he := trunc_monic_error (F:=K) (screen n) (depth n) j
  have hq : qK K = 2 := by simp [qK,K,ZMod.card]
  rw [hq,Nat.cast_ofNat,mul_div_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_left hcost (by positivity))

private theorem trunc_product {a b x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |a*b-x*y| ≤ |a-x| * |b-y| + |a-x| + |b-y| := by
  rw [show a*b-x*y = (a-x)*(b-y) + (a-x)*y + x*(b-y) by ring]
  apply (abs_add_le ..).trans
  apply add_le_add
  · apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hy)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hx

private theorem trunc_point (n j : ℕ) (G : Pol) :
    |layerSum j (approx n) G - layerSum j (rwgt (screen n)) G| ≤
      markLong j (truncErr n) (truncErr n) G +
      markLong j (truncErr n) (fun _ => 1) G +
      markLong j (fun _ => 1) (truncErr n) G := by
  have eq (w : Pol → ℝ) : layerSum j w G = markLong j w w G := by
    simp only [layerSum, markLong, sum_filter]
  have le (x : Pol) : |rwgt (screen n) x| ≤ 1 := by
    unfold rwgt
    split <;> norm_num
  rw [eq,eq]
  unfold markLong
  rw [← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro B _
  rw [mul_one,one_mul]
  exact trunc_product (le _) (le _)

private theorem trunc_mass {n j : ℕ} (hj : j ≤ n) (u v : Pol → ℝ) :
    (∑ G ∈ monics K n, markLong j u v G) =
      (∑ B ∈ monics K j, u B) * (∑ C ∈ monics K (n-j), v C) := by
  have h := markLong_sum (Nat.add_sub_of_le hj) u v (fun _ => 1)
  rw [sum_mul]
  simpa only [mul_one,mul_sum] using h

private theorem trunc_ones (j : ℕ) :
    (∑ _ ∈ monics K j, (1:ℝ)) = (2:ℝ)^j := by
  rw [sum_const,nsmul_eq_mul,trunc_card, Nat.cast_pow,mul_one]
  simp [qK,K,ZMod.card]

private theorem trunc_cost {n : ℕ} (hn : 2 ≤ n) :
    let ε := 1 / ((n:ℝ)+1)^6
    ε*ε + ε + ε ≤ 1/(n:ℝ)^5 := by
  intro ε
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have pos : 0 ≤ ε := by unfold ε; positivity
  have small : ε ≤ 1 := by
    unfold ε
    exact div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)
  calc
    _ ≤ ε+ε+ε := by gcongr; exact mul_le_of_le_one_right pos small
    _ = 3/((n:ℝ)+1)^6 := by unfold ε; ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
        show 6 = 5+1 from rfl,pow_succ,mul_comm]
      have hpow : (n:ℝ)^5 ≤ ((n:ℝ)+1)^5 := pow_le_pow_left₀ np.le (by linarith) 5
      have hthree : (3:ℝ) ≤ (n:ℝ)+1 := by linarith
      exact mul_le_mul hpow hthree (by norm_num) (pow_nonneg (by linarith : 0 ≤ (n:ℝ)+1) 5)

/-- The total approximation error is uniform over all divisor degrees,
including the two layers with a constant complementary factor. -/
theorem truncation_error : ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j ≤ n →
    (∑ G ∈ monics K n, |layerSum j (approx n) G - layerSum j (rwgt (screen n)) G|) ≤
      (2:ℝ)^n / (n:ℝ)^5 := by
  filter_upwards [range_data, factorial_pay 6] with n hn pay
  intro j hj
  have h₁ := trunc_single hn pay j
  have h₂ := trunc_single hn pay (n-j)
  have hn₂ : 2 ≤ n := by have := hn.big; omega
  let ε := 1/((n:ℝ)+1)^6
  have hp : 0 ≤ ε := by unfold ε; positivity
  apply (sum_le_sum (fun G _ => trunc_point n j G)).trans
  rw [sum_add_distrib,sum_add_distrib,trunc_mass hj,trunc_mass hj,trunc_mass hj,
    trunc_ones,trunc_ones]
  calc
    _ ≤ (2^j*ε) * (2^(n-j)*ε) + (2^j*ε)*2^(n-j) + 2^j*(2^(n-j)*ε) := by
      have hpos : 0 ≤ ∑ C ∈ monics K (n-j), truncErr n C :=
        sum_nonneg fun _ _ => abs_nonneg _
      exact add_le_add (add_le_add (mul_le_mul h₁ h₂ hpos (by positivity))
        (mul_le_mul_of_nonneg_right h₁ (by positivity)))
        (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ = (2:ℝ)^n * (ε*ε+ε+ε) := by
      rw [show (2:ℝ)^n = (2:ℝ)^j*2^(n-j) by rw [← pow_add,Nat.add_sub_of_le hj]]
      ring
    _ ≤ _ := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (trunc_cost hn₂) (by positivity)

end SuperPolyChar2.Part62
