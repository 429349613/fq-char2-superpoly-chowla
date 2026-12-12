import SuperPolyChar2.Part62BadY
import SuperPolyChar2.Part62ZeroCoeff

/-! # Summing the regular and repeated-factor contributions on one row -/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter Part46f Part46h1 Part59 Part36b1b
open scoped Classical Topology

private theorem half_exp_ratio {a b c d : ℕ} (h : a+d+1 ≤ c+b) :
    (2:ℝ)^a / 2^b ≤ ((2:ℝ)^c / 2^d) / 2 := by
  rw [div_div,div_le_div_iff₀ (by positivity) (by positivity),
    ←mul_assoc,←pow_add,←pow_succ,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

/-- In this estimate the exceptional set is counted before using
the trivial bound on its inverse sums. -/
theorem sum_group_majorant {n N u v : ℕ} {D : Pol} (P : Pol → ℝ)
    (h₀ : 1000000 ≤ n) (hd : 999*n ≤ 1000*N)
    (hv : 1000*v ≤ 501*n) (huv : 1000*(u+v) ≤ 1001*n)
    (bad : ((badY n v D).card:ℝ) ≤ (2:ℝ)^v / 2^(n/100))
    (h : ∀ Y ∈ monics K v, |P Y| ≤
      if n < 20*rho (Y*D) then (2:ℝ)^u else (2:ℝ)^(n/3)) :
    (∑ Y ∈ monics K v, |P Y|) ≤ (2:ℝ)^N / 2^(n/200) := by
  have hreg : (2:ℝ)^v * 2^(n/3) ≤ ((2:ℝ)^N / 2^(n/200)) / 2 := by
    rw [←pow_add]
    simpa only [pow_zero, div_one] using
      (half_exp_ratio (a:=v+n/3) (b:=0) (c:=N) (d:=n/200) (by omega))
  have hbad : ((badY n v D).card:ℝ) * (2:ℝ)^u ≤ ((2:ℝ)^N / 2^(n/200)) / 2 := by
    apply (mul_le_mul_of_nonneg_right bad (show 0 ≤ (2:ℝ)^u by positivity)).trans
    rw [div_mul_eq_mul_div,←pow_add]
    exact half_exp_ratio (by omega)
  calc
    _ ≤ ∑ Y ∈ monics K v, ((2:ℝ)^(n/3) +
           if n < 20*rho (Y*D) then (2:ℝ)^u else 0) := by
      apply sum_le_sum
      intro Y hY
      apply (h Y hY).trans
      split
      · exact le_add_of_nonneg_left (by positivity)
      · rw [add_zero]
    _ = (2:ℝ)^v * 2^(n/3) + ((badY n v D).card:ℝ) * (2:ℝ)^u := by
      rw [sum_add_distrib, ←sum_filter, sum_const, sum_const, zero_monics_card]
      simp only [badY, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := by linarith only [hreg,hbad]

theorem sum_common_majorant {n N : ℕ} {J : Pol} (h₀ : 1000000 ≤ n)
    (hj : 1000*J.natDegree ≤ n) (F : Pol → ℝ)
    (h : ∀ g ∈ monicDivisorsK J, F g ≤ (2:ℝ)^N / 2^(n/200)) :
    (∑ g ∈ monicDivisorsK J, F g) ≤ (2:ℝ)^N / 2^(n/400) := by
  have card := zero_divisor_card J
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ (2:ℝ)^N / 2^(n/200))).trans
  rw [←mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm _ ((2:ℝ)^N),mul_assoc,←pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

theorem four_error {n N m l : ℕ} (hn : 1000000 ≤ n) (f z : ℕ → ℕ → ℝ)
    (hz : |four m l z| ≤ (2:ℝ)^N / 2^(n/100))
    (h : ∀ i, (i=m ∨ i=l) → ∀ j, (j=m ∨ j=l) →
      |f i j - z i j| ≤ (2:ℝ)^N / 2^(n/400)) :
    |four m l f| ≤ (2:ℝ)^N / 2^(n/1000) := by
  have a := (abs_le.mp (h m (.inl rfl) m (.inl rfl)))
  have b := (abs_le.mp (h m (.inl rfl) l (.inr rfl)))
  have c := (abs_le.mp (h l (.inr rfl) m (.inl rfl)))
  have d := (abs_le.mp (h l (.inr rfl) l (.inr rfl)))
  have hsmall : (2:ℝ)^N / 2^(n/100) ≤ (2:ℝ)^N / 2^(n/400) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have e := abs_le.mp (hz.trans hsmall)
  have pay : 5 * ((2:ℝ)^N / 2^(n/400)) ≤ (2:ℝ)^N / 2^(n/1000) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
      mul_comm 5, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ (2:ℝ)^3 * 2^(n/1000) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ _ := by rw [←pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold four at e ⊢
  apply le_trans _ pay
  rw [abs_le]
  constructor <;> linarith only [a,b,c,d,e]

end SuperPolyChar2.Part62
