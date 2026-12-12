import SuperPolyChar2.Part62GapWide

/-!
# Polynomial decay in the logarithmic gap window

The wide and narrow estimates have a common numerical input: the square
of the logarithmic cutoff exponent divided by the fixed block constant
pays for a prescribed power of the total degree.
-/

namespace SuperPolyChar2.Part62

open Filter Polynomial Part40d Part44x Part45w Char2Chowla.Part27a1
open scoped Classical Topology

private theorem gap_shift_degree : shift.natDegree = 2 := by
  unfold shift
  rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]

private theorem gap_shift_nonzero : shift ≠ 0 := by
  intro h
  have := gap_shift_degree
  simp [h] at this

private theorem gap_two_terms {N : ℝ} (hN : 2 ≤ N) (p : ℕ) :
    1/N^(p+1) + 1/N^(p+1) ≤ 1/N^p := by
  have np : 0 < N := by linarith
  rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem gap_pay_coefficient {N C : ℝ} {p L : ℕ}
    (hN : 2 ≤ N) (hc : 64*(C+16) ≤ N) (pay : N^(p+5) ≤ (2:ℝ)^L) :
    16*(4*(C+16)*N^3/(2:ℝ)^L) ≤ 1/N^(p+1) := by
  have np : 0 < N := by linarith
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ = 64*(C+16)*N^(p+4) := by rw [pow_add,pow_succ]; ring
    _ ≤ N*N^(p+4) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = N^(p+5) := by rw [← pow_succ']
    _ ≤ _ := pay

private theorem gap_pay_small {n d p : ℕ} (hd : cut n ≤ d)
    (pay : ((n:ℝ)+1)^(p+1) ≤ (2:ℝ)^(cut n/67108864)) :
    (2:ℝ)^(-(d:ℝ)/2) ≤ 1/((n:ℝ)+1)^(p+1) := by
  have hnat : 2*(cut n/67108864) ≤ d := by omega
  have hr : ((cut n/67108864:ℕ):ℝ) ≤ (d:ℝ)/2 := by
    have h : 2*((cut n/67108864:ℕ):ℝ) ≤ (d:ℝ) := by exact_mod_cast hnat
    linarith
  rw [neg_div,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),one_div]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  apply pay.trans
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hr

private theorem gap_quarter_power {c : ℝ} (hc : 0 < c) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, (2:ℝ)^(-c*(n:ℝ)) ≤ 1/((n:ℝ)+1)^(p+1) := by
  have H := Part41k.absorb_q_polynomial (q:=2) (C:=(2:ℝ)^(p+1)) (by norm_num)
    hc (by positivity) (p+1)
  filter_upwards [H,eventually_ge_atTop 1] with n h hn
  simp only [neg_zero,zero_mul,Real.rpow_zero] at h
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1)
      (by linarith : (n:ℝ)+1 ≤ 2*n) (p+1)).trans_eq (mul_pow (2:ℝ) (n:ℝ) _))
    (by positivity)).trans h

private theorem gap_narrow_one {f : Pol → ℤ} (base : FieldQuarter f (1/36)) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → 9*d ≤ 2*n → cut n ≤ d →
      ((n:ℝ)+1)^(p+1) ≤ (2:ℝ)^(cut n/67108864) →
      ∀ α β : Pol → ℂ, (∀ a, ‖α a‖ ≤ 1) → (∀ b, ‖β b‖ ≤ 1) →
        ‖weightedShift f shift (n-d) d α β‖ ≤ 1/((n:ℝ)+1)^p := by
  obtain ⟨c,hc,estimate⟩ := base
  filter_upwards [estimate,gap_quarter_power hc p,eventually_ge_atTop 3] with n h exp hn
  intro d hdp hsmall hcut paid α β hα hβ
  have hr : (d:ℝ) ≤ (1/4 - 1/36)*(n:ℝ) := by
    have hr' : 9*(d:ℝ) ≤ 2*n := by exact_mod_cast hsmall
    linarith
  have main := h (n-d) d hdp hr shift
    (Or.inl ⟨by omega,gap_shift_nonzero,by rw [gap_shift_degree]; omega⟩) α β hα hβ
  have hq : qK K = 2 := by simp [qK,K,ZMod.card]
  rw [hq,Nat.cast_ofNat] at main
  have npos : (3:ℝ) ≤ n := by exact_mod_cast hn
  exact main.trans ((add_le_add (gap_pay_small hcut paid) exp).trans
    (gap_two_terms (by linarith) p))

private theorem gap_wide_power {n d p : ℕ} (hwide : 2*n ≤ 9*d)
    (hd : 3*d + cut n ≤ n) (hN : 2 ≤ (n:ℝ)+1)
    (hc : 64*(Part45ae.markConstant K+16) ≤ (n:ℝ)+1)
    (paid : ((n:ℝ)+1)^(p+5) ≤ (2:ℝ)^(cut n/67108864))
    (f : Pol → ℤ) (hf : SignFn f) (α β : Pol → ℂ)
    (hα : ∀ a, ‖α a‖ ≤ 1) (hβ : ∀ b, ‖β b‖ ≤ 1) :
    ‖weightedShift f shift (n-d) d α β‖ ≤ 1/((n:ℝ)+1)^p := by
  let g := n-3*d
  have hgap : cut n ≤ g := by dsimp [g]; omega
  have np : 1 ≤ (n:ℝ)+1 := by linarith
  have hbase : (n:ℝ)+1 ≤ (2:ℝ)^(cut n/67108864) := by
    apply le_trans _ paid
    simpa only [pow_one] using pow_le_pow_right₀ np (show 1 ≤ p+5 by omega)
  have big : 67108864 ≤ cut n := by
    by_contra! h
    rw [Nat.div_eq_of_lt h,pow_zero] at hbase
    linarith
  have room : n ≤ 2^(3*g/20) := by
    have hnat : n+1 ≤ 2^(cut n/67108864) := by exact_mod_cast hbase
    exact (Nat.le_succ _).trans (hnat.trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have main := gap_wide (show n-d+d=n by omega) (show 3*d+g=n by dsimp [g]; omega)
    hwide (big.trans hgap) room gap_shift_nonzero gap_shift_degree.le f hf α β hα hβ
  have htail : ((n:ℝ)+1)^(p+1) ≤ (2:ℝ)^(g/400) :=
    (pow_le_pow_right₀ np (by omega : p+1 ≤ p+5)).trans
      (paid.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  have hcore : ((n:ℝ)+1)^(p+5) ≤ (2:ℝ)^(subcut g/2) :=
    paid.trans (pow_le_pow_right₀ (by norm_num) (by unfold subcut; omega))
  exact main.trans ((add_le_add (one_div_le_one_div_of_le (by positivity) htail)
    (gap_pay_coefficient hN hc hcore)).trans (gap_two_terms hN p))

/-- Both degree bands use the same integer cutoff. This intermediate
form isolates the single power comparison supplied by the common schedule. -/
theorem gap_unit_weights (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^(p+5) ≤ (2:ℝ)^(cut n/67108864) →
      ∀ f : Pol → ℤ, SignFn f → ∀ d : ℕ, cut n ≤ d → 3*d+cut n ≤ n →
        ∀ α β : Pol → ℂ, (∀ a, ‖α a‖ ≤ 1) → (∀ b, ‖β b‖ ≤ 1) →
          ‖weightedShift f shift (n-d) d α β‖ ≤ 1/((n:ℝ)+1)^p := by
  have μ := gap_narrow_one (f:=muK) (field_mobius_quarter (by norm_num)) p
  have liou := gap_narrow_one (f:=lambdaK) (field_liouville_quarter (by norm_num)) p
  have large := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (64*(Part45ae.markConstant K+16)))
  filter_upwards [μ,liou,large,eventually_ge_atTop 1] with n hμ hlam hc hn
  intro paid f hf d hcut hd
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hN : 2 ≤ (n:ℝ)+1 := by linarith
  by_cases hwide : 2*n ≤ 9*d
  · exact gap_wide_power hwide hd hN (hc.trans (by linarith)) paid f hf
  have hdpos : 1 ≤ d := by
    by_contra! h
    rw [show cut n = 0 by omega,Nat.zero_div,pow_zero] at paid
    have hle := (pow_le_pow_right₀ (by linarith : 1 ≤ (n:ℝ)+1)
      (by omega : 1 ≤ p+5)).trans paid
    rw [pow_one] at hle
    linarith
  have small : ((n:ℝ)+1)^(p+1) ≤ (2:ℝ)^(cut n/67108864) :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ (n:ℝ)+1) (by omega : p+1 ≤ p+5)).trans paid
  rcases hf with rfl|rfl
  · exact hμ d hdpos (by omega) hcut small
  · exact hlam d hdpos (by omega) hcut small

end SuperPolyChar2.Part62
