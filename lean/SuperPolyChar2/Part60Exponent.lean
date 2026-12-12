import SuperPolyChar2.Part59TraceBudget

/-!
# Uniform estimates for the two ranges of the marked divisor

The progression range needs at least 3n/100 free coefficients after taking
the two extra residues. The remaining range has length above 53n/150.
-/

namespace SuperPolyChar2.Part60
open Finset Part59
noncomputable section

theorem ap_certificate : (81 : ℕ)^100 < 8192^49 := by decide +kernel
theorem deep_certificate : (87 : ℕ)^280 < 8192^139 := by decide +kernel
theorem slice_certificate :
    (42 : ℕ)^131 * 22^2030 < 87^131 * 21^2030 := by decide +kernel

theorem ap_saving {q : ℝ} {n m : ℕ} (hq : 8192 ≤ q) (hm : 3*n ≤ 100*m) :
    (81:ℝ)^m * q ^ (-(m:ℝ)/2) ≤ (q^(-(3:ℝ)/10000))^n := by
  have hq0 : 0 < q := by linarith
  have h81 : (81:ℝ) ≤ q ^ (49/100 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (100 : ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast hq0.le,
      show (49/100:ℝ) * (↑(100:ℕ)) = (↑(49:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans (by exact_mod_cast ap_certificate.le :
      (81:ℝ)^100 ≤ 8192^49) (pow_le_pow_left₀ (by norm_num) hq _)
  have hm' : (3:ℝ)*n ≤ 100*m := by exact_mod_cast hm
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h81 m)
    (by positivity)).trans
  rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_add hq0, ← Real.rpow_mul_natCast hq0.le]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  linarith

theorem deep_saving {q : ℝ} (hq : 8192 ≤ q) : 87 ≤ q ^ (139/280:ℝ) := by
  have hq0 : 0 < q := by linarith
  apply le_of_pow_le_pow_left₀ (by decide : (280:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast hq0.le,
    show (139/280:ℝ) * (↑(280:ℕ)) = (↑(139:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  exact le_trans (by exact_mod_cast deep_certificate.le :
    (87:ℝ)^280 ≤ 8192^139) (pow_le_pow_left₀ (by norm_num) hq _)

theorem deep_support {n L R i r : ℕ} (hL : 53*n ≤ 150*L)
    (hR : R ≤ n+L) (hr : 1000*r ≤ n) (hi : survives L r i) :
    131*n ≤ 1500*(i+2) ∧ 131*R ≤ 2030*(i+2) := by
  unfold survives at hi
  omega

theorem slice_radius : (42 : ℝ)^131 * (22/21)^2030 ≤ 87^131 := by
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < 21^2030)]
  exact_mod_cast slice_certificate.le

theorem deep_cost {R p : ℕ} (h : 131*R ≤ 2030*p) :
    (42 : ℝ)^p * (22/21)^R ≤ 87^p := by
  apply le_of_pow_le_pow_left₀ (by decide : (131 : ℕ) ≠ 0) (by positivity)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
    Nat.mul_comm p 131, Nat.mul_comm R 131]
  calc
    _ ≤ (42:ℝ)^(131*p) * (22/21)^(2030*p) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by positivity)
    _ = ((42:ℝ)^131 * (22/21)^2030)^p := by rw [mul_pow, pow_mul, pow_mul]
    _ ≤ (87^131 : ℝ)^p := pow_le_pow_left₀ (by positivity) slice_radius p
    _ = _ := (pow_mul _ _ _).symm

theorem deep_budget {q : ℝ} {n R L r : ℕ} (hq : 8192 ≤ q)
    (h4 : 4 ≤ R) (hL : 53*n ≤ 150*L) (hR : R ≤ n+L) (hr : 1000*r ≤ n) :
    traceBudget q 4 R L r ≤
      ((L:ℝ)+1) * q ^ ((L:ℝ)+1 - 3*(n:ℝ)/10000) := by
  have hq0 : 0 < q := by linarith
  let U := q ^ ((L:ℝ)+1 - 3*(n:ℝ)/10000)
  have step (i : ℕ) (hi : i ∈ range (L+1)) :
      (if survives L r i then coeffCap 4 R i * Real.sqrt q ^ (2*L-i) else 0) ≤ U := by
    split
    · rename_i hs
      obtain ⟨hn, hc⟩ := deep_support hL hR hr hs
      have hw : (43/42:ℝ)^2 * 42^i * (22/21)^R ≤ 87^(i+2) := by
        apply le_trans _ (deep_cost hc)
        rw [pow_add, mul_comm ((42:ℝ)^i)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num : (43/42:ℝ)^2 ≤ 42^2) (by positivity))
          (by positivity)
      have hn' : (131:ℝ)*n ≤ 1500*((i:ℝ)+2) := by exact_mod_cast hn
      rw [weight_identity hq0 (Nat.le_of_lt_succ (mem_range.mp hi))]
      calc
        _ ≤ (q^(139/280:ℝ))^(i+2) * (q^L*q^(-(i:ℝ)/2)) :=
          mul_le_mul_of_nonneg_right (((coeffCap_le h4).trans hw).trans
            (pow_le_pow_left₀ (by positivity) (deep_saving hq) _)) (by positivity)
        _ ≤ U := by
          rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_natCast q L,
              ← Real.rpow_add hq0, ← Real.rpow_add hq0]
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          push_cast
          linarith [Nat.cast_nonneg (α:=ℝ) n]
    · exact Real.rpow_nonneg hq0.le _
  calc
    _ ≤ ∑ _i ∈ range (L+1), U := sum_le_sum step
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

end
end SuperPolyChar2.Part60
