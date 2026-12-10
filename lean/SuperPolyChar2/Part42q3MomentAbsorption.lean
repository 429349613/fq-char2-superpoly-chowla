import SuperPolyChar2.Part42qBilinearRates

/-! # Finite and asymptotic absorption of the averaged witness errors -/

namespace SuperPolyChar2.Part42q

open Filter
open scoped Topology

/-- If W is the squared-bilinear target scale, the mixed second moment
must be controlled on the fourth power of that scale. The factor Z
simultaneously bounds the inverse witness density and all prefactors. -/
theorem compress_witness_error {p M E G I Z W : ℝ}
    (hp : 0<p) (hp1 : p≤1) (hZ : 1≤Z) (hW : 0≤W) (hW1 : W≤1)
    (hM : 0≤M) (hMZ : M≤Z) (hpZ : 1/p≤Z) (hI : 0<I)
    (hcount : 1/I≤Z*W^2) (_hE : 0≤E) (hEZ : E≤Z*W^4) (hG : G≤Z*W) :
    (G+Real.sqrt (M^4/I+(E+2*p^2*Real.sqrt E)))/p^2 ≤ 3*Z^5*W := by
  have hZ0 := zero_le_one.trans hZ
  have hZ2 := pow_le_pow_right₀ hZ (by decide : 1≤2)
  rw [pow_one] at hZ2
  have hZ3 := pow_le_pow_right₀ hZ (by decide : 1≤3)
  rw [pow_one] at hZ3
  have hZ6 := pow_le_pow_right₀ hZ (by decide : 5≤6)
  have hZ6' := pow_le_pow_right₀ hZ (by decide : 1≤6)
  rw [pow_one] at hZ6'
  have hE' : Real.sqrt E ≤ Z*W^2 := (Real.sqrt_le_iff).mpr ⟨by positivity,by
    rw [mul_pow,←pow_mul]; exact hEZ.trans (mul_le_mul_of_nonneg_right hZ2 (by positivity))⟩
  have hW₂ : W^4 ≤ W^2 := pow_le_pow_of_le_one hW hW1 (by decide)
  have hE₂ := hEZ.trans (mul_le_mul_of_nonneg_left hW₂ hZ0)
  have hI' : M^4/I ≤ Z^5*W^2 := by
    rw [div_eq_mul_one_div]
    exact (mul_le_mul (pow_le_pow_left₀ hM hMZ 4) hcount (by positivity) (by positivity)).trans_eq (by ring)
  have hp2 : p^2 ≤ 1 := (pow_le_pow_left₀ hp.le hp1 2).trans_eq (one_pow _)
  have hi := mul_le_mul hp2 hE' (Real.sqrt_nonneg _) zero_le_one
  have hh : M^4/I+(E+2*p^2*Real.sqrt E) ≤ (2*Z^3*W)^2 := by
    have hpoly : Z^5+3*Z ≤ 4*Z^6 := by linarith only [hZ6,hZ6']
    nlinarith only [hI',hE₂,hi,mul_le_mul_of_nonneg_right hpoly (sq_nonneg W)]
  have hr := (Real.sqrt_le_iff).mpr ⟨show 0≤2*Z^3*W by positivity,hh⟩
  have hnum : G+Real.sqrt (M^4/I+(E+2*p^2*Real.sqrt E)) ≤ 3*Z^3*W := by
    linarith only [hG,hr,mul_le_mul_of_nonneg_right hZ3 hW]
  have hinv : 1/p^2 ≤ Z^2 := by simpa only [div_pow,one_pow] using pow_le_pow_left₀ (by positivity) hpZ 2
  rw [div_eq_mul_one_div]
  exact (mul_le_mul hnum hinv (by positivity) (by positivity)).trans_eq (by ring)

private theorem rate_power {q a : ℝ} (hq : 0<q) (n j : ℕ) :
    (q^(-a*(n:ℝ)))^j = q^(-((j:ℝ)*a)*n) := by
  rw [←Real.rpow_natCast (q^(-a*(n:ℝ))) j,←Real.rpow_mul hq.le]
  congr 1;ring

/-- A strict loss below the minimum of the signed rate, half the axis-count
rate, and one fourth of the mixed-moment rate absorbs all polynomial losses.
The conclusion is an estimate for the squared bilinear norm. -/
theorem absorb_witness_eventually {q C a δ : ℝ} (hq : 1<q) (hC : 1≤C)
    (ha : 0<a) (hδ : δ<a) (P : ℕ) :
    ∀ᶠ n : ℕ in atTop, let Z := C*(n:ℝ)^P
      ∀ p M E G I : ℝ, 0<p → p≤1 → 0≤M → M≤Z → 1/p≤Z → 0<I →
        1/I≤Z*q^(-(2*a)*n) → 0≤E → E≤Z*q^(-(4*a)*n) → G≤Z*q^(-a*n) →
        (G+Real.sqrt (M^4/I+(E+2*p^2*Real.sqrt E)))/p^2 ≤ q^(-δ*n) := by
  have hC0 := zero_lt_one.trans_le hC
  have hq0 := zero_lt_one.trans hq
  filter_upwards [Part41k.absorb_q_polynomial hq hδ (show 0<3*C^5 by positivity) (P*5),
    eventually_ge_atTop 1] with n hpoly hn Z p M E G I hp hp1 hM hMZ hpZ hI hc hE he hg
  let W := q^(-a*(n:ℝ))
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hZ : 1≤Z := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hn')
  have hW : 0≤W := Real.rpow_nonneg hq0.le _
  have hW1 : W≤1 := Real.rpow_le_one_of_one_le_of_nonpos hq.le (by
    nlinarith only [mul_nonneg ha.le (Nat.cast_nonneg n : 0≤(n:ℝ))])
  have h2 : W^2=q^(-(2*a)*n) := by simpa only [Nat.cast_ofNat] using rate_power (a:=a) hq0 n 2
  have h4 : W^4=q^(-(4*a)*n) := by simpa only [Nat.cast_ofNat] using rate_power (a:=a) hq0 n 4
  rw [←h2] at hc
  rw [←h4] at he
  apply (compress_witness_error hp hp1 hZ hW hW1 hM hMZ hpZ hI hc hE he hg).trans
  dsimp only [Z,W]
  rw [mul_pow]
  rw [pow_mul] at hpoly
  linarith only [hpoly]

end SuperPolyChar2.Part42q
