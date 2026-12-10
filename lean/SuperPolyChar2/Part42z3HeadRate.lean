import SuperPolyChar2.Part42q6NarrowAbsorption

/-! # A linear cutoff for the Liouville square roots on narrow marked fibres -/
namespace SuperPolyChar2.Part42z
open Filter
open scoped Topology

/-- The loss from summing the two short square roots, as well as the two
unweighted truncation tails, is exponential in the original degree. -/
theorem head_and_tail_rate_base (q : ℝ) (hq : 1≤q) (S : ℕ) (hS : 40000≤S) :
    ∀ᶠ n : ℕ in atTop, ∀ A B r : ℕ, A+B≤n → n≤A+B+1 → 20*B≤n →
      n≤2*S*r → 20000*r≤n →
      let j := r/32768
      ((2*q^j)^2 * (2*Real.exp (-(Real.log q)*(r:ℝ)/2048)) +
        4*(2*(q^j)⁻¹+2*q^(((A+B+1)/2:ℕ):ℝ)/q^A)) ≤
        24*q^(-(1/(131072*(S:ℝ)))*(n:ℝ)) := by
  have hq0 : 0<q := zero_lt_one.trans_le hq
  have hS' : 0 < (S:ℝ) := by exact_mod_cast (by omega : 0<S)
  filter_upwards [eventually_ge_atTop ((2*S)*65536+100)] with n hn A B r hAB hAB' hB hrl hrs j
  have hr : 65536 ≤ r := Nat.le_of_mul_le_mul_left ((Nat.le_add_right ((2*S)*65536) 100).trans (hn.trans hrl)) (by omega)
  have hlow : r≤65536*j := by dsimp [j];omega
  have hhigh : 32768*j≤r := by dsimp [j];omega
  have hn' : (n:ℝ)≤2*(S:ℝ)*r := by exact_mod_cast hrl
  have hl : (r:ℝ)≤65536*(j:ℝ) := by exact_mod_cast hlow
  have hh : 32768*(j:ℝ)≤r := by exact_mod_cast hhigh
  let u := 1/(131072*(S:ℝ))
  let W := q^(-u*(n:ℝ))
  have hu : u*(n:ℝ) ≤ (r:ℝ)/65536 := by
    dsimp [u];field_simp; nlinarith only [hn']
  have rate {x : ℝ} (hx : u*n ≤ x) : q^(-x) ≤ W := by
    exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)
  have hj : (q^j)⁻¹ ≤ W := by
    rw [←one_div,Part41k.inv_nat_pow q hq0]
    exact rate (by linarith)
  let k := (A+B+1)/2
  have hk : k+r≤A := by dsimp [k];omega
  have hkd : (k:ℝ)+(r:ℝ)≤A := by exact_mod_cast hk
  have hk' : q^(k:ℝ)/q^A ≤ W := by
    rw [←Real.rpow_natCast q A,←Real.rpow_sub hq0]
    exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)
  have hroot : (2*q^j)^2 * (2*Real.exp (-(Real.log q)*(r:ℝ)/2048)) ≤ 8*W := by
    rw [show Real.exp (-(Real.log q)*(r:ℝ)/2048) = q^(-(r:ℝ)/2048) by
      rw [Real.rpow_def_of_pos hq0]; congr 1;ring]
    rw [mul_pow,←pow_mul,←Real.rpow_natCast q (j*2)]
    have hpow : q^((j*2:ℕ):ℝ)*q^(-(r:ℝ)/2048) ≤ W := by
      rw [←Real.rpow_add hq0]
      apply Real.rpow_le_rpow_of_exponent_le hq
      push_cast;linarith
    nlinarith only [hpow]
  change _ ≤ 24*W
  change _ + 4*(2*(q^j)⁻¹+2*q^(k:ℝ)/q^A) ≤ _
  rw [mul_div_assoc 2 (q^(k:ℝ)) (q^A)]
  linarith only [hroot,hj,hk']

/-- The loss from summing the two short square roots, as well as the two
unweighted truncation tails, is exponential in the original degree. -/
theorem head_and_tail_rate (S : ℕ) (hS : 40000≤S) :
    ∀ᶠ n : ℕ in atTop, ∀ A B r : ℕ, A+B≤n → n≤A+B+1 → 20*B≤n →
      n≤2*S*r → 20000*r≤n →
      let j := r/32768
      ((2*(2:ℝ)^j)^2 * (2*Real.exp (-(Real.log 2)*(r:ℝ)/2048)) +
        4*(2*((2:ℝ)^j)⁻¹+2*(2:ℝ)^(((A+B+1)/2:ℕ):ℝ)/(2:ℝ)^A)) ≤
        24*(2:ℝ)^(-(1/(131072*(S:ℝ)))*(n:ℝ)) :=
  head_and_tail_rate_base 2 (by norm_num) S hS

/-- Combine the two independently normalized errors at one exponent. -/
theorem combine_pair_error_base (q : ℝ) (hq : 1≤q) {n : ℕ} (hn : 1≤n) {a u L E D T R : ℝ}
    (hL : L≤E+D+T) (hT : E+T≤24*q^(-a*n)) (hR : 0≤R)
    (hD : R+D≤5300*(n:ℝ)^5*q^(-u*n)) :
    L≤5324*(n:ℝ)^5*q^(-(min u a)*n) := by
  let W := q^(-(min u a)*n)
  have hW : 0≤W := Real.rpow_nonneg (zero_le_one.trans hq) _
  have ha : q^(-a*n) ≤ W := Real.rpow_le_rpow_of_exponent_le hq
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..)) (Nat.cast_nonneg _))
  have hu : q^(-u*n) ≤ W := Real.rpow_le_rpow_of_exponent_le hq
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (Nat.cast_nonneg _))
  have h1 : 1≤(n:ℝ)^5 := one_le_pow₀ (by exact_mod_cast hn)
  have hd := hD.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  have ht := hT.trans (mul_le_mul_of_nonneg_left ha (by norm_num))
  change L≤5324*(n:ℝ)^5*W
  nlinarith only [hL,ht,hR,hd,mul_le_mul_of_nonneg_right h1 hW]

/-- Combine the two independently normalized errors at one exponent. -/
theorem combine_pair_error {n : ℕ} (hn : 1≤n) {a u L E D T R : ℝ}
    (hL : L≤E+D+T) (hT : E+T≤24*(2:ℝ)^(-a*n)) (hR : 0≤R)
    (hD : R+D≤5300*(n:ℝ)^5*(2:ℝ)^(-u*n)) :
    L≤5324*(n:ℝ)^5*(2:ℝ)^(-(min u a)*n) :=
  combine_pair_error_base 2 (by norm_num) hn hL hT hR hD

end SuperPolyChar2.Part42z
