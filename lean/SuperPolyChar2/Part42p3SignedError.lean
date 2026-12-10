import SuperPolyChar2.Part42k0AxisCertificate
import SuperPolyChar2.Part42m2WitnessErrors

/-! # Exponential size of the signed local error throughout the quarter band -/
namespace SuperPolyChar2.Part42p
open Filter Char2Chowla.Part27a1
open scoped Topology
private abbrev F := ZMod 2

/-- The constants apply to a whole family of projected degrees, shifts and
pairs of short slopes. The squarefull estimate uses the actual margin d-B. -/
theorem signed_error_eventually (S : ℕ) (hS : 40000≤S) :
    ∃ a : ℝ, 0<a ∧ ∀ᶠ n : ℕ in atTop, ∀ A B d r t J D : ℕ,
      A+B≤n → n≤A+B+1 → 4*B≤A+B → r≤n → d≤n → A+r≤2*d+1 →
      n≤2*S*r → r≤J → r≤t → D≤r+3*B+n →
      16*(5122*(2:ℝ)^(-(J:ℤ)))^((2048:ℝ)⁻¹) +
        (((d+B)/t:ℕ):ℝ)^2*(((D/t:ℕ):ℝ)*((2:ℝ)^t)⁻¹ +
          2*(Part42m.squarefullError F d B r+((2:ℝ)^r)⁻¹)) ≤
        100*(n:ℝ)^3*(2:ℝ)^(-a*n) := by
  let a := 1/(8192*(S:ℝ))
  have hs : 0<(S:ℝ) := by exact_mod_cast (by omega : 0<S)
  have ha : 0<a := by dsimp only [a]; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Part42m.squarefull_quarter_rate (K:=F) (2*S) (by omega))
  refine ⟨a,ha,?_⟩
  filter_upwards [eventually_ge_atTop (N+2)] with n hn A B d r t J D hsum hsum' hband hrn hdn hpar hlin hJ ht hD
  let W := (2:ℝ)^(-a*n)
  have hW : 0≤W := Real.rpow_nonneg (by norm_num) _
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast (by omega : 1≤n)
  have hlin' : (n:ℝ)≤2*(S:ℝ)*r := by exact_mod_cast hlin
  have har : a*(n:ℝ)≤(r:ℝ)/2048 := by
    dsimp only [a]
    field_simp
    linarith only [hlin',mul_nonneg hs.le (Nat.cast_nonneg (α:=ℝ) r)]
  have hs₀ := hN (A+B) (by omega) A B d r r rfl hband hpar (hsum.trans hlin)
  rw [show qK F=2 by decide,Nat.cast_ofNat,max_eq_left (by omega : 16≤2*S)] at hs₀
  have he : Part42m.squarefullError F d B r≤W := by
    apply hs₀.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    dsimp only [a]
    push_cast
    field_simp
    have hy : (n:ℝ)≤2*((A:ℝ)+B) := by exact_mod_cast (by omega : n≤2*(A+B))
    nlinarith only [hy,Nat.cast_nonneg (α:=ℝ) n]
  have powers (u : ℕ) (hu : r≤u) : ((2:ℝ)^u)⁻¹≤W := by
    rw [← one_div,Part41k.inv_nat_pow (2:ℝ) (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hh : (r:ℝ)≤u := by exact_mod_cast hu
    linarith only [har,hh,Nat.cast_nonneg (α:=ℝ) r]
  have leaf : (5122*(2:ℝ)^(-(J:ℤ)))^((2048:ℝ)⁻¹) ≤ 2*W := by
    apply (Part42k.terminal_exp (by norm_num : (0:ℝ)<2) J).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [show W=Real.exp (Real.log 2*(-a*n)) by dsimp [W];rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]]
    apply Real.exp_le_exp.mpr
    have hj : (r:ℝ)≤J := by exact_mod_cast hJ
    have hin : a*n≤(J:ℝ)/2048 := by linarith only [har,hj]
    have hl := mul_le_mul_of_nonneg_left hin (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
    linarith only [hl]
  have hD' : ((D/t:ℕ):ℝ)≤5*(n:ℝ) := by exact_mod_cast ((Nat.div_le_self D t).trans (show D≤5*n by omega))
  have hm : (((d+B)/t:ℕ):ℝ)≤2*(n:ℝ) := by exact_mod_cast ((Nat.div_le_self (d+B) t).trans (show d+B≤2*n by omega))
  have bad : ((D/t:ℕ):ℝ)*((2:ℝ)^t)⁻¹ + 2*(Part42m.squarefullError F d B r+((2:ℝ)^r)⁻¹) ≤ 9*n*W := by
    linarith only [mul_le_mul hD' (powers t ht) (by positivity) (by positivity),he,powers r (le_refl _),
      mul_le_mul_of_nonneg_right hn1 hW]
  have hpos : 0≤9*(n:ℝ)*W := by positivity
  have hh := (mul_le_mul_of_nonneg_left bad (sq_nonneg (((d+B)/t:ℕ):ℝ))).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2) hpos)
  have extra := mul_le_mul_of_nonneg_right (one_le_pow₀ hn1 (n:=3)) hW
  change _ ≤ 100*(n:ℝ)^3*W
  nlinarith only [leaf,hh,extra,mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3) hW]

end SuperPolyChar2.Part42p
