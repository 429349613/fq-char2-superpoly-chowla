import SuperPolyChar2.Part42q3MomentAbsorption

/-! # Large-sieve normalization at linear axis and marker degrees -/

namespace SuperPolyChar2.Part44q

open Filter Part42q
open Char2Chowla.Part27a1
open scoped Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem inverse_Iq {r : ℕ} (hr : 1≤r) :
    0<(Iq K r:ℝ) ∧ 1/(Iq K r:ℝ)≤2*(r:ℝ)*(qK K:ℝ)^(-(r:ℝ)) := by
  have hq : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have h := Iq_lower_bound (K:=K) hr
  have hI : 0<Iq K r := by
    by_contra! hbad
    rw [Nat.eq_zero_of_le_zero hbad,mul_zero,mul_zero] at h
    exact (Nat.not_le_of_lt (Nat.pow_pos (Fintype.card_pos (α:=K)))) h
  have hI' : 0<(Iq K r:ℝ) := by exact_mod_cast hI
  refine ⟨hI',?_⟩
  rw [←Part41k.inv_nat_pow (qK K:ℝ) hq,mul_one_div,
    div_le_div_iff₀ hI' (by positivity),one_mul]
  exact_mod_cast (by simpa only [Nat.mul_assoc] using h : qK K^r≤2*r*Iq K r)

/-- The spectral error has exponent 24/S. The axis variance costs a square
root before the outer bilinear square root. The sole signed quantity is G. -/
theorem wide_moment_eventually {S : ℕ} (hS : 0<S) {C₁ C₂ u : ℝ}
    (h₁ : 0<C₁) (h₂ : 0<C₂) (hu : 0<u) (P : ℕ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n : ℕ in atTop, ∀ r t : ℕ, 1≤r → 1≤t → r≤n → t≤n →
      n≤2*S*r → ∀ E G : ℝ, 0≤E → E≤C₁*(qK K:ℝ)^(-(24/(S:ℝ))*n) →
      G≤C₂*(n:ℝ)^P*(qK K:ℝ)^(-u*n) →
      let p := (Iq K t:ℝ)/(qK K:ℝ)^t
      (G+Real.sqrt ((4:ℝ)^4/(Iq K r:ℝ)+(E+2*p^2*Real.sqrt E)))/p^2 ≤
        (qK K:ℝ)^(-δ*n) := by
  have hq : 1<(qK K:ℝ) := by exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  let a := min u (1/(4*(S:ℝ)))
  let C := 4+C₁+C₂
  let L := P+1
  have hS' : 0<(S:ℝ) := by exact_mod_cast hS
  have ha : 0<a := lt_min hu (by positivity)
  have hCa : 1≤C := by dsimp only [C];linarith only [h₁,h₂]
  have hau : a≤u := min_le_left ..
  have haS : a*(4*(S:ℝ))≤1 := (le_div_iff₀ (by positivity)).mp (min_le_right u _)
  have heS : 4*a≤24/(S:ℝ) := (le_div_iff₀ hS').mpr (by linarith only [haS])
  refine ⟨a/2,by positivity,?_⟩
  filter_upwards [absorb_witness_eventually hq hCa ha
    (show a/2<a by linarith) L,eventually_ge_atTop 1] with n H hn r t hr ht hrn htn hnSr E G hE he hg p
  let Z := C*(n:ℝ)^L
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hnp : 1≤(n:ℝ)^L := one_le_pow₀ hn'
  have hZ (b : ℝ) (hb : 0≤b) (hbc : b≤C) : b≤Z := (le_mul_of_one_le_right hb hnp).trans
    (mul_le_mul_of_nonneg_right hbc (pow_nonneg (Nat.cast_nonneg _) _))
  have h2n : 2*(n:ℝ) ≤ Z := by
    have h₀ : (n:ℝ)≤(n:ℝ)^L := by
      simpa only [pow_one] using pow_le_pow_right₀ hn' (show 1≤L by dsimp [L];omega)
    exact mul_le_mul (by dsimp [C];linarith only [h₁,h₂]) h₀ (Nat.cast_nonneg _) (by linarith only [hCa])
  have hZ4 := hZ 4 (by norm_num) (by dsimp only [C];linarith only [h₁,h₂])
  have hZ1 := hZ C₁ h₁.le (by dsimp only [C];linarith only [h₂])
  have hZ2 : C₂*(n:ℝ)^P ≤ Z := mul_le_mul (by dsimp [C];linarith only [h₁])
    (pow_le_pow_right₀ hn' (Nat.le_succ P)) (by positivity) (zero_le_one.trans hCa)
  obtain ⟨hIr,hInv⟩ := Part44q.inverse_Iq (K:=K) hr
  obtain ⟨hIt,hInvT⟩ := Part44q.inverse_Iq (K:=K) ht
  have hp : 0<p := div_pos hIt (by positivity)
  have hp₁ : p≤1 := by
    apply (div_le_one (by positivity : (0:ℝ)<(qK K:ℝ)^t)).mpr
    have hupper := Iq_upper_bound (K:=K) ht
    exact_mod_cast (Nat.le_mul_of_pos_left _ ht).trans hupper
  have hpZ : 1/p≤Z := by
    change 1/((Iq K t:ℝ)/(qK K:ℝ)^t) ≤ Z
    rw [one_div_div]
    apply (div_le_iff₀ hIt).mpr
    have hl := Iq_lower_bound (K:=K) ht
    have h₂t : 2*(t:ℝ)≤Z := (mul_le_mul_of_nonneg_left (by exact_mod_cast htn) (by norm_num : (0:ℝ)≤2)).trans h2n
    exact (show (qK K:ℝ)^t ≤ 2*(t:ℝ)*(Iq K t:ℝ) by exact_mod_cast (by simpa [Nat.mul_assoc] using hl :
      qK K^t≤2*t*Iq K t)).trans (mul_le_mul_of_nonneg_right h₂t hIt.le)
  have hnSr' : (n:ℝ)≤2*(S:ℝ)*r := by exact_mod_cast hnSr
  have hR : 2*a*(n:ℝ) ≤ r := by
    nlinarith only [mul_le_mul_of_nonneg_left hnSr' ha.le,
      mul_le_mul_of_nonneg_right haS (Nat.cast_nonneg (α:=ℝ) r)]
  have his : 1/(Iq K r:ℝ) ≤ Z*(qK K:ℝ)^(-(2*a)*n) := hInv.trans (mul_le_mul
    ((mul_le_mul_of_nonneg_left (by exact_mod_cast hrn) (by norm_num : (0:ℝ)≤2)).trans h2n)
    (Real.rpow_le_rpow_of_exponent_le hq.le (by linarith only [hR])) (by positivity) (by linarith only [hZ4]))
  have he' := he.trans (mul_le_mul hZ1 (Real.rpow_le_rpow_of_exponent_le hq.le
    (mul_le_mul_of_nonneg_right (neg_le_neg heS) (Nat.cast_nonneg n))) (by positivity) (by linarith only [hZ4]))
  have hg' := hg.trans (mul_le_mul hZ2 (Real.rpow_le_rpow_of_exponent_le hq.le
    (mul_le_mul_of_nonneg_right (neg_le_neg hau) (Nat.cast_nonneg n))) (by positivity) (by linarith only [hZ4]))
  exact H p 4 E G (Iq K r) hp hp₁ (by norm_num) hZ4 hpZ hIr his hE he' hg'

end SuperPolyChar2.Part44q
