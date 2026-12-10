import SuperPolyChar2.Part45wGlobalSchedule
import SuperPolyChar2.Part45sWitnessReplacement

/-! # Paying the two square roots in the averaged-axis bound -/

namespace SuperPolyChar2.Part45ad

open Char2Chowla.Part27a1 Part44v

private theorem invpower_mono {Q : ℝ} (hQ : 1 ≤ Q) {a b : ℕ} (h : a ≤ b) :
    (Q^b)⁻¹ ≤ (Q^a)⁻¹ :=
  (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hQ h)

/-- The contribution from replacing a prime witness by its mean, including
coincident axes. The inverse square of the prime density is paid separately. -/
theorem variance_sqrt {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {r t d D N L : ℕ} (hr : 0 < r) (hrN : r ≤ N) (htN : t ≤ N)
    (hdiag : 2*L ≤ r) (hmix : 2*t+r+2*L ≤ d+D)
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.sqrt (16/(Iq K r:ℝ) + Part45s.mixedBudget K t r d ((qK K)^D)*p^4) ≤
      16*(N:ℝ)*(((qK K:ℝ)^L)⁻¹) := by
  let Q : ℝ := qK K
  have hQ : 1 ≤ Q := (by exact_mod_cast (Fintype.card_pos (α:=K)) : (1:ℝ) ≤ qK K)
  have pos : 0 < Q := by linarith
  have hcut : Q^(2*t)*Q^r / (Q^d*Q^D) ≤ (Q^(2*L))⁻¹ := by
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    rw [←pow_add, ←pow_add, ←pow_add]
    exact pow_le_pow_right₀ hQ (by omega)
  have mix : Part45s.mixedBudget K t r d ((qK K)^D) ≤
      192*(t:ℝ)^2*(Q^(2*L))⁻¹ := by
    simpa [Part45s.mixedBudget, Q, div_eq_mul_inv, mul_assoc] using
      mul_le_mul_of_nonneg_left hcut (by positivity : 0≤192*(t:ℝ)^2)
  have mixp : Part45s.mixedBudget K t r d ((qK K)^D)*p^4 ≤
      192*(t:ℝ)^2*(Q^(2*L))⁻¹ := by
    exact (mul_le_of_le_one_right (by unfold Part45s.mixedBudget; positivity)
      (pow_le_one₀ hp hp1)).trans mix
  have invI := Part45w.inverse_axis_count (K:=K) hr
  have diag : 16/(Iq K r:ℝ) ≤ 32*(r:ℝ)*(Q^(2*L))⁻¹ := by
    rw [div_eq_mul_inv]
    have h := mul_le_mul_of_nonneg_left (invpower_mono hQ hdiag) (by positivity : 0 ≤ 2*(r:ℝ))
    rw [div_eq_mul_inv] at invI
    have z := mul_le_mul_of_nonneg_left (invI.trans h) (by norm_num : 0 ≤ (16:ℝ))
    linarith only [z]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, (add_le_add diag mixp).trans ?_⟩
  rw [show Q^(2*L)=(Q^L)^2 by rw [mul_comm 2 L,pow_mul], ← inv_pow]
  have rn : (r:ℝ) ≤ N := by exact_mod_cast hrN
  have tn : (t:ℝ) ≤ N := by exact_mod_cast htN
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have tc := pow_le_pow_left₀ (Nat.cast_nonneg t : (0:ℝ) ≤ t) tn 2
  rw [← add_mul]
  calc _ ≤ (256*(N:ℝ)^2) * ((Q^L)⁻¹)^2 := by
         gcongr
         nlinarith only [rn,tc,mul_le_mul_of_nonneg_left n1 (Nat.cast_nonneg N)]
       _ = _ := by ring

/-- Finite scalar estimate used for each fixed gcd and square-part class.
The division in L/2 is integer division, so this statement includes rounding. -/
theorem block_absorption {Q R G U p C N : ℝ} {L : ℕ}
    (hQ : 1 ≤ Q) (hN : 1 ≤ N) (hC : 1 ≤ C) (hp : 0 < p)
    (hden : 1 ≤ 2*N*p)
    (hraw : R^2 ≤ (G+Real.sqrt U)/p^2)
    (hG : G ≤ C*N*(Q^L)⁻¹) (hU : Real.sqrt U ≤ 16*N*(Q^L)⁻¹) :
    R ≤ (4*(C+16))*N^3 / Q^(L/2) := by
  have hQ0 : 0 < Q := by linarith
  let M := (4*(C+16))*N^3
  have hM : 1 ≤ M := by
    dsimp [M]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hN)
  have hden2 := one_le_pow₀ (n:=2) hden
  have hc : 0 ≤ (C+16)*N*(Q^L)⁻¹ := by positivity
  have hsq : R^2 ≤ M*(Q^L)⁻¹ := by
    apply hraw.trans ((div_le_div_of_nonneg_right (add_le_add hG hU) (sq_nonneg _)).trans ?_)
    apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
    dsimp [M]
    nlinarith only [mul_le_mul_of_nonneg_left hden2 hc]
  have hpow : (Q^L)⁻¹ ≤ ((Q^(L/2))⁻¹)^2 := by
    conv_rhs => rw [inv_pow, ← pow_mul]
    exact invpower_mono hQ (by omega)
  have hfinal : R^2 ≤ (M * (Q^(L/2))⁻¹)^2 := by
    rw [mul_pow]
    have hM0 : 0 ≤ M := by linarith
    exact hsq.trans (mul_le_mul (by nlinarith only [mul_le_mul_of_nonneg_left hM hM0])
      hpow (by positivity) (sq_nonneg _))
  rw [div_eq_mul_inv]
  exact le_of_sq_le_sq hfinal (mul_nonneg (le_trans zero_le_one hM) (by positivity))

end SuperPolyChar2.Part45ad
