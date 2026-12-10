import SuperPolyChar2.Part45wGlobalSchedule

/-! # Uniform absorption of the moving-gcd tail and the short-slope errors -/

namespace SuperPolyChar2.Part45ag

open Filter Part45w
open scoped Topology

/-- A square-root lower bound on the gap pays for the polynomial in the
total degree. The same positive exponential rate in the gap then covers
both the moving-gcd tail and the losses from splitting the slope classes. -/
theorem global_absorption {Q C : ℝ} (hQ : 2 ≤ Q) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ g : ℕ, n.sqrt ≤ g →
      2 * Real.exp (-(Real.log (9/8)/2) * (gcdCut g:ℝ)) +
        4 * Q^(gcdCut g) * (C*((n:ℝ)+1)^3 / Q^(subcut g/2)) ≤ Q^(-c*(g:ℝ)) := by
  let D : ℕ := 34359738368
  have hD : 0 < D := by decide
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  let a : ℝ := Real.log (9/8)/2
  have ha : 0<a := by dsimp only [a]; exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hQ' : 1 < Q := by linarith
  have Qpos : 0 < Q := by linarith
  have logpos := Real.log_pos hQ'
  have ale : a ≤ Real.log Q := by
    have hl := Real.log_le_log (by norm_num : (0:ℝ)<9/8) (show (9:ℝ)/8≤Q by linarith)
    dsimp only [a] at ha ⊢
    linarith
  let rate := a/(2*(D:ℝ)*Real.log Q)
  have hrate : 0 < rate := by dsimp only [rate]; positivity
  refine ⟨rate/2,by positivity,?_⟩
  have absorb := Part41k.absorb_q_polynomial (q:=Q) (a:=rate) (δ:=rate/2) (C:=3)
    hQ' (by linarith) (by norm_num) 0
  simp only [pow_zero, mul_one] at absorb
  obtain ⟨N,hN⟩ := eventually_atTop.mp absorb
  have poly := polynomial_paid_by_gap (Q:=Q) (C:=32*C) hQ' (by positivity) 3 D hD
  filter_upwards [poly,eventually_ge_atTop ((max N (2*D))^2)] with n pay large
  intro g hg
  have grow := (Nat.le_sqrt'.mpr large).trans hg
  have big : 2*D ≤ g := (le_max_right _ _).trans grow
  have npos : 1 ≤ n := by
    have h := (le_max_right N (2*D))
    have h₁ : 1 ≤ max N (2*D) := by omega
    have h₂ := Nat.pow_le_pow_left h₁ 2
    omega
  have nposR : (1:ℝ) ≤ n := by exact_mod_cast npos
  have cutEq : gcdCut g = g/D := by
    simp only [D,gcdCut,subcut,Nat.div_div_eq_div_mul]
  have linear : g ≤ 2*D*gcdCut g := by
    rw [cutEq]
    dsimp only [D] at big ⊢
    omega
  have linearR : (g:ℝ) ≤ 2*(D:ℝ)*(gcdCut g:ℝ) := by exact_mod_cast linear
  have cost : 4*(C*((n:ℝ)+1)^3) ≤ Q^(gcdCut g) := by
    rw [cutEq]
    apply le_trans _ (pay g hg)
    have cube := pow_le_pow_left₀ (show (0:ℝ) ≤ n+1 by positivity)
      (show (n:ℝ)+1≤2*n by linarith) 3
    nlinarith only [mul_le_mul_of_nonneg_left cube hC.le]
  have powercost : 4 * Q^(gcdCut g) * (C*((n:ℝ)+1)^3 / Q^(subcut g/2)) ≤ (Q^(gcdCut g))⁻¹ := by
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos Qpos _), inv_mul_eq_div,
      le_div_iff₀ (pow_pos Qpos _)]
    calc
      _ = (4*(C*((n:ℝ)+1)^3))*(Q^(gcdCut g)*Q^(gcdCut g)) := by ring
      _ ≤ Q^(gcdCut g)*(Q^(gcdCut g)*Q^(gcdCut g)) :=
        mul_le_mul_of_nonneg_right cost (by positivity)
      _ = Q^(gcdCut g+(gcdCut g+gcdCut g)) := by simp only [pow_add]
      _ ≤ _ := by
        apply pow_le_pow_right₀ hQ'.le
        unfold gcdCut
        omega
  have express : Q^(-rate*(g:ℝ)) = Real.exp (-(a*(g:ℝ)/(2*(D:ℝ)))) := by
    rw [Real.rpow_def_of_pos Qpos]
    dsimp only [rate]; congr 1; field_simp
  have sea : Real.exp (-a*(gcdCut g:ℝ)) ≤ Q^(-rate*(g:ℝ)) := by
    rw [express,Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left linearR ha.le
    rw [le_neg]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [h]
  have low : (Q^(gcdCut g))⁻¹ ≤ Real.exp (-a*(gcdCut g:ℝ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_neg Qpos.le, Real.rpow_def_of_pos Qpos,Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right ale (Nat.cast_nonneg (gcdCut g) : (0:ℝ) ≤ _)]
  exact (by linarith only [powercost,low,sea] :
    2 * Real.exp (-a*(gcdCut g:ℝ)) + 4*Q^(gcdCut g)*(C*((n:ℝ)+1)^3 / Q^(subcut g/2)) ≤
      3*Q^(-rate*(g:ℝ))).trans (hN _ ((le_max_left _ _).trans grow))

end SuperPolyChar2.Part45ag
