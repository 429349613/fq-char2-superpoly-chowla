import SuperPolyChar2.Part37kGcdRankinTail
import SuperPolyChar2.Part41aInvariant

/-! # Integer margins and strictly exponential tails for the two bandwidth regimes -/

namespace SuperPolyChar2.Part42d

open Filter Polynomial Finset
open Char2Chowla.Part27a1 SuperPolyChar2.Part37k SuperPolyChar2.Part32b
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

/-- A linear cutoff makes the exceptional slope density exponentially small
in the input degree, uniformly even for polynomial shifts depending on it. -/
theorem linear_exceptional_slope (C : ℕ) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, ∀ h : K[X], h≠0 → h.natDegree ≤ 2*n+2 →
      (((univ : Finset (MonicDegK K B)).filter (fun b => exceptSlope h (n/C) b.1)).card:ℝ) /
        (qK K:ℝ)^B ≤ 2*Real.exp (-(Real.log (9/8)/(4*C))*n) := by
  filter_upwards [exceptional_slope_density (K:=K),eventually_ge_atTop (C^2+C)] with n hn hn'
  intro B h h0 hd
  have hsqrt : C ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
  have hsq : n.sqrt*C ≤ n := (Nat.mul_le_mul_left n.sqrt hsqrt).trans (Nat.sqrt_le n)
  have hj : n.sqrt.sqrt ≤ n/C :=
    (Nat.sqrt_le_self _).trans ((Nat.le_div_iff_mul_le hC).mpr hsq)
  have hdiv : n < C*(n/C+1) := Nat.lt_mul_div_succ n hC
  have hC2 : C ≤ n/C*C := by
    have hh : 1 ≤ n/C := (Nat.le_div_iff_mul_le hC).mpr (by omega)
    simpa using Nat.mul_le_mul_right C hh
  have hdouble : n ≤ 2*C*(n/C) := by nlinarith only [hdiv,hC2]
  have hr : (n:ℝ) ≤ 2*(C:ℝ)*((n/C:ℕ):ℝ) := by exact_mod_cast hdouble
  have hpos : 0 < (C:ℝ) := by exact_mod_cast hC
  have hlog : 0 < Real.log (9/8:ℝ) := Real.log_pos (by norm_num)
  have he : (Real.log (9/8)/(4*C))*(n:ℝ) ≤ (Real.log (9/8)/2)*((n/C:ℕ):ℝ) := by
    calc _ ≤ (Real.log (9/8)/(4*C))*(2*C*((n/C:ℕ):ℝ)) :=
             mul_le_mul_of_nonneg_left hr (by positivity)
         _ = _ := by field_simp; ring
  exact (hn B (n/C) hj h h0 hd).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (show -(Real.log (9/8)/2)*((n/C:ℕ):ℝ) ≤ -(Real.log (9/8)/(4*C))*(n:ℝ) by simpa only [neg_mul] using neg_le_neg he)) (by norm_num))

/-- In the wider regime the same digit-cluster bound accommodates both
allowed input parities. The last inequality leaves exponential saving even
after a diagonal of relative density q to the minus B. -/
theorem wide_band_budget {A B n r d m R : ℕ}
    (hr : 1 ≤ r) (hsmall : 20000*r≤n) (hnlo : n≤A+B+1) (hnhi : A+B≤n)
    (hc : 4*B+1000*r≤n) (hB : n≤20*B) (hpar : 2*d≤A+r ∧ A+r≤2*d+1)
    (hsplit : d+m=A) (hR : R≤100*r) :
    let T := max ((A+3)/4) (B+160*r)
    let mBox := m-R
    (mBox+1)/2 ≤ T ∧ T+4*r ≤ mBox ∧
    d+B-T+4*r ≤ mBox ∧ 4*r ≤ mBox ∧
    (2*d-A)+2*(2*T-d)+100*r ≤ B := by
  intro T mBox
  dsimp only [T,mBox]
  rcases le_total ((A+3)/4) (B+160*r) with h|h
  · rw [max_eq_right h]
    omega
  · rw [max_eq_left h]
    omega

/-- The smaller regime permits exact coordinate CRT and full surjectivity
on the target prime; no slope averaging is required for these budgets. -/
theorem narrow_band_budget {A B n r d m R : ℕ}
    (hr : 1 ≤ r) (hsmall : 20000*r≤n) (hnlo : n≤A+B+1) (hnhi : A+B≤n)
    (hB : 20*B≤n) (hpar : 2*d≤A+r ∧ A+r≤2*d+1)
    (hsplit : d+m=A) (hR : R≤100*r) :
    let T := A/8
    let mBox := m-R
    4*T ≤ A/2 ∧ B+2*r<T ∧ 2*T≤ mBox ∧ d+B-T+4*r≤ mBox ∧ T+4*r≤ mBox := by
  intro T mBox
  dsimp only [T,mBox]
  omega

/-- The four existing Walsh-completion terms have exponential decay when
the target has one prime and all four degree gaps are at least H. This
lemma bounds the terms themselves, independently of indicator removal. -/
theorem prime_walsh_terms {data : GenLamFibreSplitDataK K} {H : ℕ}
    (hω : data.omegaStar=1) (hj : H≤data.j₀) (hQ : H+data.Qstar.natDegree≤data.mBox)
    (hR : H+2*data.R.natDegree≤data.mBox) (hB : ∀ i,H+(data.B i).natDegree≤data.mBox) :
    data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm ≤
      (2+3*(2:ℝ)^data.kSteps*data.L+(2:ℝ)^(data.kSteps+1)*data.L)*(qK K:ℝ)^(-(H:ℤ)) := by
  have hq : (1:ℝ)≤qK K := by have := qK_cast_ge_two (K:=K); linarith
  have hpow {e : ℤ} (h : e≤ -(H:ℤ)) :
      (qK K:ℝ)^e ≤ (qK K:ℝ)^(-(H:ℤ)) := zpow_le_zpow_right₀ hq h
  have h₁ := hpow (show -((data.mBox:ℤ)-data.Qstar.natDegree) ≤ -(H:ℤ) by omega)
  have h₂ := hpow (show -(data.j₀:ℤ) ≤ -(H:ℤ) by omega)
  have h₃ := hpow (show -((data.mBox:ℤ)-2*data.R.natDegree) ≤ -(H:ℤ) by omega)
  have h₄ : data.maxBinInv ≤ (qK K:ℝ)^(-(H:ℤ)) := by
    apply (Finset.fold_max_le _).mpr
    refine ⟨by positivity, fun i _ => ?_⟩
    exact hpow (by have := hB i; omega)
  unfold GenLamFibreSplitDataK.diagTerm GenLamFibreSplitDataK.divTerm
    GenLamFibreSplitDataK.stabTerm GenLamFibreSplitDataK.walshTerm
  rw [hω]
  simp only [Nat.cast_one,one_mul,pow_one]
  have h₅ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₂ h₃) h₄)
    (show 0≤(2:ℝ)^data.kSteps*data.L by positivity)
  have h₆ := mul_le_mul_of_nonneg_left h₁
    (show 0≤(2:ℝ)^(data.kSteps+1)*data.L by positivity)
  linarith only [h₁,h₂,h₅,h₆]

/-- The quantitative form of the single-prime, zero-indicator-error Walsh
completion. Its range includes boxes shorter than twice the target degree. -/
theorem prime_complete_power {D : GenLamFibreSplitDataK K} {H : ℕ}
    (hω : D.omegaStar=1) (hj : H≤D.j₀) (hQ : H+D.Qstar.natDegree≤D.mBox)
    (hR : H+2*D.R.natDegree≤D.mBox) (hB : ∀ i,H+(D.B i).natDegree≤D.mBox) :
    (|(subBoxSumK_genLam D:ℝ)|/(qK K:ℝ)^D.mBox)^(2^(D.kSteps+1)) ≤
      (2+3*(2:ℝ)^D.kSteps*D.L+(2:ℝ)^(D.kSteps+1)*D.L)*(qK K:ℝ)^(-(H:ℤ)) := by
  have h := Part41a.genLam_zero_pole_bound D
  have hpos : 0 ≤ D.diagTerm+D.divTerm+D.stabTerm+D.walshTerm := by
    unfold GenLamFibreSplitDataK.diagTerm GenLamFibreSplitDataK.divTerm
      GenLamFibreSplitDataK.stabTerm GenLamFibreSplitDataK.walshTerm
    have := D.maxBinInv_nonneg
    positivity
  rw [pow_succ, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h 2).trans
    ((Real.sq_sqrt hpos).le.trans (prime_walsh_terms hω hj hQ hR hB))

end SuperPolyChar2.Part42d
