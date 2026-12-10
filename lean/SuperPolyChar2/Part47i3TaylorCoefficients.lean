import SuperPolyChar2.Part47i2NewtonRoots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Analytic Taylor coefficients of formal rational series -/

namespace SuperPolyChar2.Part47i

open Polynomial Finset Filter
open scoped Topology

private noncomputable def jet (f : ℂ→ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => (n.factorial:ℂ)⁻¹ * iteratedDeriv n f 0)

private theorem jet_mul {f g : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet (f*g) = jet f * jet g := by
  ext n
  simp only [jet, PowerSeries.coeff_mk, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    mul_sum, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i hi
  rw [Nat.cast_choose ℂ (by rw [mem_range] at hi; omega)]
  field_simp [Nat.factorial_ne_zero]

private theorem jet_polynomial (p : ℂ[X]) : jet (fun z => p.eval z) = (p : PowerSeries ℂ) := by
  ext n
  have iter (k : ℕ) : iteratedDeriv k (fun z => p.eval z) = fun z => (derivative^[k] p).eval z := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
      funext x
      exact Polynomial.deriv _
  rw [jet,PowerSeries.coeff_mk,iter]
  change (n.factorial:ℂ)⁻¹ * (derivative^[n] p).eval 0 = _
  rw [←coeff_zero_eq_eval_zero,coeff_iterate_derivative,
    zero_add,Nat.descFactorial_self,nsmul_eq_mul,Polynomial.coeff_coe]
  field_simp [Nat.factorial_ne_zero]

private theorem jet_congr {f g : ℂ→ℂ} (h : f =ᶠ[𝓝 0] g) : jet f=jet g := by
  ext n
  simp only [jet,PowerSeries.coeff_mk]
  rw [h.iteratedDeriv_eq n]

/-- A formal multiplication identity by a polynomial with nonzero constant
term identifies every coefficient with the normalized analytic derivative
of the rational function, independently of any radius estimate. -/
theorem rational_jet {p b : ℂ[X]} (hb : b.coeff 0 ≠ 0) (S : PowerSeries ℂ)
    (hS : (b : PowerSeries ℂ)*S=(p : PowerSeries ℂ)) :
    ∀ n : ℕ, PowerSeries.coeff n S = (n.factorial:ℂ)⁻¹ *
      iteratedDeriv n (fun z => p.eval z / b.eval z) 0 := by
  let f : ℂ→ℂ := fun z => p.eval z / b.eval z
  have ba := b.differentiable.analyticAt 0
  have b0 : b.eval 0 ≠ 0 := by rwa [←coeff_zero_eq_eval_zero]
  have fa : AnalyticAt ℂ f 0 := (p.differentiable.analyticAt 0).div ba b0
  have eq : ((fun z => b.eval z)*f) =ᶠ[𝓝 0] (fun z => p.eval z) := by
    filter_upwards [ba.continuousAt.eventually_ne b0] with z hz
    change b.eval z*(p.eval z/b.eval z)=p.eval z
    field_simp
  have hmul := (jet_mul ba fa).symm.trans ((jet_congr eq).trans (jet_polynomial p))
  rw [jet_polynomial] at hmul
  have nz : (b : PowerSeries ℂ) ≠ 0 := by
    intro h
    have H := congrArg (PowerSeries.coeff (R:=ℂ) 0) h
    exact hb (by simpa using H)
  have e := mul_left_cancel₀ nz (hS.trans hmul.symm)
  intro n
  rw [e,jet,PowerSeries.coeff_mk]

/-- The nonprincipal inverse L coefficient, with only Weil's spectral input
and the exact arithmetic formal-series identity. -/
theorem inverse_series_coeff_bound {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (W : Part47c.Weil1948Inputs K) {m : K[X]} (hm : m.Monic) (hdeg : 0<m.natDegree)
    (χ : Part47c.PolynomialCharacter m) (hnp : ¬χ.IsPrincipal) (S : PowerSeries ℂ)
    (hS : (χ.lPolynomial : PowerSeries ℂ)*S=1) (ρ : ℝ) (M n : ℕ) (hρ : 0<ρ)
    (hsmall : Real.sqrt (Char2Chowla.Part27a1.qK K)*ρ<1) :
    ‖PowerSeries.coeff n S‖ ≤
      Real.exp ((∑ k ∈ range M, ((Char2Chowla.Part27a1.qK K : ℝ)*ρ)^(k+1)/(k+1:ℝ)) +
        (m.natDegree*(Real.sqrt (Char2Chowla.Part27a1.qK K)*ρ)^(M+1)/(M+1:ℝ))*
          (1-Real.sqrt (Char2Chowla.Part27a1.qK K)*ρ)⁻¹)/ρ^n := by
  have hu : χ.lPolynomial.coeff 0 = 1 := (coeff_lPolynomial hm χ hnp 0).trans (monicSum_zero_degree χ)
  have hc := rational_jet (p:=(1:ℂ[X])) (b:=χ.lPolynomial) (by rw [hu]; norm_num) S
    (by simpa using hS) n
  simp only [eval_one,one_div] at hc
  rw [hc,norm_mul,norm_inv,Complex.norm_natCast,mul_comm,←div_eq_mul_inv]
  exact Part47c.inverse_lPolynomial_coefficient_bound W hm hdeg χ hnp (hasEulerTraceIdentity hm χ hnp)
    ρ M n hρ hsmall

end SuperPolyChar2.Part47i
