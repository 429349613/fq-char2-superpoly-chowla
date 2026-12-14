import Char2Chowla.Part27b2ABinPackAndRankinFq
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Case 2 of the S86 collar: Rankin's penalty on the actual smooth part.
We keep multiplicities on the heavy-degree side and distinct primes on
the Fourier side. Squared primes need not disappear from the family. -/

namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

/-- The actual smooth support. A real threshold keeps the strict tie
convention `deg P < δ n`, including when δ n is an integer. -/
def smoothSupport (y : ℝ) (F : K[X]) : Finset K[X] :=
  (irredSuppK F).filter (fun P => (P.natDegree:ℝ) < y)

/-- The smooth part itself, with all actual multiplicities. -/
def smoothPart (y : ℝ) (F : K[X]) : K[X] :=
  ∏ P ∈ smoothSupport y F, P ^ multK F P

theorem smoothPart_monic (y : ℝ) (F : K[X]) : (smoothPart y F).Monic := by
  apply monic_prod_of_monic
  intro P hp
  exact (monic_of_mem_irredSuppK (mem_filter.mp hp).1).pow _

theorem smoothPart_degree (y : ℝ) (F : K[X]) :
    (smoothPart y F).natDegree = ∑ P ∈ smoothSupport y F, P.natDegree * multK F P := by
  rw [smoothPart, natDegree_prod_of_monic (smoothSupport y F) (fun P => P ^ multK F P) (fun _ hp =>
    (monic_of_mem_irredSuppK (mem_filter.mp hp).1).pow _)]
  exact sum_congr rfl (fun P hp => by simpa only [Nat.mul_comm] using (monic_of_mem_irredSuppK (mem_filter.mp hp).1).natDegree_pow (multK F P))

/-- The loss when forgetting multiplicities is at most the degree of the
actual squarefull part, not an assumption of squarefreeness. -/
theorem smoothPart_degree_le_distinct_add_sqfull (y : ℝ) (F : K[X]) :
    (smoothPart y F).natDegree ≤
    (∑ P ∈ smoothSupport y F, P.natDegree) + (sqfullPartK F).natDegree := by
  rw [smoothPart_degree, sqfullPartK,
    natDegree_prod_of_monic _ _ (fun _ hp =>
      (monic_of_mem_irredSuppK (mem_filter.mp hp).1).pow _)]
  have H {P : K[X]} (hp : P ∈ irredSuppK F) : (P ^ multK F P).natDegree =
      P.natDegree * multK F P :=
    by simpa only [Nat.mul_comm] using (monic_of_mem_irredSuppK hp).natDegree_pow (multK F P)
  -- Sum both parts over the original support, setting coefficients to zero off each filter.
  rw [smoothSupport, sum_filter]
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro P hp
  rw [H hp]
  split_ifs with hs hr
  · exact Nat.le_add_left _ _
  · have he : multK F P = 1 := by
      have := multK_pos_of_mem_irredSuppK hp
      omega
    simp [he]
  · positivity
  · rfl

/-- S80/S86's fixed Rankin exponent on the actual heavy smooth part. -/
theorem heavy_rankin (F : K[X]) {n : ℕ} {δ : ℝ} (hn : 0 < n) (hd : 0 < δ)
    (hqf : ((sqfullPartK F).natDegree:ℝ) ≤ δ*n)
    (hU : (2:ℝ)/5*n < ((smoothPart (δ*n) F).natDegree:ℝ)) :
    1 ≤ Real.exp (-(1:ℝ)/(25*δ)) * Real.exp (1/10) *
      ∏ P ∈ smoothSupport (δ*n) F, Real.exp ((P.natDegree:ℝ)/(10*δ*n)) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hδn : 0 < δ*(n:ℝ) := mul_pos hd hnR
  have HS : ((smoothPart (δ*n) F).natDegree:ℝ) ≤
      (∑ P ∈ smoothSupport (δ*n) F, (P.natDegree:ℝ)) + ((sqfullPartK F).natDegree:ℝ) := by
    exact_mod_cast smoothPart_degree_le_distinct_add_sqfull (δ*n) F
  have hS : (2:ℝ)/5*n - δ*n ≤ ∑ P ∈ smoothSupport (δ*n) F, (P.natDegree:ℝ) := by
    linarith only [HS,hU,hqf]
  rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
  apply Real.one_le_exp
  simp_rw [div_eq_mul_inv, ← sum_mul]
  have h := mul_le_mul_of_nonneg_right hS (inv_nonneg.mpr
    (show 0 ≤ (10:ℝ)*δ*n by positivity))
  have e : ((2:ℝ)/5*n - δ*n)*((10:ℝ)*δ*n)⁻¹ = 1/(25*δ) - 1/10 := by
    field_simp
    ring
  rw [e] at h
  simp only [div_eq_mul_inv, one_mul] at h ⊢
  linarith only [h]

/-- Uniform factor cap for the Rankin-twisted Fourier weights. -/
theorem heavy_rankin_factor_lt_two {d : ℕ} {y : ℝ} (hy : 0 < y) (hd : (d:ℝ) < y) :
    Real.exp ((d:ℝ)/(10*y)) < 2 := by
  have E : (d:ℝ)/(10*y) ≤ 1/10 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  apply (Real.exp_le_exp.mpr E).trans_lt
  calc
    Real.exp (1/10:ℝ) ≤ 1/(1-(1/10:ℝ)) :=
      Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    _ < 2 := by norm_num

/-- Explicit absorption, for all x ≥ 0, of any fixed polynomial loss in
x = 1/δ by the difference between the 0.04 and 0.03 Rankin exponents. -/
theorem heavy_rankin_absorb (A : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x^A * Real.exp (- x / 25) ≤ (A.factorial:ℝ) * 100^A * Real.exp (-3*x/100) := by
  have he := Real.pow_div_factorial_le_exp (x/100) (by positivity) A
  have hF : 0 < (A.factorial:ℝ) := by exact_mod_cast A.factorial_pos
  have hp := (div_le_iff₀ hF).mp he
  have H := mul_le_mul_of_nonneg_right hp (show 0 ≤ (100:ℝ)^A by positivity)
  rw [div_pow, div_mul_cancel₀ _ (by positivity : (100:ℝ)^A ≠ 0)] at H
  calc
    _ ≤ (Real.exp (x/100) * (A.factorial:ℝ) * 100^A) * Real.exp (-x/25) :=
      mul_le_mul_of_nonneg_right H (Real.exp_pos _).le
    _ = _ := by
      rw [show Real.exp (x/100)*(A.factorial:ℝ)*100^A*Real.exp (-x/25) =
        (A.factorial:ℝ)*100^A*(Real.exp (x/100)*Real.exp (-x/25)) by ring,
        ← Real.exp_add]
      congr 2
      ring

/-- The prescribed originally disjoint left, right, min and max tags
(and the more economical single merged dyadic band) are both within
the monic degree CRT budget, including integers at the endpoints. -/
theorem heavy_crt_degree_budget {n a b c d : ℕ}
    (ha : 100*a ≤ n) (hb : 100*b ≤ n)
    (hc : 1000*c ≤ 12*n) (hd : 1000*d ≤ 12*n) :
    1000*(a+b+c+d) ≤ 44*n ∧ a+b+c+d ≤ n := by omega

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.smoothPart_degree_le_distinct_add_sqfull
#print axioms SuperPolyChar2.Part63.S86CaseTwo.heavy_rankin
#print axioms SuperPolyChar2.Part63.S86CaseTwo.heavy_rankin_factor_lt_two
#print axioms SuperPolyChar2.Part63.S86CaseTwo.heavy_rankin_absorb
#print axioms SuperPolyChar2.Part63.S86CaseTwo.heavy_crt_degree_budget
