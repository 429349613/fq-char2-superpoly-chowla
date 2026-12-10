import Char2Chowla.Part27a1FrobSplitAndMobiusFq
import SuperPolyChar2.Part47bWeilPowerSums

/-! # A reciprocal-root input for polynomial Dirichlet characters

The modulus is monic of positive degree. A character is a periodic
multiplicative function on polynomials, extended by zero off the units.
The Weil input below is a proposition about its actual finite L polynomial.
Part47i2NewtonRoots proves the Newton–Euler trace identity used below.
-/

namespace SuperPolyChar2.Part47c

open Polynomial Finset Char2Chowla.Part27a1
open scoped Classical

variable {K : Type*} [Field K]

/-- A unitary Dirichlet character modulo the polynomial `m`, including its
zero extension. Congruence is expressed by divisibility of the difference. -/
structure PolynomialCharacter (m : K[X]) where
  value : K[X] →* ℂ
  periodic : ∀ f g : K[X], m ∣ f - g → value f = value g
  norm_eq : ∀ f : K[X], ‖value f‖ = if IsCoprime f m then 1 else 0

namespace PolynomialCharacter

variable {m : K[X]} (χ : PolynomialCharacter m)

/-- The principal character is one on every unit residue class. -/
def IsPrincipal : Prop := ∀ f : K[X], IsCoprime f m → χ.value f = 1

variable [Fintype K]

noncomputable local instance (d : ℕ) : Fintype (MonicDegK K d) := fintypeMonicDegK K d

/-- The coefficient in the character series in degree `n`. -/
noncomputable def monicSum (n : ℕ) : ℂ := ∑ f : MonicDegK K n, χ.value f.val

/-- Finite L polynomial for a nonprincipal character. Its coefficients are
computed by summing the character on the monic degree layers below the modulus. -/
noncomputable def lPolynomial : ℂ[X] :=
  ∑ n ∈ range m.natDegree, monomial n (χ.monicSum n)

/-- Degree-`j` logarithmic Euler coefficient, summed over prime powers. -/
noncomputable def eulerTrace (j : ℕ) : ℂ :=
  ∑ d ∈ j.divisors, ∑ P ∈ monicIrredFinsetK K d, (d : ℂ) * (χ.value P)^(j/d)

theorem norm_eulerTrace_le [CharP K 2] {j : ℕ} (hj : 1 ≤ j) :
    ‖χ.eulerTrace j‖ ≤ (qK K : ℝ)^j := by
  classical
  calc
    _ ≤ ∑ d ∈ j.divisors, ‖∑ P ∈ monicIrredFinsetK K d, (d : ℂ) * (χ.value P)^(j/d)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ d ∈ j.divisors, ∑ _P ∈ monicIrredFinsetK K d, (d : ℝ) := by
      apply sum_le_sum
      intro d _
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro P _
      rw [norm_mul, Complex.norm_natCast, norm_pow]
      apply mul_le_of_le_one_right (by positivity)
      apply pow_le_one₀ (norm_nonneg _)
      rw [χ.norm_eq]
      split <;> norm_num
    _ = (qK K : ℝ)^j := by
      have h := sum_divisors_mul_Iq_eq_pow (K := K) j hj
      simp only [sum_const, nsmul_eq_mul]
      change ∑ d ∈ j.divisors, (Iq K d : ℝ) * d = (qK K : ℝ)^j
      exact_mod_cast (by simpa only [mul_comm] using h :
        ∑ d ∈ j.divisors, Iq K d * d = qK K ^ j)

/-- A polynomial factorization records multiplicities and permits trivial
Euler factors. The minus sign in the trace identity comes from `u L'/L`. -/
def RootFactorization {d : ℕ} (α : Fin d → ℂ) : Prop :=
  χ.lPolynomial = ∏ i, (1 - C (α i) * X)

def HasEulerTraceIdentity : Prop :=
  ∀ (d : ℕ) (α : Fin d → ℂ), χ.RootFactorization α →
    ∀ j : ℕ, 1 ≤ j → χ.eulerTrace j = -(∑ i, (α i)^j)

end PolynomialCharacter

/-- A spectral input, or reciprocal-root consequence of Weil's theorem.
Imprimitive characters and even characters can have reciprocal roots on
the unit circle. The principal character is excluded because its L series
has a pole. No inhabitant of this structure is assumed globally. -/
structure Weil1948Inputs (K : Type*) [Field K] [Fintype K] : Prop where
  nonprincipal : ∀ {m : K[X]}, m.Monic → 0 < m.natDegree →
    ∀ χ : PolynomialCharacter m, ¬χ.IsPrincipal →
    ∃ (d : ℕ) (α : Fin d → ℂ), d < m.natDegree ∧ χ.RootFactorization α ∧
      ∀ i, ‖α i‖ ≤ Real.sqrt (qK K)

/-- Cauchy coefficient bound for the inverse of the actual finite L polynomial,
with the spectral input and arithmetic trace identity both explicit. -/
theorem inverse_lPolynomial_coefficient_bound [Fintype K] [CharP K 2]
    (W : Weil1948Inputs K) {m : K[X]} (hm : m.Monic) (hdeg : 0 < m.natDegree)
    (χ : PolynomialCharacter m) (hnp : ¬χ.IsPrincipal) (hEuler : χ.HasEulerTraceIdentity)
    (ρ : ℝ) (M n : ℕ) (hρ : 0 < ρ) (hsmall : Real.sqrt (qK K) * ρ < 1) :
    ‖iteratedDeriv n (fun z : ℂ => (χ.lPolynomial.eval z)⁻¹) 0‖ / n.factorial ≤
      Real.exp ((∑ k ∈ range M, ((qK K : ℝ)*ρ)^(k+1) / (k+1 : ℝ)) +
        (m.natDegree * (Real.sqrt (qK K) * ρ)^(M+1) / (M+1 : ℝ)) *
          (1 - Real.sqrt (qK K) * ρ)⁻¹) / ρ^n := by
  classical
  obtain ⟨d, α, hd, hfac, hroots⟩ := W.nonprincipal hm hdeg χ hnp
  have hpow (k : ℕ) : ‖∑ i, (α i)^(k+1)‖ ≤ (qK K : ℝ)^(k+1) := by
    have h := χ.norm_eulerTrace_le (j := k+1) (by omega)
    rw [hEuler d α hfac (k+1) (by omega), norm_neg] at h
    exact h
  have heval (z : ℂ) : χ.lPolynomial.eval z = ∏ i, (1 - α i*z) := by
    simp only [show χ.lPolynomial = ∏ i, (1 - C (α i) * X) from hfac,
      eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X]
  simp_rw [heval]
  apply (Part47b.reciprocal_product_coefficient_bound α (qK K) (Real.sqrt (qK K))
    ρ M n (Real.sqrt_nonneg _) hρ hroots hsmall hpow).trans
  rw [Fintype.card_fin]
  have hpos : 0 ≤ (1 - Real.sqrt (qK K) * ρ)⁻¹ := by positivity [sub_pos.mpr hsmall]
  gcongr

end SuperPolyChar2.Part47c
