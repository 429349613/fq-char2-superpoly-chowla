import SuperPolyChar2.Part46l3QuadraticEdge
import SuperPolyChar2.Part47i2NewtonRoots

/-! # Cancellation of nonprincipal characters on prime polynomial layers

For a fixed polynomial modulus, the elementary Euler–Newton identity,
the real quadratic boundary argument and the 3–4–1 inequality locate
the reciprocal roots strictly inside the circle of radius q. No
quantitative square-root bound on those roots is needed here.
-/
namespace SuperPolyChar2.Part46l

open Polynomial Finset Filter Char2Chowla.Part27a1 Part47c
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Every reciprocal root of the actual nonprincipal L polynomial has
modulus strictly below q. -/
theorem strict_reciprocal_roots {m : K[X]} (hm : m.Monic)
    (χ : PolynomialCharacter m) (hnp : ¬χ.IsPrincipal) {d : ℕ} (α : Fin d→ℂ)
    (factor : χ.RootFactorization α) (i : Fin d) : ‖α i‖ < (qK K:ℝ) := by
  have tr := Part47i.hasEulerTraceIdentity hm χ hnp d α factor
  apply lt_of_le_of_ne (reciprocal_norm_le χ α tr i)
  intro boundary
  have sqData (hs : ¬(sqChar χ).IsPrincipal) :
      ∃ k : ℕ, ∃ β : Fin k→ℂ, ∀ n:ℕ, 0<n → (sqChar χ).eulerTrace n = -(∑ j,(β j)^n) := by
    obtain ⟨k,β,_,trace₂⟩ := Part47i.exists_reciprocal_traces hm (sqChar χ) hs
    exact ⟨k,β,trace₂⟩
  obtain ⟨hs,sign⟩ := peripheral_exception hm.ne_zero χ α tr sqData i boundary
  have edge := quadratic_edge_nonzero χ hm hnp hs
  have qnz : (qK K:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero (α:=K)
  have atRoot (v : ℂ) (hv : α i*v=1) : χ.lPolynomial.eval v=0 := by
    rw [factor,Polynomial.eval_prod]
    apply Finset.prod_eq_zero (mem_univ i)
    simp [hv]
  rcases sign with he|he
  · exact edge.1 (atRoot _ (by rw [he,mul_inv_cancel₀ qnz]))
  · exact edge.2 (atRoot _ (by rw [he,neg_mul_neg,mul_inv_cancel₀ qnz]))

/-- Fixed-modulus Kornblum cancellation, normalized by the number of
monic irreducibles of degree n, for every nonprincipal polynomial character. -/
theorem nonprincipal_prime_mean {m : K[X]} (hm : m.Monic)
    (χ : PolynomialCharacter m) (hnp : ¬χ.IsPrincipal) :
    Tendsto (fun n => (∑ P ∈ monicIrredFinsetK K n, χ.value P)/(Iq K n:ℂ)) atTop (𝓝 0) := by
  obtain ⟨d,α,fac,tr⟩ := Part47i.exists_reciprocal_traces hm χ hnp
  exact prime_mean_of_strict_roots χ α tr (strict_reciprocal_roots hm χ hnp α fac)

end SuperPolyChar2.Part46l
