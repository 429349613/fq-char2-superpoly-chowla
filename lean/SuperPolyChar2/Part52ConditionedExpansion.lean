import SuperPolyChar2.Part52DyadicCoefficients
import SuperPolyChar2.Part52SieveDivision

/-! # Exact expansion of a sieve on one fixed reduced class -/
namespace SuperPolyChar2.Part52ConditionedExpansion

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part52LocalDensity Part52DyadicCoefficients Part52SieveDivision
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]

/-- The auxiliary fixed class remains inside the prime count after
expanding the dyadic output sieve. -/
theorem conditioned_prime_expansion (g r h : K[X]) (n z : ℕ) (depth : ℕ→ℕ) :
    (∑ P∈(monicIrredFinsetK K n).filter (fun P => g∣P-r),
      actual h z depth (P+h)) =
      ∑ A∈(densityPrimes h z).powerset, coeff h z depth A *
        (((monicIrredFinsetK K n).filter (fun P =>
          g∣P-r ∧ (∏ p∈A,p)∣P+h)).card:ℝ) := by
  simp_rw [actual_expansion]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  rw [←sum_filter, sum_const, nsmul_eq_mul, filter_filter, mul_comm]

omit [Fintype K] in
/-- The coefficients in the expansion count reduced classes of g*c,
without enumerating a new family of non-squarefree conductors. -/
theorem combined_reduced_class {g c r h : K[X]}
    (cop : IsCoprime g c) (hr : IsCoprime r g) (hh : IsCoprime h c) :
    ∃ a : K[X], IsCoprime a (g*c) ∧
      ∀ P : K[X], (g∣P-r ∧ c∣P+h) ↔ g*c∣P-a := by
  obtain ⟨b,hb,_,_⟩ := inverse_residue (h := -h-r) cop
  let a := r+g*b
  have eg : g∣a-r := ⟨b,by unfold a; ring⟩
  have ec : c∣a+h := by convert hb using 1; unfold a; ring
  have dag : IsCoprime a g := hr.add_mul_left_left b
  have dac : IsCoprime a c := by
    obtain ⟨v,ev⟩ := ec
    have e : a=-h+c*v := by linear_combination ev
    rw [e]
    exact hh.neg_left.add_mul_left_left v
  refine ⟨a,dag.mul_right dac,fun P => ?_⟩
  constructor
  · rintro ⟨hp,hq⟩
    apply cop.mul_dvd
    · convert dvd_sub hp eg using 1; ring
    · convert dvd_sub hq ec using 1; ring
  · intro hp
    constructor
    · convert dvd_add ((dvd_mul_right g c).trans hp) eg using 1; ring
    · convert dvd_add ((dvd_mul_left c g).trans hp) ec using 1; ring

end SuperPolyChar2.Part52ConditionedExpansion
#print axioms SuperPolyChar2.Part52ConditionedExpansion.conditioned_prime_expansion
#print axioms SuperPolyChar2.Part52ConditionedExpansion.combined_reduced_class
