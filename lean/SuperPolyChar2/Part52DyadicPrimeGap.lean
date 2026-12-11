import SuperPolyChar2.Part52DyadicDenominator

/-! # The dyadic sieve gap over actual prime inputs -/
namespace SuperPolyChar2.Part52DyadicPrimeGap

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part52LocalDensity Part52DyadicCoefficients Part52DyadicBrackets
open Part52DyadicModel Part52PrimeSieveError Part52DyadicPrimeError Part52DyadicDenominator
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def gapRate (k : ℕ) : ℝ :=
  let E := (4/3:ℝ)*Real.exp 12*(1/2:ℝ)^(2*k+2)
  Real.exp E*E

/-- The actual envelope gap is bounded by the independent-model gap
and the finite prime progression error. -/
theorem actual_gap {R T n z k : ℕ}
    (rp : 0<R) (tp : 0<T) (room : 6*R≤n) (support : 4*(k+2)*z≤R)
    (h : K[X]) :
    (n:ℝ)*(∑ P∈monicIrredFinsetK K n,
        (actual h z (deep k) (P+h) - lowerActual h z k (P+h))) ≤
      (n:ℝ)*(Iq K n:ℝ)*(densityProduct h z*gapRate k) +
      (2*(z:ℝ)+4)*scaledBudget K R T n := by
  have G : model h z (deep k) - lowerExpected h z k ≤ densityProduct h z * gapRate k := by
    have m := (bin_model_gap h z k).2
    unfold lowerExpected
    have e : model h z (deep k) =
        Part52ProductEnvelope.upper (range (z+1))
          (fun j => Part52BinMoments.expect (bin h z j) badProbability
            (fun v => Part52BinMoments.binUpper v (k+j))) := rfl
    rw [e, sub_sub_cancel]
    simpa only [gapRate, mul_assoc] using m
  have H := prime_model_error rp tp room support h (deep k) (fun _ _ => le_rfl)
  have L := lower_error (k:=k) rp tp room support h
  rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),←abs_mul,abs_le] at H L
  have G' := mul_le_mul_of_nonneg_left G
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) (Iq K n)))
  rw [sum_sub_distrib]
  linarith only [H.2,L.1,G']

end SuperPolyChar2.Part52DyadicPrimeGap
#print axioms SuperPolyChar2.Part52DyadicPrimeGap.actual_gap

