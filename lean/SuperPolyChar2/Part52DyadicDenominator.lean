import SuperPolyChar2.Part52DyadicBrackets
import SuperPolyChar2.Part52DyadicPrimeError

/-! # A finite lower bound for the actual rough prime denominator -/
namespace SuperPolyChar2.Part52DyadicDenominator

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part52LocalDensity Part52DyadicCoefficients Part52DyadicBrackets
open Part52DyadicModel Part52PrimeSieveError Part52DyadicPrimeError
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def roughPrimeCount (h : K[X]) (n z : ℕ) : ℕ :=
  ((monicIrredFinsetK K n).filter (fun P => ∀ Q∈densityPrimes h z, ¬Q∣P+h)).card

set_option maxHeartbeats 3000000 in
/-- Concrete lower model replacement with at most one main term and
twice the number of bins as its error multiplier. -/
theorem lower_error {R T n z k : ℕ}
    (rp : 0<R) (tp : 0<T) (room : 6*R≤n) (support : 4*(k+2)*z≤R) (h : K[X]) :
    (n:ℝ)*|(∑ P∈monicIrredFinsetK K n,lowerActual h z k (P+h)) -
      (Iq K n:ℝ)*lowerExpected h z k| ≤ (2*(z:ℝ)+3)*scaledBudget K R T n := by
  classical
  let J := range (z+1)
  let S (c : ℕ→ℕ) : ℝ := ∑ P∈monicIrredFinsetK K n, actual h z c (P+h)
  let M (c : ℕ→ℕ) : ℝ := (Iq K n:ℝ)*model h z c
  let D (c : ℕ→ℕ) : ℝ := (n:ℝ)*(S c-M c)
  let E := scaledBudget K R T n
  have U : |D (deep k)|≤E := by
    dsimp only [D]
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
    exact prime_model_error rp tp room support h _ (fun _ _ => le_rfl)
  have V (j : ℕ) : |D (replace k j)|≤E := by
    dsimp only [D]
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
    apply prime_model_error rp tp room support h
    intro i _
    unfold replace deep
    split_ifs <;> omega
  have actualEq : (∑ P∈monicIrredFinsetK K n,lowerActual h z k (P+h)) =
      S (deep k)-∑ j∈J,(S (deep k)-S (replace k j)) := by
    simp_rw [lower_actual_replacements]
    rw [sum_sub_distrib]
    change S (deep k) - ∑ P∈monicIrredFinsetK K n, ∑ j∈J,
      (actual h z (deep k) (P+h) - actual h z (replace k j) (P+h)) = _
    rw [sum_comm]
    simp only [sum_sub_distrib]
    rfl
  have modelEq : (Iq K n:ℝ)*lowerExpected h z k =
      M (deep k)-∑ j∈J,(M (deep k)-M (replace k j)) := by
    rw [lower_model_replacements,mul_sub,mul_sum]
    unfold M
    simp_rw [mul_sub]
    rfl
  have eq : (n:ℝ)*((∑ P∈monicIrredFinsetK K n,lowerActual h z k (P+h)) -
        (Iq K n:ℝ)*lowerExpected h z k) =
      D (deep k)-∑ j∈J,(D (deep k)-D (replace k j)) := by
    rw [actualEq,modelEq]
    unfold D
    simp only [mul_sub,mul_sum,sum_sub_distrib]
    ring
  rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),←abs_mul,eq]
  calc
    _ ≤ |D (deep k)| + ∑ j∈J,|D (deep k)-D (replace k j)| :=
      (abs_sub ..).trans (add_le_add_right (abs_sum_le_sum_abs ..) _)
    _ ≤ E+∑ _j∈J,(E+E) := add_le_add U
      (sum_le_sum fun j _ => (abs_sub ..).trans (add_le_add U (V j)))
    _ = _ := by simp [J,nsmul_eq_mul]; dsimp [E]; ring

/-- Explicit denominator bound for the actual admissibly rough shifted
prime set. Its main term is positive and of order I_q(n)/z. -/
theorem actual_rough_denominator {R T n z k : ℕ}
    (rp : 0<R) (tp : 0<T) (room : 6*R≤n) (support : 4*(k+2)*z≤R)
    {h : K[X]} (h0 : h≠0) (hz : max 2 (h.natDegree+1)≤z)
    (small : let E := (4/3:ℝ)*Real.exp 12*(1/2:ℝ)^(2*k+2); Real.exp E*E≤1/2) :
    (n:ℝ)*(Iq K n:ℝ) *
      (Real.exp (-(Real.log ((max 2 (h.natDegree+1):ℕ):ℝ)+16))/(2*(z:ℝ))) -
       (2*(z:ℝ)+3)*scaledBudget K R T n ≤ (n:ℝ)*(roughPrimeCount h n z:ℝ) := by
  have pm := Part52DyadicModel.lower_model_positive h0 hz (k:=k) small
  change Real.exp (-(Real.log ((max 2 (h.natDegree+1):ℕ):ℝ)+16))/(2*(z:ℝ)) ≤
    lowerExpected h z k at pm
  have err := lower_error rp tp room support h
  have H : -((2*(z:ℝ)+3)*scaledBudget K R T n) ≤
      (n:ℝ)*((∑ P∈monicIrredFinsetK K n,lowerActual h z k (P+h)) -
      (Iq K n:ℝ)*lowerExpected h z k) := by
    rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),←abs_mul,abs_le] at err
    exact err.1
  have a : (∑ P∈monicIrredFinsetK K n, lowerActual h z k (P+h)) ≤
          (roughPrimeCount h n z:ℝ) := by
    unfold roughPrimeCount
    rw [←sum_boole]
    exact sum_le_sum fun P _ => (actual_bracket h z k (P+h)).1
  have a' := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) n)
  have pm' := mul_le_mul_of_nonneg_left pm
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) (Iq K n)))
  nlinarith only [a',pm',H]

end SuperPolyChar2.Part52DyadicDenominator

#print axioms SuperPolyChar2.Part52DyadicDenominator.lower_error
#print axioms SuperPolyChar2.Part52DyadicDenominator.actual_rough_denominator

