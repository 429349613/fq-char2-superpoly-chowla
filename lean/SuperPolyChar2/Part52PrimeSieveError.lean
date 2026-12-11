import SuperPolyChar2.Part52PrimeDiscrepancy
import SuperPolyChar2.Part52PrimeAverage

/-! # Substituting the local model in weighted prime sieve sums -/
namespace SuperPolyChar2.Part52PrimeSieveError

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part47e Part48b Part52PrimeDiscrepancy
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

noncomputable def residueCount (n : ℕ) (m a : K[X]) : ℕ :=
  ((monicIrredFinsetK K n).filter (fun P => m ∣ P-a)).card

noncomputable def localModel (n : ℕ) (m : K[X]) : ℝ :=
  (Iq K n:ℝ)/(residueUnitCount m:ℝ)

theorem discrepancy_real (n : ℕ) (m a : K[X]) :
    discrepancy n m a = |(residueCount n m a:ℝ)-localModel n m| := by
  unfold discrepancy residueCount localModel
  rw [←Complex.ofReal_natCast, ←Complex.ofReal_natCast, ←Complex.ofReal_natCast,
    ←Complex.ofReal_div, ←Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- No new error is incurred on passing from individual prime progression
counts to any one bounded finite sieve expansion. -/
theorem weighted_squarefree_error {R n : ℕ}
    (w : ∀ k : Fin (R+1), SquarefreeModuli K k.val → ℝ)
    (a : ∀ k : Fin (R+1), SquarefreeModuli K k.val → K[X])
    {W : ℝ} (hW : ∀ k m, |w k m|≤W) :
    |(∑ k : Fin (R+1), ∑ m : SquarefreeModuli K k.val,
        w k m*(residueCount n m.1.1 (a k m):ℝ)) -
      (∑ k : Fin (R+1), ∑ m : SquarefreeModuli K k.val,
        w k m*localModel n m.1.1)| ≤
      W * ∑ k : Fin (R+1), ∑ m : SquarefreeModuli K k.val,
        discrepancy n m.1.1 (a k m) := by
  simp only [←sum_sub_distrib,←mul_sub,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro k _
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro m _
  rw [abs_mul,←discrepancy_real]
  exact mul_le_mul_of_nonneg_right (hW k m) (norm_nonneg _)

/-- Safely replace the inadmissible classes by the unit class 1, when
their original coefficient is zero. This is the use at the shifted
output a=-h. -/
theorem shift_residue_replacement {R n : ℕ} (h : K[X])
    (w : ∀ k : Fin (R+1), SquarefreeModuli K k.val → ℝ)
    (support : ∀ k m, ¬ IsCoprime h m.1.1 → w k m=0) :
    ∃ a : ∀ k : Fin (R+1), SquarefreeModuli K k.val → K[X],
      (∀ k m, IsCoprime (a k m) m.1.1) ∧
      ∀ k m, w k m*(residueCount n m.1.1 (-h):ℝ) =
        w k m*(residueCount n m.1.1 (a k m):ℝ) := by
  classical
  refine ⟨fun k m => if IsCoprime h m.1.1 then -h else 1, ?_, ?_⟩
  · intro k m
    by_cases hc : IsCoprime h m.1.1
    · change IsCoprime (if IsCoprime h m.1.1 then -h else 1) m.1.1
      rw [ite_eq_left hc]
      exact hc.neg_left
    · simp [hc,isCoprime_one_left]
  · intro k m
    by_cases hc : IsCoprime h m.1.1
    · simp [hc]
    · simp [support k m hc]

variable [CharP K 2]

/-- The finite quantitative progression discrepancy budget, before
division by the prime degree. -/
noncomputable def scaledBudget (K : Type*) [Field K] [Fintype K] (R T n : ℕ) : ℝ :=
  Real.exp 3 * ((R:ℝ)+1)^2 *
    ((qK K:ℝ)^T*(T:ℝ)*(Part52PrimeAverage.rate K T)^n +
      ((n:ℝ)+1)^4*(qK K:ℝ)^(n-T) +
      (qK K:ℝ)^R*Part52PrimeAverage.sqrtCost K n)

/-- Apply the complete all-moduli prime discrepancy estimate to a
finite bounded sieve expansion of the output P+h. -/
theorem shifted_weighted_bound {R T n : ℕ} (rp : 0<R) (tp : 0<T) (room : 6*R≤n)
    (h : K[X]) (w : ∀ k : Fin (R+1), SquarefreeModuli K k.val → ℝ)
    {W : ℝ} (W0 : 0≤W) (hW : ∀ k m, |w k m|≤W)
    (support : ∀ k m, ¬ IsCoprime h m.1.1 → w k m=0) :
    (n:ℝ) *
      |(∑ k : Fin (R+1), ∑ m : SquarefreeModuli K k.val,
          w k m*(residueCount n m.1.1 (-h):ℝ)) -
        (∑ k : Fin (R+1), ∑ m : SquarefreeModuli K k.val,
          w k m*localModel n m.1.1)| ≤ W*scaledBudget K R T n := by
  classical
  obtain ⟨a,ha,e⟩ := shift_residue_replacement (n:=n) h w support
  simp_rw [e]
  apply (mul_le_mul_of_nonneg_left (weighted_squarefree_error (n:=n) w a hW)
    (Nat.cast_nonneg n)).trans
  rw [mul_left_comm (n:ℝ) W]
  exact mul_le_mul_of_nonneg_left (Part52PrimeAverage.total_squarefree_discrepancy rp tp room a ha) W0

end SuperPolyChar2.Part52PrimeSieveError

#print axioms SuperPolyChar2.Part52PrimeSieveError.weighted_squarefree_error
#print axioms SuperPolyChar2.Part52PrimeSieveError.shift_residue_replacement
#print axioms SuperPolyChar2.Part52PrimeSieveError.shifted_weighted_bound
