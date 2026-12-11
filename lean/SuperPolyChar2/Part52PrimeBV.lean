import SuperPolyChar2.Part52PrimeBudget

/-! # Reusable squarefree prime progression distribution -/

namespace SuperPolyChar2.Part52

open Polynomial Finset Filter Char2Chowla.Part27a1
open Part48b Part52PrimeDiscrepancy Part52PrimeBudget Part52PrimeSieveError
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

/-- Explicit zero-Weil bound for summed absolute discrepancies over
squarefree moduli and independently chosen reduced classes. -/
theorem squarefree_prime_bv_bound {R T n : ℕ} (rp : 0<R) (tp : 0<T) (room : 6*R≤n)
    (a : ∀ k : Fin (R+1), SquarefreeModuli K k.val → K[X])
    (ha : ∀ k m, IsCoprime (a k m) m.1.1) :
    (n:ℝ)*∑ k : Fin (R+1), ∑ m : SquarefreeModuli K k.val,
      discrepancy n m.1.1 (a k m) ≤ scaledBudget K R T n :=
  Part52PrimeAverage.total_squarefree_discrepancy rp tp room a ha

/-- The sum of absolute discrepancies beats every inverse polynomial
relative to the monic layer, uniformly in the chosen reduced classes. -/
theorem squarefree_prime_bv (A : ℕ) (R : ℕ → ℕ)
    (rp : ∀ᶠ n in atTop, 0<R n) (room : ∀ᶠ n in atTop, 6*R n≤n)
    (a : ∀ n : ℕ, ∀ k : Fin (R n+1), SquarefreeModuli K k.val → K[X])
    (ha : ∀ n k m, IsCoprime (a n k m) m.1.1) :
    Tendsto (fun n : ℕ =>
      ((∑ k : Fin (R n+1), ∑ m : SquarefreeModuli K k.val,
        discrepancy n m.1.1 (a n k m)) / (qK K:ℝ)^n) * (n:ℝ)^A) atTop (𝓝 0) := by
  let E (n : ℕ) := ∑ k : Fin (R n+1), ∑ m : SquarefreeModuli K k.val,
    discrepancy n m.1.1 (a n k m)
  have nonneg (n) : 0≤E n := by
    apply sum_nonneg; intro _ _; apply sum_nonneg; intro _ _
    exact norm_nonneg _
  change Tendsto (fun n => E n/(qK K:ℝ)^n*(n:ℝ)^A) atTop (𝓝 0)
  apply squeeze_zero' (Eventually.of_forall fun n => by
    exact mul_nonneg (div_nonneg (nonneg n) (by positivity)) (by positivity)) _
    (budget_vanishes (K:=K) A R room)
  have cube : Tendsto cubeCut atTop atTop := by
    unfold cubeCut
    exact (tendsto_nat_floor_atTop (α:=ℝ)).comp
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [rp,room,cube.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with n rpn hr ct nn
  have e : E n≤(n:ℝ)*E n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show (1:ℝ)≤n by exact_mod_cast nn) (nonneg n)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (e.trans (squarefree_prime_bv_bound rpn ct hr (a n) (ha n)))
      (by positivity)) (by positivity)

end SuperPolyChar2.Part52

#print axioms SuperPolyChar2.Part52.squarefree_prime_bv_bound
#print axioms SuperPolyChar2.Part52.squarefree_prime_bv
