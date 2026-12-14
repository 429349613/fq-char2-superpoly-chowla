import SuperPolyChar2.Part63MovingTwinAssembly
import SuperPolyChar2.Part63MovingSingular

/-! Actual Euler-product normalization; both analytic limits remain hypotheses.
This recovered file requires a fresh compiler check. -/
namespace SuperPolyChar2.Part63
open Polynomial Filter Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem moving_uniform_twin_count_actual_singular
    {cut : ℕ → ℕ → ℕ}
    (H : MovingAnalyticObligations (fun _ (h : K[X]) => movingSingular h) cut) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
      dist ((n:ℝ)^2 * (MovingPrimePower.twins n h).card /
        ((qK K : ℝ)^n * movingSingular h)) 1 < ε := by
  apply moving_uniform_twin_count_of_bands (c := (1:ℝ)/9) (by norm_num) _ H
  exact Eventually.of_forall (fun _ _ hh => movingSingular_ge_ninth hh.2.2)

theorem moving_eventually_pairs_actual_singular
    {cut : ℕ → ℕ → ℕ}
    (H : MovingAnalyticObligations (fun _ (h : K[X]) => movingSingular h) cut) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ h : K[X], MovingPrimePower.Admissible n h →
      ∃ P Q : K[X], P.Monic ∧ P.natDegree = n ∧ Irreducible P ∧
        Q.Monic ∧ Q.natDegree = n ∧ Irreducible Q ∧ P ≠ Q ∧ Q = P+h ∧ P+Q = h := by
  apply moving_eventually_pairs_of_bands (c := (1:ℝ)/9) (by norm_num) _ H
  exact Eventually.of_forall (fun _ _ hh => movingSingular_ge_ninth hh.2.2)

end
end SuperPolyChar2.Part63
