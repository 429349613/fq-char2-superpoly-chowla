import SuperPolyChar2.Part63MovingPrimePower
import SuperPolyChar2.Part63MovingSingular

/-! Unequal-degree strong Goldbach targets, ordered counts and the
normalization for a fixed field of characteristic two. -/

namespace SuperPolyChar2.Part64

open Polynomial Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology

noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- Over the binary field both linear primes must divide the target. -/
def Admissible (n : ℕ) (H : K[X]) : Prop :=
  H.Monic ∧ H.natDegree = n ∧ (qK K = 2 → (X * (X + 1) : K[X]) ∣ H)

/-- The short entry determines the ordered pair; its complement is in
the degree-`n` monic layer. -/
def shortPrimePairs (n : ℕ) (H : K[X]) : Finset K[X] :=
  (Part46f.monics K (n - 1)).filter
    fun Q => Irreducible Q ∧ Q + H ∈ Part46f.monics K n ∧ Irreducible (Q + H)

def count (n : ℕ) (H : K[X]) : ℕ := (shortPrimePairs n H).card

def scale [CharP K 2] (n : ℕ) (H : K[X]) : ℝ :=
  (qK K : ℝ) ^ (n - 1) * Part63.movingSingular H

def UniformLimit (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ H : K[X], Admissible n H →
      dist ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * count n H / scale n H) 1 < ε

theorem witnesses_of_count_pos [CharP K 2] {n : ℕ} {H : K[X]}
    (hc : 0 < count n H) :
    ∃ P Q : K[X], P.Monic ∧ Q.Monic ∧ Irreducible P ∧ Irreducible Q ∧
      P.natDegree = n ∧ Q.natDegree = n - 1 ∧ H = P + Q := by
  obtain ⟨Q, hQ⟩ := Finset.card_pos.mp hc
  unfold shortPrimePairs at hQ
  obtain ⟨hQm, hQi, hPm, hPi⟩ := Finset.mem_filter.mp hQ
  obtain ⟨hQmo, hQd⟩ := Part46h1.mem_monic_layer.mp hQm
  obtain ⟨hPmo, hPd⟩ := Part46h1.mem_monic_layer.mp hPm
  refine ⟨Q + H, Q, hPmo, hQmo, hPi, hQi, hPd, hQd, ?_⟩
  rw [add_comm Q H, add_assoc, CharTwo.add_self_eq_zero, add_zero]

end
end SuperPolyChar2.Part64

