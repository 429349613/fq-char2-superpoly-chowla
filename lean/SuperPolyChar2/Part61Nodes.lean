import SuperPolyChar2.Part61Critical
import SuperPolyChar2.Part61BadRoots
import SuperPolyChar2.Part61Multiplicity

/-! # Critical degree and multiplicity conditions for one regular row -/

namespace SuperPolyChar2.Part61

open Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Every bad critical factor enters E with its full multiplicity in W. -/
def Nodes (n L : ℕ) (M A u E : K[X]) : Prop :=
  let W := criticalBase M A L + M * u
  W ≠ 0 ∧ M.natDegree + (L / 2 - n / 10000) ≤ W.natDegree ∧
    W.natDegree ≤ M.natDegree + L / 2 ∧
    ∀ P : K[X], P.Monic → Irreducible P → P ∣ W →
      (P ^ 2 ∣ W ∨ P ∣ M) → P ^ multK W P ∣ E

/-- A critical prime on the multiplier is necessarily repeated there.
This supplies the second branch of the bad-root product cover. -/
theorem nodes_of_regular {M A E : K[X]} {n L : ℕ} (hm : M.Monic)
    (ha : A.natDegree ≤ max (M.natDegree - 1) 2) (hc : IsCoprime A M)
    (hk : 2 ≤ L / 2 - n / 10000) (u : degreeLT K (L / 2))
    (hu : ¬ u.val.degree < ↑(L / 2 - n / 10000))
    (hW : criticalBase M A L + M * u.val ≠ 0)
    (he : badRootProduct M (criticalBase M A L + M * u.val) ∣ E) :
    Nodes n L M A u.val E := by
  refine ⟨hW, critical_top hm ha hk u hu, ?_, ?_⟩
  · rw [critical_exact_degree hm ha hk u hu]
    apply Nat.add_le_add_left
    split
    · exact le_rfl
    · have un : u.val ≠ 0 := by
        intro hz
        simp [hz] at hu
      exact (natDegree_lt_of_mem_degreeLTK u.property un).le
  · intro P hpm hp hdiv hbad
    refine dvd_trans (badRootProduct_cover hm hW hpm hp hdiv ?_) he
    rcases hbad with hrep | hmul
    · exact Or.inl hrep
    · right
      by_contra hs
      exact simple_root_avoidance hc hp hmul hs L u.val hdiv

end SuperPolyChar2.Part61
