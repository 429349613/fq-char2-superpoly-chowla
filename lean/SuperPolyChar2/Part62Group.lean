import SuperPolyChar2.Part62GroupShift
import SuperPolyChar2.Part62CRT

/-!
# The nonzero frequency of an entire common-divisor class

The residue conditions on X depend only on the fixed quotient of the
screening factor, the second quotient modulus and the first prime.
The normalizing power of two is constant across this class.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Part46f Part46h1
open scoped Classical Topology
noncomputable section

/-- An excluded prime forces both the joint count and its zero term to vanish. -/
private theorem group_bad_zero {N : ℕ} {D E g X₁ Y : Pol}
    (hiD : Irreducible D) (hiE : Irreducible E)
    (hd : 2 < D.natDegree) (he : 2 < E.natDegree) (hbad : ¬IsCoprime X₁ D) :
    joint N D E (g*X₁) (g*Y) - zPair N D E (g*X₁) (g*Y) = 0 := by
  have fail : ¬ ((¬D ∣ g*X₁) ∧ (¬E ∣ g*Y) ∧ gcd (g*X₁) (g*Y) ∣ shift*(D+E)) := by
    intro h
    have cop := hiD.coprime_iff_not_dvd.mpr h.1
    exact hbad cop.of_mul_right_right.symm
  rw [joint_zero_of_bad hiD hiE hd he fail, zPair, ite_eq_right fail, sub_self]

/-- Exact factorization of the unnormalized error as a single inverse-phase
row. The common factor may meet either quotient, and Y and D may overlap. -/
theorem group_error_exact {N b u l : ℕ} {D E Z g Y : Pol}
    (hD : D.Monic) (hE : E.Monic) (hz : Z.Monic) (hg : g.Monic) (hy : Y.Monic)
    (hiD : Irreducible D) (hiE : Irreducible E)
    (hd : 2 < D.natDegree) (he : 2 < E.natDegree)
    (hj : g ∣ shift*(D+E)) (hdg : IsCoprime D g) (hey : IsCoprime E (g*Y))
    (hb : b+Z.natDegree = g.natDegree+u) (hu : 4 ≤ u) (hy4 : 4 ≤ Y.natDegree)
    (hl : l = g.natDegree+u+Y.natDegree) (hn : l-N+2 ≤ u) :
    groupError N b D E Z (g*Y) g =
      (2 : ℝ)^N / 2^l * phaseRow N l u D E g Y (screenQuot Z g) := by
  rw [groupError, group_reindex hz hg hy hb
    (fun P => joint N D E P (g*Y) - zPair N D E P (g*Y)), phaseRow, mul_sum]
  apply sum_congr rfl
  intro X₁ hX
  obtain ⟨hx,xd⟩ := mem_monic_layer.mp hX
  by_cases hs : screenQuot Z g ∣ X₁
  · by_cases hxy : IsCoprime X₁ Y
    · by_cases hc : IsCoprime X₁ D
      · rw [ite_eq_left (And.intro hs hxy), ite_eq_left (And.intro hs (hxy.mul_right hc))]
        exact joint_split hg hx hy hD hE hiD hiE hxy (hdg.mul_right hc.symm) hey hj
          (by omega) hy4 (by omega) (by omega)
      · rw [ite_eq_left (And.intro hs hxy), group_bad_zero hiD hiE hd he hc]
        simp [IsCoprime.mul_right_iff, hc]
    · simp [IsCoprime.mul_right_iff, hxy]
  · simp [hs]

end
end SuperPolyChar2.Part62
