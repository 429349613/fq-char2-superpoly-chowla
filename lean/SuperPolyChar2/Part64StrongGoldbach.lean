import SuperPolyChar2.Part64ActualAssembly
import SuperPolyChar2.Part64AxisTwoEndpoint
import SuperPolyChar2.Part64LowEnd
import SuperPolyChar2.Part64ExistenceProjection

/-! # Strong binary Goldbach in characteristic two

For each fixed finite field of characteristic two, the count of ordered
monic irreducible pairs of degrees n and n-1 adding to H has the
asymptotic specified by UniformLimit, uniformly over admissible H.
The final declaration is stated with the exact binary problem signature. -/

namespace SuperPolyChar2.Part64

theorem even_strong_goldbach_asymptotic (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    UniformLimit K :=
  uniform_limit_of_reflected_axis_and_low (goldbach_axis_two_inner_actual K)
    (goldbachLow_cell_power (K:=K) 5)

end SuperPolyChar2.Part64

theorem strong_goldbach_f2t :
    ∃ N₀ : ℕ, ∀ F : Polynomial (ZMod 2), N₀ ≤ F.natDegree →
      (Polynomial.X ^ 2 + Polynomial.X) ∣ F →
      ∃ P Q : Polynomial (ZMod 2), Irreducible P ∧ Irreducible Q ∧
        P.natDegree = F.natDegree ∧ Q.natDegree < F.natDegree ∧ F = P + Q :=
  SuperPolyChar2.Part64.strong_goldbach_f2t_of_uniformLimit
    (SuperPolyChar2.Part64.even_strong_goldbach_asymptotic (ZMod 2))

#print axioms SuperPolyChar2.Part64.even_strong_goldbach_asymptotic
#print axioms strong_goldbach_f2t
