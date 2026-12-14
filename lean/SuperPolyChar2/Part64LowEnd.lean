import SuperPolyChar2.Part64LowActualAverage
import SuperPolyChar2.Part64LowScalar

/-! Low diagonal on the actual unequal-degree Goldbach box. The finite
average is instantiated by the signed Möbius estimates, not supplied as
an input to the arithmetic theorem. -/
namespace SuperPolyChar2.Part64
open Polynomial Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem goldbachLow_cell_explicit :
    ∃ Cq : ℝ, 0 < Cq ∧
    ∀ {n i j r b : ℕ} {h : K[X]},
      20000 ≤ n → 100*i ≤ 11*n → 100*j ≤ 11*n → 7 ≤ r → 500*r ≤ n →
      12000*b ≤ n → (n-1-i-j+r)%2=1 → 16*n ≤ qK K^r →
      h.Monic → h.natDegree=n →
      |goldbachCofactorCell n h i j / (qK K:ℝ)^(n-1)| ≤
        compactLowError n r Cq h + ((i+1:ℕ):ℝ)/(qK K:ℝ)^(b+1) +
          ((j+1:ℕ):ℝ)/(qK K:ℝ)^(b+1) :=
  goldbachLow_cell_explicit_from_average (goldbachLow_actual_average (K:=K))

/-- Uniform on every actual low diagonal cell, including targets with
arbitrary factorizations. The normalization is q^(n-1). -/
theorem goldbachLow_cell_power (B : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ H : K[X], H.Monic → H.natDegree=n → ∀ i j : ℕ,
      100*i≤11*n → 100*j≤11*n →
      |goldbachCofactorCell n H i j / (qK K:ℝ)^(n-1)| * (n:ℝ)^B≤1 :=
  goldbachLow_cell_power_from_average (goldbachLow_actual_average (K:=K)) B

end
end SuperPolyChar2.Part64
