import SuperPolyChar2.Part54CStripBoxes
import SuperPolyChar2.Part54CStripBinaryBox
import SuperPolyChar2.Part55OrdinaryProfile

/-! # Common normalization of the zero mode for the binary shift -/
namespace SuperPolyChar2.Part54CStripZeroMode
open Polynomial Finset Part47e Part54CStripBinaryBox
open scoped Classical

noncomputable def modelRow (r : F[X]×F[X]×F[X]) : ℝ :=
  if IsCoprime r.2.2 (r.1*r.2.1) then
    (residueUnitCount r.2.2:ℝ) /
      ((2:ℝ)^r.1.natDegree * (2:ℝ)^r.2.1.natDegree * ((2:ℝ)^r.2.2.natDegree)^2)
  else 0

noncomputable def balancedMain (n : ℕ) (r : F[X]×F[X]×F[X]) : ℝ :=
  (2:ℝ)^(n-4) * modelRow r

theorem zero_mode_eq_main {n A : ℕ} {a b c : F[X]}
    (hA : a.natDegree+2≤A) (hB : b.natDegree+2≤n-A)
    (hc : IsCoprime c (a*b)) :
    (2:ℝ)^(A-a.natDegree-2) * (2:ℝ)^(n-A-b.natDegree-2) *
      (residueUnitCount c:ℝ) / ((2:ℝ)^c.natDegree)^2 = balancedMain n (a,b,c) := by
  unfold balancedMain modelRow
  dsimp only
  rw [ite_eq_left hc]
  have e : (A-a.natDegree-2)+(n-A-b.natDegree-2)+a.natDegree+b.natDegree=n-4 := by omega
  have E : (2:ℝ)^(A-a.natDegree-2) * (2:ℝ)^(n-A-b.natDegree-2) *
      (2:ℝ)^a.natDegree * (2:ℝ)^b.natDegree = (2:ℝ)^(n-4) := by
    rw [←pow_add,←pow_add,←pow_add,e]
  field_simp
  linear_combination (residueUnitCount c : ℝ) * E

end SuperPolyChar2.Part54CStripZeroMode
#print axioms SuperPolyChar2.Part54CStripZeroMode.zero_mode_eq_main
