import SuperPolyChar2.Part54CStripError
import SuperPolyChar2.Part54CStripPolynomialError

/-! # Completing the actual binary transition error estimate -/
namespace SuperPolyChar2.Part54CStripErrorComplete

open Polynomial Finset Filter UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part54CStripBinaryBox Part54CStripOuterReindex Part54CStripZeroMode
open Part54CStripPolynomialError Part54CStripBoxes Part54CStripError Part49c
open scoped Classical
noncomputable local instance : DecidableEq F := Classical.decEq F

private theorem sqrt_pow_two (m : ℕ) :
    Real.sqrt ((2:ℝ)^m)=(2:ℝ)^((m:ℝ)/2) := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  congr 1
  ring

set_option maxHeartbeats 800000 in
/-- Both-incomplete row, using the actual binary Fourier rectangle. -/
theorem short_row_estimate : ShortRowEstimate := by
  intro n A a b c am bm cm cs ac bc cc ab ha hb sa sb
  obtain ⟨t,⟨_,ht⟩,_⟩ := compatible_target cm ab.symm
  have U := (Part46l5.unit_mk_iff c shift).mpr cc.symm
  have ut : IsCoprime t c := by
    have v : IsUnit (AdjoinRoot.mk c (a*b) * AdjoinRoot.mk c t) := ht ▸ U.neg
    exact (Part46l5.unit_mk_iff c t).mp (isUnit_of_mul_isUnit_right v)
  have ar : AdjoinRoot.mk shift a * AdjoinRoot.mk shift (1:F[X])=1 := by
    rw [map_one,mul_one,(coprime_shift_iff_mk a).mp ac.symm]
  have bs : AdjoinRoot.mk shift b * AdjoinRoot.mk shift (1:F[X])=1 := by
    rw [map_one,mul_one,(coprime_shift_iff_mk b).mp bc.symm]
  have row := rowCount_eq_hyperbola am bm (r:=1) (s:=1) (by simp) (by simp) ha hb ar bs ab.symm ht
  have H := hyperbola_error (c:=c) (Q:=shift) (J:=shift) (C:=1) (D:=1) (t:=t) cm cs
    (by omega) (A-a.natDegree-2) (n-A-b.natDegree-2) sa.le sb.le cc.symm cc.symm ut
  have Z : (2:ℝ)^((A-a.natDegree-2)+(n-A-b.natDegree-2)) *
      (Part47e.residueUnitCount c:ℝ)/(2:ℝ)^(2*c.natDegree) = balancedMain n (a,b,c) := by
    calc
      _ = (2:ℝ)^(A-a.natDegree-2) * (2:ℝ)^(n-A-b.natDegree-2) *
          (Part47e.residueUnitCount c:ℝ)/((2:ℝ)^c.natDegree)^2 := by
        rw [pow_add,←pow_mul,mul_comm c.natDegree 2]
      _ = _ := zero_mode_eq_main ha hb ab
  rw [←row,Z,sqrt_pow_two] at H
  let countWith (d : DecidableEq F) : ℕ := by
    let _ := d
    exact (normalizedFactors c).toFinset.card
  have hc : countWith (ZMod.decidableEq 2) = countWith (Classical.decEq F) :=
    congrArg countWith (Subsingleton.elim _ _)
  change |_ - _| ≤ (4:ℝ)^(countWith (ZMod.decidableEq 2)) * _ at H
  change |_ - _| ≤ (4:ℝ)^(countWith (Classical.decEq F)) * _
  rwa [hc] at H

/-- Unconditional actual box main/error separation in both scheduled windows. -/
theorem eventual_box_error :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ n : ℕ in atTop, ∀ A : ℕ,
      A∈Icc (topMark (qK F) shift.natDegree n+1) (n/2) ∨
        A∈Icc (Part47f.roughCut n) (n/3) →
      |boxMass shift n A-mainMass n| ≤ C*(2:ℝ)^((95/100:ℝ)*n) :=
  Part54CStripError.eventual_box_error short_row_estimate

end SuperPolyChar2.Part54CStripErrorComplete

#print axioms SuperPolyChar2.Part54CStripErrorComplete.short_row_estimate
#print axioms SuperPolyChar2.Part54CStripErrorComplete.eventual_box_error
