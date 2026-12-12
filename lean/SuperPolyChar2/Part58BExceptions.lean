import SuperPolyChar2.Part58BExceptionCommonRows
import SuperPolyChar2.Part58BExceptionReversedRows
import SuperPolyChar2.Part58BExceptionHighestRows
import SuperPolyChar2.Part58BExceptionDifferenceAssembly
import SuperPolyChar2.Part58BExceptionCollisionRows
import SuperPolyChar2.Part58BExceptionCofactorBudget
import SuperPolyChar2.Part58BExceptionQTwoBudget
import SuperPolyChar2.Part58BExceptionOddBudget
import SuperPolyChar2.Part58BExceptionOrbits
import SuperPolyChar2.Part58BExceptionSmallRows
import SuperPolyChar2.Part58BExceptionDividingLeft

/-! # Part 58B: the elementary arithmetic exception bounds

This module closes the complementary large-prime-square screen. It
does not estimate the signed correlation of the surviving fibres.
-/
namespace SuperPolyChar2.Part58BExceptions
open Polynomial Finset Filter Part58 Char2Chowla.Part27a1 Part36b1b
open scoped Classical Topology

/-- On the indicated true quadruple set, all six bounds are now theorems,
not additional analytic inputs. -/
theorem actual_square_estimates {H : R} (hh : H ≠ 0) (hd : H.natDegree ≤ 2) :
    SquareEstimates H := by
  filter_upwards [square_difference hh hd, square_derivative hh hd,
    Part58B.Collision.squareRows_collision hh hd, eventually_ge_atTop (7000:ℕ)] with n hdif hder hcol hn
  intro i hi j hj ℓ hℓ s hs hr
  have hij : i ≤ j := hr.1
  have room : i+j ≤ n := by
    have e := hr.2.2.1
    omega
  have big : 4 < ℓ := by
    have e := hr.2.2.2.1
    omega
  refine ⟨common_square_normalized room (by omega),
    reversed_rows_normalized hh (by omega) hr,hdif i hi j ℓ s hr,
    highest_square_normalized hh hd big hn hij hj,
    hcol i hi j hj ℓ hℓ s hs hr,hder i hi j ℓ s hr⟩

/-- Unconditional complementary large-square budget for each reduced shift. -/
theorem actual_square_screen {H : R} (hh : H ≠ 0) (hd : H.natDegree ≤ 2) :
    Tendsto (fun n : ℕ => blockMass (squareBlock H) n / (2:ℝ)^n) atTop (𝓝 0) :=
  weighted_square_screen (actual_square_estimates hh hd)


/-- Sum the same unconditional residual screen over every removed common
factor of the fixed shift, using the unreduced cofactor weights. -/
theorem actual_square_all_reductions :
    Tendsto (fun n : ℕ => (∑ g ∈ monicDivisorsK h,
        blockMass (liftedSquareBlock (h/g) g.natDegree) n) / (2:ℝ)^n)
      atTop (𝓝 0) := by
  apply weighted_square_all_reductions
  intro g hg
  have h0 : h ≠ 0 := Part54CStripBinaryBox.shift_monic.ne_zero
  obtain ⟨gm,⟨z,hz⟩⟩ := (mem_monicDivisorsK h0).mp hg
  have hz0 := right_ne_zero_of_mul (hz ▸ h0)
  have E : h/g=z := by rw [hz,mul_div_cancel_left₀ _ gm.ne_zero]
  rw [E]
  apply actual_square_estimates hz0
  have D : z ∣ h := ⟨g,by rw [hz,mul_comm]⟩
  have hdg : z.natDegree ≤ h.natDegree := natDegree_le_of_dvd D h0
  simpa only [h,Part54CStripBinaryBox.shift_natDegree] using hdg

/-- Sum of the named complementary arithmetic exception screens. This
majorant may count a row twice. It does not count an exceptional loss of
activity after the final pole-coset decomposition. -/
noncomputable def arithmeticExceptionMass (H : R) (n : ℕ) : ℝ :=
  blockMass (squareBlock H) n + blockMass leftCofactorMass n + blockMass rightCofactorMass n +
    blockMass (fun N i j => ((oddRows H N i j).card : ℝ)) n +
    blockMass (qTwoZeroBlock H) n + blockMass (qTwoPowerfulBlock H) n +
    blockMass (fun N i j => ((Part58BExceptionSmallRows.rows H N i j).card : ℝ)) n +
    blockMass (Part58BExceptionDividingLeft.leftMass H) n

theorem weighted_arithmetic_exception_screens {H : R} (hh : H ≠ 0) (hd : H.natDegree ≤ 2) :
    Tendsto (fun n : ℕ => arithmeticExceptionMass H n / (2:ℝ)^n) atTop (𝓝 0) := by
  have H1 := (actual_square_screen hh hd).add weighted_left_cofactor
  have H2 := H1.add weighted_right_cofactor
  have H3 := H2.add (weighted_odd_rows H)
  have H4 := H3.add (weighted_QTwo_zero hh)
  have H5 := H4.add (weighted_QTwo_powerful hh)
  have H6 := H5.add (Part58BExceptionSmallRows.weighted_small_rows hh)
  have M := H6.add (Part58BExceptionDividingLeft.weighted_left_screen H)
  simpa only [arithmeticExceptionMass,add_div,add_zero] using M
end SuperPolyChar2.Part58BExceptions

#print axioms SuperPolyChar2.Part58BExceptions.actual_square_estimates
#print axioms SuperPolyChar2.Part58BExceptions.actual_square_screen

#print axioms SuperPolyChar2.Part58BExceptions.actual_square_all_reductions

#print axioms SuperPolyChar2.Part58BExceptions.weighted_arithmetic_exception_screens
