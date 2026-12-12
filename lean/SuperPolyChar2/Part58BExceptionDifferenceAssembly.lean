import SuperPolyChar2.Part58BExceptionDifferenceBudget
import SuperPolyChar2.Part58BExceptionRowInjection

/-! # The difference estimate on the actual residual rows -/
namespace SuperPolyChar2.Part58BExceptions
open Polynomial Finset Filter Part58 Part58BExceptionDifferential
open scoped Topology

/-- The base-solution term and the independent costs in w and c
together give the third of the six pointwise estimates. -/
theorem square_difference {H : R} (hh : H ≠ 0) (hdeg : H.natDegree ≤ 2) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≤ n, ∀ j ℓ s : ℕ, squareRange n i j ℓ s →
      (squareRows H n i j ℓ s).card / (2:ℝ)^n ≤
        (2:ℝ)^(differenceExp n (j-i : ℕ) ℓ + (n:ℝ)/1000) := by
  filter_upwards [absorb_square_sum 9] with n hsum
  intro i hi j ℓ s hr
  obtain ⟨hij,_,ht,_,_⟩ := hr
  have hb := all_squares_difference (x:=ℓ) (n:=n) hh hdeg hij (by omega)
  refine le_trans ?_ (hb.trans (hsum i hi _))
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (squareRows_le_blockCount (H:=H) (n:=n) (i:=i) (j:=j) (ℓ:=ℓ) (s:=s))

end SuperPolyChar2.Part58BExceptions
#print axioms SuperPolyChar2.Part58BExceptions.square_difference
