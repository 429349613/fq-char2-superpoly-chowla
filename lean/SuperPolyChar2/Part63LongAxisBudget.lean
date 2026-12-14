import Lean

/-! The long-axis budget after the arithmetic Plancherel estimate. All
exponents are doubled to avoid rounding in the half-length of the box. -/
namespace SuperPolyChar2.Part63

/-- Select an integer axis with the required parity and strict margins.
The assumption leaves room for the one-bit parity adjustment. -/
theorem exists_axis_with_slack (n d e s : Int)
    (hs : 1 ≤ s) (hde : e ≤ d) (hroom : 4*s+4 ≤ n-2*d) :
    ∃ r m : Int, s ≤ r ∧ n-d-e-r+1 = 2*m ∧
      s ≤ m ∧ 3*d-e-n-r-1 ≤ -s ∧ r ≤ n-d-e-2*s := by
  let a := n-d-e
  let g := max 0 (3*d-e-n)
  let x := g+s
  let z := (a-x+1) % 2
  have hz0 : 0 ≤ z := Int.emod_nonneg _ (by decide)
  have hz2 : z < 2 := Int.emod_lt_of_pos _ (by decide)
  have hj : a - x + 1 = 2 * ((a-x+1) / 2) + z := by
    dsimp [z]
    omega
  have hg0 : 0 ≤ g := Int.le_max_left _ _
  have hg1 : 3*d-e-n ≤ g := Int.le_max_right _ _
  have hg2 : g ≤ a - (4*s+4) := by
    apply Int.max_le.mpr
    constructor
    · dsimp [a]
      omega
    · dsimp [a]
      omega
  refine ⟨x+z, (a-x+1)/2, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp [x,a] at *
  all_goals omega

/-- Adding the exact ratio multiplicity replaces one exponent by a maximum,
rather than paying the entire degree of the prime axis. -/
theorem bessel_exponent_after_multiplicity (d e n r b m : Int)
    (hm : 2*m = n-d-e-r+1) :
    (3*d-e-n-r-1)-2*b + 2*(max 0 (r+e-(d-2*b))) =
      max ((3*d-e-n-r-1)-2*b) (-2*m+2*b) := by
  by_cases h : 0 ≤ r+e-(d-2*b)
  · rw [Int.max_eq_right h, Int.max_eq_right (by omega)]
    omega
  · rw [Int.max_eq_left (by omega), Int.max_eq_left (by omega)]
    omega

/-- A small squarepart does not consume the strictly negative margin. -/
theorem bessel_exponent_negative (d e n r b m s : Int)
    (hb : 0 ≤ b) (hsmall : 2*b ≤ s) (hm : 2*m = n-d-e-r+1)
    (hmLower : s ≤ m) (hgap : 3*d-e-n-r-1 ≤ -s) :
    (3*d-e-n-r-1)-2*b + 2*(max 0 (r+e-(d-2*b))) ≤ -s := by
  rw [bessel_exponent_after_multiplicity d e n r b m hm]
  exact Int.max_le.mpr ⟨by omega, by omega⟩

end SuperPolyChar2.Part63
