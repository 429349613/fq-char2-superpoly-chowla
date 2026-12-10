import Lean.Elab.Tactic.Omega

/-! # Integer degree margins for the single-prime witness schedule

The gap variable is the unscaled integer n − 3B. Each margin below
is retained before taking an asymptotic limit, including when B/n
approaches one third. No estimate for a bilinear sum is assumed here.
-/

namespace SuperPolyChar2.Part45c

/-- The witness degree is rounded down and the axis degree is adjusted up
by at most one to make the total axis degree odd. -/
theorem third_integer_margins {A B n g R : Nat}
    (hn : A + B = n) (hg : 3 * B + g = n)
    (hwide : n ≤ 5 * B) (hgap : 400 ≤ g)
    (hfreeze : R ≤ 2 + 2 * (g / 400) + 4 * (g / 100)) :
    let r := g / 20 + (A + g / 20 + 1) % 2
    let d := (A + r) / 2
    let m := A - d
    let t := B + 3 * g / 20
    let margin := g / 400
    A + r = 2 * d + 1 ∧
    d + m = A ∧
    B + margin ≤ t ∧
    d ≤ 2 * t ∧
    d + B < 3 * t ∧
    r + 2 * margin < B ∧
    t + r ≤ d + 1 ∧
    r + 2 * t + 2 * margin + margin ≤ d + B ∧
    t + margin + R ≤ m ∧
    d + B - t + margin + R ≤ m ∧
    m - R - t < t ∧
    2 * margin < g / 100 := by
  dsimp
  repeat' apply And.intro
  all_goals omega

end SuperPolyChar2.Part45c
