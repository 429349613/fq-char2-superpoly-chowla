import SuperPolyChar2.Part53AdditiveVaughanArithmetic
import SuperPolyChar2.Part53InfiniteSingular
import SuperPolyChar2.Part54CStripBinaryBox
import SuperPolyChar2.Part47eArithmeticInputs

/-! # Part 58: binary fixed-shift single-wall arithmetic -/
namespace SuperPolyChar2.Part58
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part36b1b Part46f Part47e
open scoped Classical
noncomputable section

abbrev R := (ZMod 2)[X]
def h : R := Part54CStripBinaryBox.shift
def S : ℝ := Part53InfiniteSingular.singularSeries h
def L (n : ℕ) : ℕ := 9*n/20
def Lambda (f : R) : ℝ := (Part53AdditiveVaughanArithmetic.mangoldt f : ℝ)
def w (n : ℕ) (a : R) : ℝ := (muK a : ℝ)*((n:ℝ)-a.natDegree)
def U (n : ℕ) (f : R) : ℝ :=
  ∑ a ∈ monicDegLeFinsetK (ZMod 2) (L n), if a ∣ f then w n a else 0
def V (n : ℕ) (f : R) : ℝ := Lambda f - U n f
def bracket (n : ℕ) (A B : R → ℝ) : ℝ :=
  ∑ f ∈ monics (ZMod 2) n, A f * B (f+h)

/-- Degree coefficients before the two finite partial summations. -/
def mixedKernel (i : ℕ) : ℝ :=
  ∑ a ∈ monics (ZMod 2) i, if IsCoprime h a then (muK a : ℝ) / (residueUnitCount a : ℝ) else 0
def pairKernel (i j : ℕ) : ℝ :=
  ∑ a ∈ monics (ZMod 2) i, ∑ c ∈ monics (ZMod 2) j,
    if gcd a c ∣ h then (muK a : ℝ)*(muK c : ℝ) / (2:ℝ)^(lcm a c).natDegree else 0

end
end SuperPolyChar2.Part58
