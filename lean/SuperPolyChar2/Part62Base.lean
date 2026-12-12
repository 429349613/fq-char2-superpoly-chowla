import SuperPolyChar2.Part49eElementaryPrimeShifts
import SuperPolyChar2.Part49d2WeightedTypeI
import SuperPolyChar2.Part61Divisors

/-!
# Arithmetic layers for the binary prime-shift estimate

The same two sieve weights occur on the two divisor layers.  All
bounds in these definitions refer to unnormalized sums.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter Part46a Part46f Part36b1b Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section

abbrev K := ZMod 2
abbrev Pol := Polynomial K

def shift : Pol := X^2 + X

def lg (n : ℕ) := Nat.clog 2 n
def cut (n : ℕ) := (lg n)^2
def depth (n : ℕ) := 2 * cut n + 1
def screen (n : ℕ) := n / (lg n)^3
def low (n : ℕ) := n / 10
def third (n : ℕ) := (n - cut n) / 3
def edge (n : ℕ) := n / 2 - 4 * (lg n)^4
def Center (n m : ℕ) : Prop := edge n < m ∧ m ≤ n / 2

def SignFn (f : Pol → ℤ) : Prop := f = muK ∨ f = lambdaK
def rwgt (s : ℕ) (A : Pol) : ℝ := if Rough s A then 1 else 0
def pwgt (A : Pol) : ℝ := if Irreducible A then 1 else 0
def divs (A : Pol) : ℝ := (monicDivisorsK A).card
def bare (n : ℕ) (F : Pol) : Prop := band (cut n) (screen n - 1) F = ∅
def approx (n : ℕ) : Pol → ℝ := Part46i.roughWeight K (screen n) (depth n)

def layerSum (j : ℕ) (w : Pol → ℝ) (F : Pol) : ℝ :=
  ∑ B ∈ monics K j, if B ∣ F then w B * w (F / B) else 0

def contrast (n m : ℕ) (F : Pol) : ℝ :=
  layerSum m (approx n) F - layerSum (low n) (approx n) F

def shiftSum (f : Pol → ℤ) (n j : ℕ) (w v : Pol → ℝ) : ℝ :=
  ∑ B ∈ monics K j, ∑ C ∈ monics K (n-j), w B * v C * (f (B*C+shift) : ℝ)

/-- Arbitrary short weights and a divisor-bounded long weight. -/
def ThirdBound : Prop :=
  ∀ T : ℕ, ∀ᶠ n : ℕ in atTop, ∀ f : Pol → ℤ, SignFn f →
    ∀ d : ℕ, cut n ≤ d → 3*d + cut n ≤ n →
    ∀ α β : Pol → ℝ, (∀ A ∈ monics K (n-d), |α A| ≤ divs A) →
      (∀ D ∈ monics K d, |β D| ≤ 1) →
        |Part49b.bilinearSum f shift n d α β| ≤ (2:ℝ)^n / (n:ℝ)^T

/-- A mixed moment of two distinct prime rows of the same degree. -/
def CrossBound : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, Center n m →
    ∀ d : ℕ, cut n ≤ d → d < screen n →
    ∀ D ∈ monicIrredFinsetK K d, ∀ E ∈ monicIrredFinsetK K d, D ≠ E →
      |∑ A ∈ monics K (n-d), contrast n m (D*A+shift) * contrast n m (E*A+shift)| ≤
        (2:ℝ)^(n-d) / (2:ℝ)^(n/2000)

/-- The positive count when neither small factors nor a middle prime are present. -/
def BareBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, low n ≤ j → j ≤ n/2 →
    (∑ B ∈ monics K j, ∑ A ∈ monics K (n-j),
      if bare n (B*A+shift) then rwgt (screen n) B * rwgt (screen n) A else 0) ≤
        C * (2:ℝ)^n * (lg n:ℝ)^11 / (n:ℝ)^3

def CenterBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ f : Pol → ℤ, SignFn f →
    ∀ m : ℕ, Center n m →
      |shiftSum f n m (rwgt (screen n)) (rwgt (screen n))| ≤
        C * (2:ℝ)^n * (lg n:ℝ)^11 / (n:ℝ)^3

def PairBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ f : Pol → ℤ, SignFn f →
    ∀ m : ℕ, Center n m →
      |shiftSum f n m pwgt pwgt| ≤ C * (2:ℝ)^n * (lg n:ℝ)^11 / (n:ℝ)^3

def OuterBound : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ f : Pol → ℤ, SignFn f →
    |(sieveSum f shift n (third n) (edge n) : ℝ)| ≤ (2:ℝ)^n / (n:ℝ)^4

def PrimeBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ f : Pol → ℤ, SignFn f →
    |Part47h.primeMean f shift n| ≤ C * (lg n:ℝ)^15 / (n:ℝ)^2

end
end SuperPolyChar2.Part62
