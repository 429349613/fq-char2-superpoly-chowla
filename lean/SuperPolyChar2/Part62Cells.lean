import SuperPolyChar2.Part62Kernel
import SuperPolyChar2.Part62Schedule
import SuperPolyChar2.Part59Exceptions

/-! # Sieve cells, common divisors and the nonzero phase -/

namespace SuperPolyChar2.Part62
open Polynomial Finset Filter Part46f Part59 Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section

def rowCount (j : ℕ) (U V G : Pol) : ℝ :=
  ∑ B ∈ monics K (j-U.natDegree), if U*V*B ∣ G then (1:ℝ) else 0

def fullCell (N i j : ℕ) (D E U V R S : Pol) : ℝ :=
  ∑ B ∈ monics K (i-U.natDegree), ∑ C ∈ monics K (j-R.natDegree),
    joint N D E (U*V*B) (R*S*C)

def fixedDiff (N m l : ℕ) (D E U V R S : Pol) : ℝ :=
  four m l (fun i j => fullCell N i j D E U V R S)

/-- The covariance after expanding the four short sieve weights. -/
def FixedCells : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, Center n m →
    ∀ d : ℕ, cut n ≤ d → d < screen n →
    ∀ D ∈ monicIrredFinsetK K d, ∀ E ∈ monicIrredFinsetK K d, D ≠ E →
      ∀ U V R S : Pol,
      U.Monic → 100000*U.natDegree ≤ n → V.Monic → 100000*V.natDegree ≤ n →
      R.Monic → 100000*R.natDegree ≤ n → S.Monic → 100000*S.natDegree ≤ n →
      |fixedDiff (n-d) m (low n) D E U V R S| ≤ (2:ℝ)^(n-d) / (2:ℝ)^(n/1000)

def groupError (N b : ℕ) (D E Z Q g : Pol) : ℝ :=
  ∑ B ∈ monics K b, if gcd (Z*B) Q = g then
    joint N D E (Z*B) Q - zPair N D E (Z*B) Q else 0

def phaseRow (N l u : ℕ) (D E g Y L : Pol) : ℝ :=
  ∑ X₁ ∈ monics K u, if L ∣ X₁ ∧ IsCoprime X₁ (Y*D) then
    nonzeroPhase N l D E g X₁ Y else 0

def screenQuot (Z g : Pol) : Pol := Z / gcd Z g

def badY (n v : ℕ) (D : Pol) : Finset Pol :=
  (monics K v).filter (fun Y => n < 20 * rho (Y*D))

end
end SuperPolyChar2.Part62
