import SuperPolyChar2.Part53AdditiveVaughanArithmetic

/-!
# Relative sign estimates: arithmetic definitions

We impose the unit condition before switching divisors. In the second
orientation the complement has degree strictly greater than half, so the
middle degree occurs only once.
-/

namespace SuperPolyChar2.Part59

open Finset Polynomial Part46f Part53AdditiveVaughanArithmetic
open Char2Chowla.Part27a1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

def unitCorrelation (h : K[X]) (n : ℕ) : ℝ :=
  ∑ F ∈ monics K n, if IsCoprime F h then (mangoldt F : ℝ) * (mangoldt (F + h) : ℝ) else 0

def unitProgression (h C : K[X]) (n : ℕ) : ℝ :=
  ∑ F ∈ monics K n, if IsCoprime F h ∧ C ∣ F + h then (mangoldt F : ℝ) else 0

def shortContribution (h : K[X]) (n J : ℕ) : ℝ :=
  ∑ j ∈ range (J+1), ∑ C ∈ monics K j, -(j:ℝ) * (muK C : ℝ) * unitProgression h C n

def pairWeight (h : K[X]) (n j k : ℕ) (Q C Z : K[X]) : ℝ :=
  if IsCoprime (Q * Z) h then
    (j:ℝ) * (muK C : ℝ) * ((k:ℝ) * (muK Q : ℝ)
      + if 2*k < n then ((n-k:ℕ) : ℝ) * (muK Z : ℝ) else 0)
  else 0

def relativeRow (h : K[X]) (n j k : ℕ) (Q B : K[X]) : ℝ :=
  ∑ C ∈ monics K j, ∑ Z ∈ monics K (n-k),
    if B*C = Q*Z + h then pairWeight h n j k Q C Z else 0

def degreeBlock (h : K[X]) (n j k : ℕ) : ℝ :=
  ∑ Q ∈ monics K k, ∑ B ∈ monics K (n-j), relativeRow h n j k Q B

def longContribution (h : K[X]) (n J : ℕ) : ℝ :=
  ∑ j ∈ Ioc J n, ∑ k ∈ range (n/2+1), degreeBlock h n j k

end

end SuperPolyChar2.Part59
