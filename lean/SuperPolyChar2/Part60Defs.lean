import SuperPolyChar2.Part59Rows
import SuperPolyChar2.Part59Switch

/-!
# Marked divisors at the smaller field threshold

For the same monic equation B C = Q D + h, the weight always uses C,D.
One summation fixes B,D, the other B,Q. No squarefree condition is imposed
on the unmarked complementary factors.
-/

namespace SuperPolyChar2.Part60

open Finset Polynomial Part46f Part59 Char2Chowla.Part27a1
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

structure MarkedDegrees (n j d : ℕ) : Prop where
  size : 2000 ≤ n
  lower : 7*n/10 < j
  upper : j ≤ n
  pos : 1 ≤ d
  le : d ≤ n

def markedRow (h : K[X]) (j : ℕ) (B D : K[X]) : ℝ :=
  (muK D : ℝ) * ∑ C ∈ monics K j,
    if IsCoprime (B*C) h ∧ D ∣ B*C+h then (muK C : ℝ) else 0

def markedBlock (h : K[X]) (n j d : ℕ) : ℝ :=
  ∑ B ∈ monics K (n-j), ∑ D ∈ monics K d, markedRow h j B D

def dualRow (h : K[X]) (j d : ℕ) (Q B : K[X]) : ℝ :=
  ∑ C ∈ monics K j, ∑ D ∈ monics K d,
    if B*C = Q*D+h then
      (if IsCoprime B h then monicSign h C D true else 0)
    else 0

def markedLong (h : K[X]) (n : ℕ) : ℝ :=
  ∑ j ∈ Ioc (7*n/10) n, ∑ d ∈ Icc 1 n, (j:ℝ)*d*markedBlock h n j d

/-- Only the double sign is required, and only on the residual domain. -/
def DeepProfiles (h : K[X]) : Prop :=
  ∀ ⦃n j d : ℕ⦄, MarkedDegrees n j d → 14*j < 15*d →
    ∀ ⦃Q B : K[X]⦄, Q ∈ monics K (n-d) → B ∈ monics K (n-j) →
      admissible h Q B → 1000 * (rho Q + rho B) ≤ n →
    ∀ ⦃C₀ Z₀ : K[X]⦄, C₀.degree < Q.degree →
      Z₀.natDegree ≤ max (B.natDegree - 1) (2 - Q.natDegree) →
      B * C₀ = Q * Z₀ + h →
      HasSignProfile (qK K) 4 (j+d) (j+d-n) (rho Q + rho B)
        (signSum h Q B C₀ Z₀ (j+d-n) true)

/-- A single unit residue class modulo an arbitrary monic squarefree modulus. -/
def MobiusProgressions (K : Type*) [Field K] [Fintype K] : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧
    ∀ j : ℕ, ∀ M a : K[X], M.Monic → Squarefree M → IsCoprime a M →
      200 * M.natDegree ≤ 187 * j →
      |∑ C ∈ monics K j, if M ∣ C-a then (muK C : ℝ) else 0| ≤
        A * (qK K:ℝ)^(j - M.natDegree) * (81 : ℝ)^(j - M.natDegree) *
          (qK K:ℝ)^(-((j - M.natDegree:ℕ):ℝ) / 2)

end
end SuperPolyChar2.Part60
