import SuperPolyChar2.Part64AssemblyAlgebra
import SuperPolyChar2.Part64CollarSplice
import SuperPolyChar2.Part64PowerTail

/-! The two fixed-cofactor collars survive; the seven divisor-only terms
are paid by the genuine unequal layer corner theorem. -/
namespace SuperPolyChar2.Part64

open Polynomial Finset Filter Part63 Part63.S94Splice Part63.S86CaseTwo Part46f Part46h1
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section
attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def divisorPair (x : ℝ) (n : ℕ) (H : K[X]) (a b : DivisorWeightKind) : ℝ :=
  movingGatedBracket (n-1) H (movingSmoothDivisor (n-1) (divisorWeight a x (n-1)))
    (movingSmoothDivisor n (divisorWeight b x n))

def unequalDivisorShell (x : ℝ) (n : ℕ) (H : K[X]) : ℝ :=
  divisorPair x n H .collar .fixed + divisorPair x n H .collar .rem -
  divisorPair x n H .collar .rev + divisorPair x n H .fixed .collar +
  divisorPair x n H .rem .collar - divisorPair x n H .rev .collar +
  divisorPair x n H .collar .collar

def criticalLeft (x : ℝ) (n : ℕ) (H : K[X]) : ℝ :=
  movingGatedBracket (n-1) H (movingSmoothCollar (n-1) (s86SmoothDegreeWeight x (n-1)))
    (fixedGammaUnnormalized n)

def criticalRight (x : ℝ) (n : ℕ) (H : K[X]) : ℝ :=
  movingGatedBracket (n-1) H (fixedGammaUnnormalized (n-1))
    (movingSmoothCollar n (s86SmoothDegreeWeight x n))

omit [CharP K 2] in
private theorem mixedMangoldt_eq (n : ℕ) (H : K[X]) :
    mixedMangoldt n H = movingGatedBracket (n-1) H movingLambda movingLambda := by
  rw [mixedMangoldt, movingGatedBracket, monics,
    sum_image Subtype.val_injective.injOn]
  rfl

omit [CharP K 2] in
theorem unequal_exact_gap (x : ℝ) {n : ℕ} (hn : 1<n) {H : K[X]} (ha : Admissible n H) :
    mixedMangoldt n H - compactCorrelation x n H =
      - criticalLeft x n H - criticalRight x n H + unequalDivisorShell x n H := by
  rw [mixedMangoldt_eq]
  unfold compactCorrelation criticalLeft criticalRight unequalDivisorShell divisorPair movingGatedBracket
  simp only [← sum_add_distrib, ← sum_sub_distrib, ← sum_neg_distrib, divisorWeight]
  apply sum_congr rfl
  intro Q _
  have hQ : Q.val ∈ monics K (n-1) := mem_monic_layer.mpr Q.property
  have hP := short_add_mem (by omega) ha.1 ha.2.1 hQ
  by_cases hq : IsCoprime H Q.val
  · simp only [ite_eq_left hq]
    have w₀ := movingSmoothWeight_complement (by omega : 0<n-1) hQ (s86SmoothDegreeWeight x (n-1))
    have w₁ := movingSmoothWeight_complement (by omega : 0<n) hP (s86SmoothDegreeWeight x n)
    rw [w₀, w₁, fixed_low_splice, fixed_low_splice]
    rw [← actual_fixedGamma (n-1) (by omega) hQ, ← actual_fixedGamma n (by omega) hP]
    rw [cofactor_eq_divisor_reverse (n-1) (uWeight x (n-1)) Q.val, cofactor_eq_divisor_reverse n (uWeight x n) (Q.val + H)]
    rw [actual_divisor_collar x (by omega) hQ, actual_divisor_collar x (by omega) hP]
    ring
  · simp [hq]

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.unequal_exact_gap

