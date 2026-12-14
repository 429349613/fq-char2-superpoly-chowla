import SuperPolyChar2.Part64PrimeReduction
import SuperPolyChar2.Part63S94SpliceExact

/-! Exact six-term compact splice with different degrees in the two rows.
No interchange of the degree layers is used. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Part63 Part63.S94Splice Part46f Part46h1
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

def compactCorrelation (x : ℝ) (n : ℕ) (H : K[X]) : ℝ :=
  movingGatedBracket (n-1) H
    (movingSmoothWeight (n-1) (s86SmoothDegreeWeight x (n-1)))
    (movingSmoothWeight n (s86SmoothDegreeWeight x n))

theorem compactCorrelation_channels (x : ℝ) {n : ℕ} (hn : 1<n) {H : K[X]}
    (hm : H.Monic) (hd : H.natDegree=n) :
    let N := n-1
    let D₀ := movingSmoothDivisor (K:=K) N (s86SmoothDegreeWeight x N)
    let D₁ := movingSmoothDivisor (K:=K) n (s86SmoothDegreeWeight x n)
    let G₀ := movingSmoothCofactor (K:=K) N (s86SmoothDegreeWeight x N)
    let G₁ := movingSmoothCofactor (K:=K) n (s86SmoothDegreeWeight x n)
    let C₀ := movingSmoothDivisor (K:=K) N (hWeight x N)
    let C₁ := movingSmoothDivisor (K:=K) n (hWeight x n)
    let B := movingGatedBracket N H
    compactCorrelation x n H =
      B D₀ movingLambda + B movingLambda D₁ - B D₀ D₁ - B C₀ D₁ - B D₀ C₁ + B G₀ G₁ := by
  dsimp only
  unfold compactCorrelation movingGatedBracket
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro Q _
  by_cases hq : IsCoprime H Q.val
  · simp only [ite_eq_left hq]
    have hQ : Q.val ∈ monics K (n-1) := mem_monic_layer.mpr Q.property
    have hP := short_add_mem (by omega) hm hd hQ
    have a := movingSmoothWeight_complement (by omega : 0<n-1) hQ (s86SmoothDegreeWeight x (n-1))
    have b := movingSmoothWeight_complement (by omega : 0<n) hP (s86SmoothDegreeWeight x n)
    rw [movingSmoothWeight_eq_sub, actual_divisor_collar x (by omega) hQ] at a
    rw [movingSmoothWeight_eq_sub, actual_divisor_collar x (by omega) hP] at b
    rw [a,b,movingSmoothWeight_eq_sub,movingSmoothWeight_eq_sub]
    ring
  · simp [hq]
end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.compactCorrelation_channels

