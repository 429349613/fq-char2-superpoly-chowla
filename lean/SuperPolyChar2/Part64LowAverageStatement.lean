import SuperPolyChar2.Part64LowTraceVariance
import SuperPolyChar2.Part63LowDiagonalActualAverage

/-! The exact finite two-cofactor bound with the trace-restricted axes.
This definition stores the interface for the purely scalar step, not an
arithmetic assumption in the endpoint theorem. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part32a Part39a Part36b1b
open SuperPolyChar2.Part63
open scoped Classical BigOperators
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

def GoldbachLowActualAverageStatement (K : Type*) [Field K] [Fintype K] : Prop :=
    ∃ Cq : ℝ, 0 < Cq ∧
    ∀ {n a r k m u : ℕ} {h : K[X]} (_hn : 2000 ≤ n) (_hh : h ≠ 0)
    (_hdeg : h.natDegree ≤ n) (_ha : n/1000 ≤ a) (_hk₀ : 1 ≤ k)
    (_hr : 0 < r) (_hra : r ≤ a) (_hm : r+2*m=a+1) (_hk : r+a=2*k+1)
    (s Q e : Fin 2 → K[X]) (ρ : Fin 2 → ℕ)
    (_hs : ∀ i, (s i).Monic) (_hQm : ∀ i, (Q i).Monic) (_hQsq : ∀ i, Squarefree (Q i))
    (_he₀ : (e 0).degree < ((2*(s 0).natDegree+(Q 0).natDegree+a:ℕ):WithBot ℕ))
    (_he₁ : (e 1).IsMonicOfDegree (2*(s 1).natDegree+(Q 1).natDegree+a+1))
    (_hh₀ : IsCoprime ((s 0)^2*Q 0) h) (_hh₁ : IsCoprime ((s 1)^2*Q 1) h)
    (_hlift : ((s 0)^2*Q 0)*e 1 = ((s 1)^2*Q 1)*e 0+h)
    (_hρ : Function.Injective ρ)
    (_hGap : ∀ i, 2*(s i).natDegree+(Q i).natDegree+r+6*(n/1000)+3 ≤ ρ i)
    (_hRoom : 2*ρ 0+5*(n/1000)+3 ≤ m) (_hOther : ρ 1+6*(n/1000)+3 ≤ m)
    (_hρFit : ρ 0+ρ 1 ≤ m)
    (_hsu : ∀ i, (s i).natDegree ≤ u) (_hku : 3*u ≤ k) (_hHu : 3*u ≤ n/1000)
    (_hFit : ∀ i, (s i).natDegree+(Q i).natDegree+2*u ≤ k)
    (Axes : Finset K[X]) (_hAxes : Axes.Nonempty)
    (_hAxis : ∀ π ∈ Axes, IsMonicOfDegree π r ∧ Irreducible π ∧
      IsCoprime π (((s 1)^2*Q 1)*((s 0)^2*Q 0)*h) ∧
      coeffTrace π ≠ lowForbiddenTrace (Q 1) (e 1))
    (_hC : compactLowWitnessDensity (ρ 0) ((s 1)^2*Q 1) ((s 0)^2*Q 0) *
      compactLowWitnessDensity (ρ 1) ((s 1)^2*Q 1) ((s 0)^2*Q 0) ≠ 0),
    let D := (s 1)^2*Q 1
    let M := (s 0)^2*Q 0
    let C := compactLowWitnessDensity (ρ 0) D M * compactLowWitnessDensity (ρ 1) D M
    let B := compactLowWitnessCap k (ρ 0) (ρ 1) (s 0) (Q 0) (s 1) (Q 1)
    let B₁ := ((((s 1).natDegree+(Q 1).natDegree+k)/ρ 1:ℕ):ℝ)
    let H := n/1000
    let L := (r+(Q 0).natDegree+(Q 1).natDegree+h.natDegree)/2
    |𝔼 Z : MonicDegK K a, if IsCoprime h (D*(M*Z.val+e 0)) then
      (∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) Z.val):ℝ)) else 0| ≤
      √(2*(B+C)^2/((Axes.card:ℝ)*C^2)+4*B^2/(C^2*(qK K:ℝ)^r)) +
      Cq*(B/C)*(qK K:ℝ)^(-(1/4000:ℝ)*(n:ℝ)) +
      ((monicDivisorsK h).card:ℝ) *
        (B*(compactLowCubicRate K (ρ 0) H +
          (((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 0).natDegree) +
           ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-(s 1).natDegree))) +
          B₁ * ((L/ρ 0:ℕ):ℝ)/(qK K:ℝ)^(min k (ρ 0)))/C

end
end SuperPolyChar2.Part64
