import SuperPolyChar2.Part64AxisTwoJointSchedule
import SuperPolyChar2.Part63CompactAxisPacking

/-! Project the real fixed-prime diagonal moment and P6 cost to the
two scalar budgets read by the final arithmetic bridge. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J N e d a r : ℕ}
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK
set_option maxHeartbeats 1200000

theorem axisTwo_density_on_kept (ρ : Fin J → ℕ) (S : Finset ℕ)
    (hN : 4 ≤ N) (he : e ≤ N)
    (hρ : ∀ i,0 < ρ i ∧ ρ i ≤ N ∧ 4*N ≤ qK K^ρ i) :
    ∀ M∈compactAxisKept K e S,1 ≤ compactWitnessDensity ρ M.val*(N:ℝ)^(2*J) := by
  intro M _
  apply compact_axis_density_lower M.property.1.ne_zero hN ρ
  intro i
  refine ⟨(hρ i).1,(hρ i).2.1,?_⟩
  rw [M.property.2]
  exact (Nat.mul_le_mul_left _ he).trans (hρ i).2.2

/-- The exact diagonal denominator accepts a scalar moment with arbitrary
fixed exponent, rather than a subexponential pointwise divisor bound. -/
theorem axisTwo_diag_of_actual_moment (ρ : Fin J → ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (H : K[X]) (hN : 2 ≤ N) (hr : 0 < r)
    (hg : 3*(Nat.clog 2 N)^2+d ≤ e)
    (B E : ℕ)
    (pay : (qK K:ℝ)*(N:ℝ)^(6*J+2*E)/(qK K:ℝ)^((Nat.clog 2 N)^2-1) ≤ 1/(N:ℝ)^B)
    (hm : ∀ π∈monicIrredFinsetK K r,
      axisTwoDiagSum ρ (axisTwoRetainedDegrees N d e) e d a β tag H π/
        (qK K:ℝ)^(e+d+a) ≤ (qK K:ℝ)*(N:ℝ)^(6*J)*((N:ℝ)+2)^E) :
    axisTwoDiagonal ρ (axisTwoRetainedDegrees N d e) e d a r β tag H ≤ 1/(N:ℝ)^B := by
  have n2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have w : ((N:ℝ)+2)^E ≤ (N:ℝ)^(2*E) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  refine (axisTwo_diagonal_reindex ρ _ e d a r ((Nat.clog 2 N)^2-1) β tag H
    (fun _ hb => axisTwo_retained_gap hg hb) hr (C:=(qK K:ℝ)*(N:ℝ)^(6*J+2*E)) ?_).trans pay
  intro π hπ
  refine (hm π hπ).trans ((mul_le_mul_of_nonneg_left w (by positivity)).trans_eq ?_)
  rw [mul_assoc,←pow_add]

end
end SuperPolyChar2.Part64
#print axioms SuperPolyChar2.Part64.axisTwo_density_on_kept
#print axioms SuperPolyChar2.Part64.axisTwo_diag_of_actual_moment
