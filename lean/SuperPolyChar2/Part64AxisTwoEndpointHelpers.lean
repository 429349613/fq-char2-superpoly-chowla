import SuperPolyChar2.Part64AxisTwoPay
import SuperPolyChar2.Part64AxisTwoDiagonal
import SuperPolyChar2.Part64AxisTwoOffdiagEventual
import SuperPolyChar2.Part64AxisTwoP6
import SuperPolyChar2.Part64BrunAxisTransfer

/-! Endpoint helpers for the actual lower-side Möbius axis. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK
set_option maxHeartbeats 1200000

/-- Exactly the retained square-part layers; the displayed filter is
redundant once the degree-gap hypotheses of the theorem apply. -/
def axisTwoRetainedDegrees (N d e : ℕ) : Finset ℕ :=
  (range ((Nat.clog 2 N)^2+1)).filter fun b => 2*b+(d+1) ≤ e

theorem axisTwo_retained_fit {N d e : ℕ} {b : ℕ} (h : b∈axisTwoRetainedDegrees N d e) :
    2*b+d+1 ≤ e ∧ b ≤ (Nat.clog 2 N)^2 := by
  obtain ⟨x,y⟩ := mem_filter.mp h
  refine ⟨by omega,Nat.lt_succ_iff.mp (mem_range.mp x)⟩

theorem axisTwo_retained_gap {N d e : ℕ} (h : 3*(Nat.clog 2 N)^2+d ≤ e)
    {b : ℕ} (hb : b∈axisTwoRetainedDegrees N d e) :
    (Nat.clog 2 N)^2-1 ≤ e-2*b-d-1 := by
  have hb' := (axisTwo_retained_fit hb).2
  omega

/-- Scaling the three trimmed-source errors down by one additional
power is enough for the endpoint's unit budget. -/
theorem axisTwo_error_scale {N B : ℕ} (hN : 3 ≤ N) (z : ℝ)
    (hz : z*(N:ℝ)^(B+2) ≤ 3) :
    z*(N:ℝ)^(B+1) ≤ 1 := by
  have h3 : (3:ℝ) ≤ N := by exact_mod_cast hN
  have n0 : (0:ℝ) < N := by linarith
  have q : z*(N:ℝ)^(B+1) ≤ 3/(N:ℝ) := by
    apply (le_div_iff₀ n0).mpr
    rwa [mul_assoc,←pow_succ]
  exact q.trans ((div_le_one n0).mpr h3)

end
end SuperPolyChar2.Part64
#print axioms SuperPolyChar2.Part64.axisTwo_retained_fit
#print axioms SuperPolyChar2.Part64.axisTwo_retained_gap
#print axioms SuperPolyChar2.Part64.axisTwo_error_scale
