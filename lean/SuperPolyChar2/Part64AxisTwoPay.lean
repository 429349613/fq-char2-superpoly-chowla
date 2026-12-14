import SuperPolyChar2.Part64AxisTwoCauchy
import SuperPolyChar2.Part63CompactAxisAbsorb
import SuperPolyChar2.Part63CompactAxisCoupled

/-! Quantitative ledger for the real Orientation 2 endpoint.
The nonnegative diagonal and the signed cross term pay separate budgets. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part32a SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J : ℕ}
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK
set_option maxHeartbeats 1250000

private theorem axisTwo_pay_sq {N B p : ℕ} {T X : ℝ} (hN : 4 ≤ N) (Z W : ℂ)
    (err : ‖Z-W‖*(N:ℝ)^(B+1) ≤ 1)
    (hW : ‖W‖^2 ≤ 2*((N:ℝ)^p)^2*(T+X))
    (hT : T ≤ 1/(N:ℝ)^(2*(B+p)+2)) (hX : X ≤ 1/(N:ℝ)^(2*(B+p)+2)) :
    ‖Z‖*(N:ℝ)^B ≤ 1 := by
  have h4 : (4:ℝ) ≤ N := by exact_mod_cast hN
  have n0 : 0 < (N:ℝ) := by linarith
  have e : ‖Z-W‖*(N:ℝ)^B ≤ 1/N := by
    apply (le_div_iff₀ n0).mpr
    rwa [mul_assoc,←pow_succ]
  have pN : (N:ℝ)^(2*(B+p)) = ((N:ℝ)^B)^2*((N:ℝ)^p)^2 := by
    rw [Nat.mul_comm 2,pow_mul,pow_add,mul_pow]
  have d : (N:ℝ)^(2*(B+p))*(T+X) ≤ 2/(N:ℝ)^2 := by
    have e' : T+X ≤ 2/(N:ℝ)^(2*(B+p)+2) := by
      rw [show (2:ℝ)=1+1 by norm_num,add_div]
      exact add_le_add hT hX
    refine (mul_le_mul_of_nonneg_left e' (by positivity)).trans_eq ?_
    rw [pow_add]
    field_simp
  have hWs : (‖W‖*(N:ℝ)^B)^2 ≤ (2/N)^2 := by
    calc
      _ = ‖W‖^2*((N:ℝ)^B)^2 := mul_pow .. 
      _ ≤ (2*((N:ℝ)^p)^2*(T+X))*((N:ℝ)^B)^2 := mul_le_mul_of_nonneg_right hW (sq_nonneg _)
      _ = 2*((N:ℝ)^(2*(B+p))*(T+X)) := by rw [pN];ring
      _ ≤ 2*(2/(N:ℝ)^2) := mul_le_mul_of_nonneg_left d (by norm_num)
      _ = (2/N)^2 := by field_simp
  have w : ‖W‖*(N:ℝ)^B ≤ 2/N := le_of_sq_le_sq hWs (by positivity)
  calc
    ‖Z‖*(N:ℝ)^B ≤ (‖Z-W‖+‖W‖)*(N:ℝ)^B :=
      mul_le_mul_of_nonneg_right (by simpa using norm_add_le (Z-W) W) (by positivity)
    _ ≤ 1/N+2/N := by rw [add_mul];exact add_le_add e w
    _ ≤ 1 := by rw [←add_div];exact (div_le_one n0).mpr (by linarith)

theorem axisTwo_real_complete_of_bounds (ρ : Fin J → ℕ) (S : Finset ℕ) (r d e a N p B : ℕ)
    (α β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H : K[X])
    (hN : 4 ≤ N) (hS : ∀ b∈S,2*b+d+1 ≤ e) (hr : 0 < r)
    (err : ‖axisTwoSourceSum (N+1) H d e α β tag/(qK K:ℂ)^N-
      axisTwoSignedW ρ S d e a r (compactAxisAlphaClip N p α) β tag H‖*(N:ℝ)^(B+1) ≤ 1)
    (dia : axisTwoDiagonal ρ S e d a r β tag H ≤ 1/(N:ℝ)^(2*(B+p)+2))
    (cross : axisTwoOffDiagonal ρ S e d a r β tag H ≤ 1/(N:ℝ)^(2*(B+p)+2)) :
    ‖axisTwoSourceSum (N+1) H d e α β tag/(qK K:ℂ)^N‖*(N:ℝ)^B ≤ 1 := by
  refine axisTwo_pay_sq hN _ _ err ?_ dia cross
  exact axisTwo_block_cauchy_split ρ S d e a r (compactAxisAlphaClip N p α) β tag H hS hr
    (pow_nonneg (Nat.cast_nonneg _) _) (fun P => (compact_axis_clip_norm N p α P).2)

/-- The spare class dimension is one less than the square of the
clogarithm. It absorbs every fixed power of the degree, including
the actual coefficient moments. -/
theorem axisTwo_diag_power_absorb (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (C : ℝ) (J B : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      C*(N:ℝ)^J / (qK K:ℝ)^((Nat.clog 2 N)^2-1) ≤ 1/(N:ℝ)^B := by
  obtain ⟨c,hc'⟩ := exists_nat_ge C
  let U := c+J+B+2
  filter_upwards [eventually_ge_atTop (2^U : ℕ)] with N hN
  let u := Nat.clog 2 N
  have uU : U ≤ u := (Nat.le_log_of_pow_le (by decide : 1<2) hN).trans (Nat.log_le_clog _ _)
  have que : 2 ≤ qK K := Fintype.one_lt_card
  have bPow : N ≤ qK K^u := (Nat.le_pow_clog (by decide : 1<2) N).trans
    (Nat.pow_le_pow_left que _)
  have u0 : 1 ≤ u := by unfold U at uU;omega
  have qf : 0 < (qK K:ℝ) := qK_cast_pos
  have Nq : 0 < (N:ℝ) := by exact_mod_cast ((pow_pos (by decide : 0 < (2:ℕ)) U).trans_le hN)
  have cu : c ≤ qK K^u := by
    have H : u ≤ 2^u := le_of_lt Nat.lt_two_pow_self
    exact (show c ≤ u by unfold U at uU;omega).trans (H.trans (Nat.pow_le_pow_left que _))
  have hr : (J+B+1)*u ≤ u^2-1 := by
    have D : J+B+2 ≤ u := by unfold U at uU;omega
    have H : (J+B+2)*u ≤ u*u := Nat.mul_le_mul_right _ D
    rw [sq]
    rw [show J+B+2=J+B+1+1 by omega,add_mul,one_mul] at H
    omega
  have G : (qK K:ℝ)^u*((qK K:ℝ)^u)^(J+B) ≤ (qK K:ℝ)^(u^2-1) := by
    rw [←pow_mul,←pow_add]
    -- Return to the integer exponent comparison.
    have hh : u+u*(J+B) ≤ u^2-1 := by
      rwa [show u+u*(J+B)=(J+B+1)*u by ring]
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ qK K by omega)) hh
  rw [div_le_div_iff₀ (pow_pos qf _) (pow_pos Nq _),one_mul, mul_assoc,←pow_add]
  exact (mul_le_mul (hc'.trans (by exact_mod_cast cu))
    (pow_le_pow_left₀ Nq.le (by exact_mod_cast bPow) _) (by positivity) (by positivity)).trans G

end
end SuperPolyChar2.Part64
#print axioms SuperPolyChar2.Part64.axisTwo_real_complete_of_bounds
#print axioms SuperPolyChar2.Part64.axisTwo_diag_power_absorb
