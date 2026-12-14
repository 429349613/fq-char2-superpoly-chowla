import SuperPolyChar2.Part64AxisTwoCauchy

/-! The exact loss from equal Q is the reciprocal of the actual two-label class size. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J d e a r : ℕ}
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK
set_option maxHeartbeats 1500000

/-- A complete pre-normalized diagonal sum on the true physical rows. -/
def axisTwoDiagSum (ρ : Fin J → ℕ) (S : Finset ℕ) (e d a : ℕ)
    (β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H π : K[X]) : ℝ :=
  ∑ b∈S,∑ s : MonicDegK K b,∑ D : MonicDegK K d,∑ Z : degreeLT K a,
    ∑ Q : MonicDegK K (e-2*b),‖axisTwoSignedQ ρ β tag s.val Q.val H D.val a Z.val π‖^2

private theorem axisTwo_diag_scale (e d a r b : ℕ) (z : ℝ) :
    axisTwoBlockWeight K e d a r b*(z/((qK K:ℝ)^(e-2*b-d-1))^2) =
      (z/((qK K:ℝ)^(e+d+a)*(Iq K r:ℝ)))*(1/(qK K:ℝ)^(e-2*b-d-1)) := by
  have q0 : (0:ℝ) < qK K := qK_cast_pos
  unfold axisTwoBlockWeight
  rw [div_mul_div_comm,sq,show ∀ x y : ℝ,x*(y*y)=y*(x*y) by intros;ring]
  rw [mul_div_mul_left _ _ (pow_pos q0 _).ne',div_mul_div_comm,mul_one]

theorem axisTwo_diagonal_reindex (ρ : Fin J → ℕ) (S : Finset ℕ) (e d a r L : ℕ)
    (β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H : K[X])
    (hl : ∀ b∈S,L ≤ e-2*b-d-1) (hr : 0 < r) {C : ℝ}
    (hc : ∀ π∈monicIrredFinsetK K r,
      axisTwoDiagSum ρ S e d a β tag H π/(qK K:ℝ)^(e+d+a) ≤ C) :
    axisTwoDiagonal ρ S e d a r β tag H ≤ C/(qK K:ℝ)^L := by
  have hq : 1 ≤ (qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  have I0 : 0 < (Iq K r:ℝ) := axisTwo_Iq_pos hr
  have s0 : (0:ℝ) < (qK K:ℝ)^L := by positivity
  have mass : (∑ π∈monicIrredFinsetK K r,
      axisTwoDiagSum ρ S e d a β tag H π/((qK K:ℝ)^(e+d+a)*(Iq K r:ℝ))) ≤ C := by
    simp only [←div_div,←sum_div]
    rw [sum_div]
    refine (div_le_iff₀ I0).mpr ?_
    refine (sum_le_sum hc).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    rfl
  refine le_trans ?_ (div_le_div_of_nonneg_right mass s0.le)
  rw [axisTwoDiagonal,axisTwoBlocks,sum_sigma]
  simp only [axisTwoDiagSum,sum_div]
  rw [sum_comm (s:=monicIrredFinsetK K r)]
  refine sum_le_sum fun b hb => ?_
  simp only [sum_product]
  rw [sum_comm (s:=monicIrredFinsetK K r)]
  refine sum_le_sum fun s _ => ?_
  rw [sum_comm (s:=monicIrredFinsetK K r)]
  refine sum_le_sum fun D _ => ?_
  rw [sum_comm (s:=monicIrredFinsetK K r)]
  refine sum_le_sum fun Z _ => ?_
  let f := fun (Q : MonicDegK K (e-2*b)) (π : K[X]) =>
    ‖axisTwoSignedQ ρ β tag s.val Q.val H D.val a Z.val π‖^2/
      ((qK K:ℝ)^(e+d+a)*(Iq K r:ℝ))/(qK K:ℝ)^L
  change _ ≤ ∑ π∈monicIrredFinsetK K r,∑ Q,f Q π
  have rf : (∑ π∈monicIrredFinsetK K r,∑ Q,f Q π) =
      ∑ Q,∑ π∈monicIrredFinsetK K r,f Q π := sum_comm
  rw [rf,←axisTwo_class_sum D]
  refine sum_le_sum fun u _ => sum_le_sum fun c _ => ?_
  have rc : (∑ Q∈axisTwoClass D u c (e-2*b),∑ π∈monicIrredFinsetK K r,f Q π) =
      ∑ π∈monicIrredFinsetK K r,∑ Q∈axisTwoClass D u c (e-2*b),f Q π := sum_comm
  rw [rc]
  refine sum_le_sum fun π _ => ?_
  unfold axisTwoBlockDiag
  dsimp only
  rw [axisTwo_diag_scale]
  simp only [sum_div,sum_mul]
  refine sum_le_sum fun Q _ => ?_
  unfold f
  rw [←div_eq_mul_one_div]
  exact div_le_div_of_nonneg_left (by positivity) s0 (pow_le_pow_right₀ hq (hl b hb))

end
end SuperPolyChar2.Part64
#print axioms SuperPolyChar2.Part64.axisTwo_diagonal_reindex
