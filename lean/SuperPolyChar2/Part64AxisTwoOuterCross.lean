import SuperPolyChar2.Part64AxisTwoCauchy
import SuperPolyChar2.Part64AxisTwoTruePair

/-! Sum actual unequal pairs over the complete outer measure. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J d e a r : ℕ}
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 1600000

private theorem axisTwo_class_scale (e d a r b : ℕ) (z : ℝ) :
    axisTwoBlockWeight K e d a r b*(z/((qK K:ℝ)^(e-2*b-d-1))^2) =
      z/(((qK K:ℝ)^(e+d+a)*(Iq K r:ℝ))*(qK K:ℝ)^(e-2*b-d-1)) := by
  have q0 : (0:ℝ) < qK K := qK_cast_pos
  unfold axisTwoBlockWeight
  rw [div_mul_div_comm,sq,show ∀ x y : ℝ,x*(y*y)=y*(x*y) by intros;ring]
  exact mul_div_mul_left _ _ (pow_pos q0 _).ne'

private theorem axisTwo_pairs_budget {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (f : ι→ι→ℝ) {N B V : ℝ} (hN : 0 < N) (hc : (T.card:ℝ)=N)
    (hB : 0 ≤ B) (hV : 0 ≤ V) (hf : ∀ x∈T,∀ y∈T.erase x,f x y ≤ B) :
    (∑ x∈T,∑ y∈T.erase x,f x y/(V*N)) ≤ N/V*B := by
  have hh (x) (hx : x∈T) : (∑ y∈T.erase x,f x y) ≤ N*B := by
    refine (sum_le_sum (hf x hx)).trans ?_
    rw [sum_const,nsmul_eq_mul,←hc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset x T))) hB
  have hu : (∑ x∈T,∑ y∈T.erase x,f x y) ≤ N*(N*B) := by
    refine (sum_le_sum hh).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,hc]
  simp_rw [←sum_div]
  refine (div_le_div_of_nonneg_right hu (mul_nonneg hV hN.le)).trans_eq ?_
  rw [mul_comm V,mul_div_mul_left _ _ hN.ne',div_mul_eq_mul_div]

theorem axisTwo_offdiag_bound (ρ : Fin J → ℕ) (S : Finset ℕ) (e d a r : ℕ)
    (β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H : K[X])
    (ht : ∀ b∈S,2*b+d+1 ≤ e) (hr : 0 < r) {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ b∈S,∀ (s : MonicDegK K b) (D : MonicDegK K d)
      (u : degreeLT K d) (c : K),∀ π∈monicIrredFinsetK K r,
      ∀ Q∈axisTwoClass D u c (e-2*b),∀ Q'∈(axisTwoClass D u c (e-2*b)).erase Q,
        (∑ Z : degreeLT K a,
          (axisTwoSignedQ ρ β tag s.val Q.val H D.val a Z.val π*
            star (axisTwoSignedQ ρ β tag s.val Q'.val H D.val a Z.val π)).re) ≤ (qK K:ℝ)^a*B) :
    axisTwoOffDiagonal ρ S e d a r β tag H ≤ 2*B := by
  have hq : 0 < (qK K:ℝ) := qK_cast_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (axisTwo_block_mass K S e d a r ht hr).2 hB)
  simp only [axisTwoOffDiagonal,axisTwoBlocks,sum_mul,sum_sigma,sum_product]
  refine sum_le_sum fun b hb => sum_le_sum fun s _ => sum_le_sum fun D _ => ?_
  have fit := ht b hb
  have reorder (f : degreeLT K a → degreeLT K d → K → K[X] → ℝ) :
      (∑ Z : degreeLT K a,∑ u : degreeLT K d,∑ c : K,∑ π∈monicIrredFinsetK K r,f Z u c π) =
        ∑ u : degreeLT K d,∑ c : K,∑ π∈monicIrredFinsetK K r,∑ Z : degreeLT K a,f Z u c π := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
  rw [reorder,reorder]
  refine sum_le_sum fun u _ => sum_le_sum fun c _ => sum_le_sum fun π hπ => ?_
  let C := axisTwoClass D u c (e-2*b)
  let f := fun (Q Q' : MonicDegK K (e-2*b)) (Z : degreeLT K a) =>
    (axisTwoSignedQ ρ β tag s.val Q.val H D.val a Z.val π*
      star (axisTwoSignedQ ρ β tag s.val Q'.val H D.val a Z.val π)).re
  change (∑ Z : degreeLT K a,axisTwoBlockWeight K e d a r b*
      ((∑ Q∈C,∑ Q'∈C.erase Q,f Q Q' Z)/((qK K:ℝ)^(e-2*b-d-1))^2)) ≤ _
  rw [sum_const,card_univ,card_degreeLTK,nsmul_eq_mul,Nat.cast_pow]
  simp_rw [axisTwo_class_scale]
  simp only [sum_div]
  have swap :
      (∑ Z : degreeLT K a,∑ Q∈C,∑ Q'∈C.erase Q,
        f Q Q' Z/(((qK K:ℝ)^(e+d+a)*(Iq K r:ℝ))*(qK K:ℝ)^(e-2*b-d-1))) =
      ∑ Q∈C,∑ Q'∈C.erase Q,
        (∑ Z : degreeLT K a,f Q Q' Z)/
          (((qK K:ℝ)^(e+d+a)*(Iq K r:ℝ))*(qK K:ℝ)^(e-2*b-d-1)) := by
    rw [sum_comm]
    refine sum_congr rfl fun Q _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun Q' _ => (sum_div ..).symm
  rw [swap]
  have hC : (C.card:ℝ)=(qK K:ℝ)^(e-2*b-d-1) := by
    unfold C
    rw [axisTwo_class_card (by omega),Nat.cast_pow]
  refine (axisTwo_pairs_budget C (fun Q Q' => ∑ Z : degreeLT K a,f Q Q' Z)
    (pow_pos hq _) hC (by positivity)
    (show 0 ≤ (qK K:ℝ)^(e+d+a)*(Iq K r:ℝ) by positivity) (hp b hb s D u c π hπ)).trans_eq ?_
  unfold axisTwoBlockWeight
  ring

end
end SuperPolyChar2.Part64
#print axioms SuperPolyChar2.Part64.axisTwo_offdiag_bound
