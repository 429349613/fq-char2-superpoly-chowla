import SuperPolyChar2.Part64BrunAxisTwoInsert
import SuperPolyChar2.Part64AxisTwoCauchy
import SuperPolyChar2.Part64BrunAxisTwoBBox

/-!
# Actual signed W is the block engine input

The shift to Z uses the entire affine trace stratum, not a selected
subset. The canonical squarefree factor Q is still under its gate.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part34 Part36b1b Part46f Part32a
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology BigOperators
noncomputable section
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {N d e r J : ℕ} {H : K[X]}

private theorem gb_axisTwo_ite_sum {ι : Type*} (S : Finset ι) (p : Prop)
    [Decidable p] (f : ι→ℂ) :
    (if p then ∑ x∈S,f x else 0) = ∑ x∈S, if p then f x else 0 := by
  by_cases hp : p <;> simp [hp]

set_option maxHeartbeats 2100000 in
theorem axisTwo_withW_eq_signed (ρ : Fin J → ℕ) (S : Finset ℕ) (r : ℕ)
    (hde : d+e≤N) (hS : ∀ b∈S,2*b≤e) (α β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) :
    axisTwoWithW ρ r N d H (compactAxisKept K e S) (axisTwoTrueCoeff H α β tag) /
      (qK K:ℂ)^N =
      axisTwoSignedW ρ S d e (N-e-d) r α β tag H := by
  let a := N-e-d
  let f (s Q : K[X]) : ℂ :=
    let M := s^2*Q
    ∑ D : MonicDegK K d,
      if IsCoprime M D.val ∧ IsCoprime (M*D.val) H then
        ∑ B∈axisTwoBRows M D.val H (N+1-e),
          let A := (M*B.val+H)/ₘ D.val
          axisTwoTrueCoeff H α β tag M D.val A B.val * axisTwoWeight ρ r s Q H A
      else 0
  have hs : axisTwoWithW ρ r N d H (compactAxisKept K e S) (axisTwoTrueCoeff H α β tag) =
      ∑ M∈compactAxisKept K e S, f (sqPartK M.val) (sqfCoreK M.val) := by
    unfold axisTwoWithW axisTwoTrueRows
    refine sum_congr rfl fun M _ => ?_
    dsimp only [f]
    rw [← (sqPartK_props M.property.1).2.2.2]
  rw [hs,compact_axis_square_sum S hS f,axisTwoSignedW,show e+d+a=N by dsimp only [a]; omega]
  apply congrArg (fun x => x/(qK K:ℂ)^N)
  refine sum_congr rfl fun b _ => sum_congr rfl fun s _ => ?_
  simp only [sum_filter]
  simp_rw [f,gb_axisTwo_ite_sum (univ : Finset (MonicDegK K d))]
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  have hrow (Q : MonicDegK K (e-2*b)) :
      (if Squarefree Q.val then
        if IsCoprime (s.val^2*Q.val) D.val ∧ IsCoprime (s.val^2*Q.val*D.val) H then
          ∑ B∈axisTwoBRows (s.val^2*Q.val) D.val H (N+1-e),
            axisTwoTrueCoeff H α β tag (s.val^2*Q.val) D.val ((s.val^2*Q.val*B.val+H)/ₘ D.val) B.val *
              axisTwoWeight ρ r s.val Q.val H ((s.val^2*Q.val*B.val+H)/ₘ D.val)
        else 0 else 0) =
      ∑ Z : degreeLT K a, axisTwoSignedRow ρ r α β tag s.val Q.val H D.val a Z.val := by
    by_cases hQ : Squarefree Q.val
    · by_cases hg : IsCoprime (s.val^2*Q.val) D.val ∧ IsCoprime (s.val^2*Q.val*D.val) H
      · rw [ite_eq_left hQ,ite_eq_left hg]
        let W (B : K[X]) : ℂ :=
          let A := (s.val^2*Q.val*B+H)/ₘ D.val
          axisTwoTrueCoeff H α β tag (s.val^2*Q.val) D.val A B * axisTwoWeight ρ r s.val Q.val H A
        change (∑ B∈axisTwoBRows (s.val^2*Q.val) D.val H (N+1-e), W B.val) = _
        rw [axisTwo_trueB_box_sum (H:=H) ((s.property.1.pow 2).mul Q.property.1) D hg.1 hde W]
        refine sum_congr rfl fun Z _ => ?_
        have hT := axisTwo_trace_mul_square s.property.1 Q.property.1
        have hb : axisTwoB D.val (axisTwoBStar (s.val^2*Q.val) H D.val) (N-e-d)
            ((s.val^2*Q.val).nextCoeff+H.nextCoeff+D.val.nextCoeff+1) Z.val =
            axisTwoBReal s.val Q.val H D.val a Z.val := by
          rw [axisTwoBReal,hT]
        rw [hb]
        unfold axisTwoSignedRow
        rw [ite_eq_left (show Squarefree Q.val ∧ IsCoprime (s.val^2*Q.val) D.val ∧
          IsCoprime (s.val^2*Q.val*D.val) H from ⟨hQ,hg⟩)]
        unfold W axisTwoTrueCoeff
        by_cases ge : IsCoprime (axisTwoBReal s.val Q.val H D.val a Z.val) H
        · simp only [ite_eq_left ge]
          unfold axisTwoAReal
          ring
        · simp only [ite_eq_right ge,zero_mul]
      · rw [ite_eq_left hQ,ite_eq_right hg]
        symm
        apply sum_eq_zero
        intro Z _
        exact ite_eq_right (fun h => hg h.2)
    · rw [ite_eq_right hQ]
      symm
      apply sum_eq_zero
      intro Z _
      exact ite_eq_right (fun h => hQ h.1)
  simp_rw [hrow]
  rw [sum_comm]

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.axisTwo_withW_eq_signed
