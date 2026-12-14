import SuperPolyChar2.Part64AxisTwoClasses
import SuperPolyChar2.Part64AxisTwoSourceReindex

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
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {N d e : ℕ} {H : K[X]}

set_option maxHeartbeats 1000000 in
theorem axisTwo_trueB_box_sum {M : K[X]}
    (hM : M.Monic) (D : MonicDegK K d) (hc : IsCoprime M D.val) (hde : d+e≤N)
    {V : Type*} [AddCommMonoid V] (f : K[X]→V) :
    (∑ B∈axisTwoBRows M D.val H (N+1-e), f B.val) =
      ∑ Z : degreeLT K (N-e-d),
        f (axisTwoB D.val (axisTwoBStar M H D.val) (N-e-d)
          (M.nextCoeff+H.nextCoeff+D.val.nextCoeff+1) Z.val) := by
  let a := N-e-d
  let b := axisTwoBStar M H D.val
  let τ := M.nextCoeff+H.nextCoeff+1
  let c := M.nextCoeff+H.nextCoeff+D.val.nextCoeff+1
  let B (Z : degreeLT K a) := axisTwoB D.val b a c Z.val
  have hd : d<N+1-e := by omega
  have ha : N+1-e-d-1=a := by dsimp only [a]; omega
  have hn : e+d+a+1=N+1 := by dsimp only [a]; omega
  have hb : b.degree < (d:WithBot ℕ) := by
    have h := (axisTwo_B_star_spec (H:=H) D.property.1 hc).1
    rwa [degree_eq_natDegree D.property.1.ne_zero,D.property.2] at h
  let u : degreeLT K d := ⟨b,mem_degreeLT.mpr hb⟩
  have prof (Z : degreeLT K a) : (B Z).Monic ∧ (B Z).natDegree=N+1-e := by
    let Z' : degreeLT K (N+1-e-d-1) := ⟨Z.val,by rw [ha]; exact Z.property⟩
    have h := axisTwo_profile_from_box hd D u τ Z'
    have ht : τ+D.val.nextCoeff=c := by dsimp only [τ,c]; ring
    simp only [ha,ht,Z',u,axisTwoB,B] at h ⊢
    exact ⟨h.1,h.2.1⟩
  let F (Z : degreeLT K a) := (⟨B Z,prof Z⟩ : MonicDegK K (N+1-e))
  symm
  apply sum_bij (fun Z _ => F Z)
  · intro Z _
    refine mem_filter.mpr ⟨mem_univ _,(axisTwo_actual_B_class (H:=H) D hM hc hn (F Z)).mpr ?_⟩
    exact ⟨Z,rfl⟩
  · intro Z _ Y _ hZ
    have h := congrArg Subtype.val hZ
    change b+D.val*(axisTwoTop a c+Z.val)=b+D.val*(axisTwoTop a c+Y.val) at h
    exact Subtype.ext (add_left_cancel (mul_left_cancel₀ D.property.1.ne_zero (add_left_cancel h)))
  · intro G hG
    obtain ⟨Z,hZ⟩ := (axisTwo_actual_B_class (H:=H) D hM hc hn G).mp (mem_filter.mp hG).2
    exact ⟨Z,mem_univ _,Subtype.ext hZ.symm⟩
  · intro Z _
    rfl


end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.axisTwo_trueB_box_sum
