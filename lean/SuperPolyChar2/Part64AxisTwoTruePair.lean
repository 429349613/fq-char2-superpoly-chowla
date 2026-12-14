import SuperPolyChar2.Part64AxisTwoFrozenRows
import SuperPolyChar2.Part64AxisTwoTaggedGain

/-! True unequal rows share the *same* short signed leaf, even though each
polynomial has its own lower intercept. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part32d SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J r a k m d e N : ℕ} {s H D π : K[X]} {ρ : Fin J → ℕ}
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK
set_option maxHeartbeats 1200000

def axisTwoActualJointRow (ρ : Fin J → ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (s : K[X]) (Q : Fin 2 → K[X])
    (H D π : K[X]) (a : ℕ) (Z : K[X]) : ℝ :=
   (axisTwoSignedQ ρ β tag s (Q 0) H D a Z π *
     star (axisTwoSignedQ ρ β tag s (Q 1) H D a Z π)).re

theorem axisTwo_actual_pair_fibre (β : K[X]→ℂ) (L : K[X]→Finset K[X])
    (γ : K[X]→K[X]→ℂ) (Q : Fin 2 → K[X])
    (hs : s.Monic) (qm : ∀ i,(Q i).Monic) (dm : D.Monic) (hm : H.Monic)
    (md : ∀ i,(s^2*Q i).natDegree=e) (dd : D.natDegree=d) (hd : H.natDegree=N+1)
    (hn : e+d+a=N)
    (hp : IsMonicOfDegree π r) (hπ : Squarefree π)
    (hrm : r+2*m=a+1) (hk : r+a=2*k+1) :
    (∑ Z : degreeLT K a,axisTwoActualJointRow ρ β (compactAxisShortTag L γ) s Q H D π a Z.val) =
      ∑ U : MonicDegK K k,
        (axisTwoFrozen ρ β s (Q 0) H D π a U *
          star (axisTwoFrozen ρ β s (Q 1) H D π a U) *
          axisTwoPairJoint L γ D s Q (fun i => axisTwoEReal s (Q i) H D a) π a m U).re := by
  obtain ⟨w,hw⟩ := compact_axis_single_equiv hp hπ hrm hk
  let v : MonicDegK K k × degreeLT K m ≃ degreeLT K a :=
    w.trans (monicOfDegLT (K:=K) a).symm
  rw [← v.sum_comp (fun Z => axisTwoActualJointRow ρ β (compactAxisShortTag L γ) s Q H D π a Z.val)]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun U _ => ?_
  rw [axisTwoPairJoint,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  have pol : (X^a : K[X])+(v (U,x)).val=(w (U,x)).val := by
    change ((monicOfDegLT (K:=K) a) ((monicOfDegLT (K:=K) a).symm (w (U,x)))).val=_
    rw [Equiv.apply_symm_apply]
  have box := pol.trans (hw U x).2
  have der := (congrArg (axisD π) pol).trans (hw U x).1
  have h (i : Fin 2) := axisTwo_signedQ_shared_fibre (ρ:=ρ) β (compactAxisShortTag L γ) hs
    (qm i) dm hm (md i) dd hd (by omega : e+d+a+1=N+1) U (v (U,x)).val x.val box der
  unfold axisTwoActualJointRow axisTwoPairLeaf axisTwoPairF
  rw [h 0,h 1,star_mul]
  apply congrArg Complex.re
  ring

theorem axisTwo_actual_pair_zero (β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ)
    (Q : Fin 2 → K[X])
    (hz : ∃ i, ¬(Squarefree (Q i) ∧ IsCoprime (s^2*Q i) D ∧ IsCoprime ((s^2*Q i)*D) H) ∨
      π∣s^2*Q i) (Z : K[X]) :
    axisTwoActualJointRow ρ β tag s Q H D π a Z=0 := by
  obtain ⟨i,hi⟩ := hz
  have h : axisTwoSignedQ ρ β tag s (Q i) H D a Z π=0 := by
    unfold axisTwoSignedQ
    dsimp only
    rcases hi with hh | hp
    · rw [ite_eq_right hh]
    · split
      · rw [ite_eq_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp _) _),mul_zero,zero_div]
      · rfl
  unfold axisTwoActualJointRow
  fin_cases i
  · rw [show axisTwoSignedQ ρ β tag s (Q 0) H D a Z π=0 from h,zero_mul,Complex.zero_re]
  · rw [show axisTwoSignedQ ρ β tag s (Q 1) H D a Z π=0 from h,star_zero,mul_zero,Complex.zero_re]

end
end SuperPolyChar2.Part64
#print axioms SuperPolyChar2.Part64.axisTwo_actual_pair_fibre
#print axioms SuperPolyChar2.Part64.axisTwo_actual_pair_zero
