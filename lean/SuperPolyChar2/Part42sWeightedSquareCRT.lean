import SuperPolyChar2.Part42sLiouvilleHead
import SuperPolyChar2.Part37fAffineHeadCRT
import SuperPolyChar2.Part39pFixedShiftClasses

/-! # A compatible class of square divisors with an arbitrary test weight -/
namespace SuperPolyChar2.Part42s
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b1A
open Part32a Part34 Part37 Part39a Part39p
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance crtMonicFintype (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n
noncomputable local instance crtLowFintype (n : ℕ) : Fintype (degreeLT K n) := fintypeDegreeLTK K n

omit [CharP K 2] in
/-- A single compatible square-divisor tuple, with its exact density. All
weights, including the original wide prime witnesses, stay in the average. -/
theorem weighted_square_class_mean {k n : ℕ} (e z d : Fin k→K[X])
    (hd : ∀i,(d i).Monic) (hc : ∀i,IsCoprime (e i) (z i)) (W : K[X]→ℝ) :
    let D := tupleLcmK d
    let m := (D^2).natDegree
    ∀ r : degreeLT K m, (∀i, (d i)^2∣e i*r.1+z i) →
    let H (i : Fin k) := (e i*r.1+z i)/ₘ(d i)^2
    let s (i : Fin k) := D/ₘ(d i)
    wAvg (fun a : MonicDegK K (n+m) => if ∀i,(d i)^2∣e i*a.1+z i then
      W a.1*∏ i,(muK ((e i*a.1+z i)/ₘ(d i)^2):ℝ) else 0) =
    wAvg (fun G : MonicDegK K n => W (D^2*G.1+r.1)*∏ i,(muK ((e i*(s i)^2)*G.1+H i):ℝ)) /
      (qK K:ℝ)^m := by
  classical
  intro D m r hr H s
  have hDm : D.Monic := lcmModK_monic d
  have hDs (i) : D = d i*s i := by
    have hv := modByMonic_add_div D (d i)
    rw [(modByMonic_eq_zero_iff_dvd (hd i)).mpr (dvd_lcmModK (hd i)),zero_add] at hv
    exact hv.symm
  have hoff (i) : e i*r.1+z i=(d i)^2*H i := by
    have hv := modByMonic_add_div (e i*r.1+z i) ((d i)^2)
    rw [(modByMonic_eq_zero_iff_dvd ((hd i).pow 2)).mpr (hr i),zero_add] at hv
    exact hv.symm
  let f (a:K[X]) := if ∀i,(d i)^2∣e i*a+z i then W a*∏ i,(muK ((e i*a+z i)/ₘ(d i)^2):ℝ) else 0
  let v (G : MonicDegK K n) := W (D^2*G.1+r.1)*∏ i,(muK ((e i*(s i)^2)*G.1+H i):ℝ)
  have onClass (y : degreeLT K m) (G : MonicDegK K n) : f (D^2*G.1+y.1)=if y=r then v G else 0 := by
    have crt := compatible_affine_class e z d hd hc hr (D^2*G.1+y.1)
    have he : (D^2∣D^2*G.1+y.1-r.1) ↔ y=r := by
      rw [add_sub_assoc,dvd_add_right (dvd_mul_right _ _)]
      constructor
      · intro h
        apply Subtype.ext
        by_contra hy
        have hz := sub_ne_zero.mpr hy
        have hlt := natDegree_lt_of_mem_degreeLTK (y-r).2 hz
        exact (not_le_of_gt hlt) (natDegree_le_of_dvd h hz)
      · rintro rfl;simp
    dsimp only [f]
    change (∀i,(d i)^2∣e i*(D^2*G.1+y.1)+z i) ↔ D^2∣D^2*G.1+y.1-r.1 at crt
    simp only [crt.trans he]
    by_cases hy : y=r
    · subst y
      simp only [ite_true,v,mul_eq_mul_left_iff]
      left
      apply prod_congr rfl
      intro i _
      rw [add_comm (D^2*G.1) r.1,square_class_quotient (hd i) (hDs i) (hoff i)]
    · simp [hy]
  change wAvg (fun a : MonicDegK K (n+m) => f a.1)=wAvg v/(qK K:ℝ)^m
  rw [monic_mean_by_classes (hDm.pow 2) n f]
  have hav (y : degreeLT K m) : wAvg (fun G : MonicDegK K n => f (D^2*G.1+y.1)) =
      if y=r then wAvg v else 0 := by
    simp only [onClass]
    by_cases he : y=r <;> simp [he,wAvg]
  change wAvg (fun y : degreeLT K m => wAvg (fun G : MonicDegK K n => f (D^2*G.1+y.1)))=_
  simp_rw [hav]
  rw [wAvg,Finset.sum_ite_eq',card_degreeLTK,Nat.cast_pow]
  simp

end SuperPolyChar2.Part42s
