import SuperPolyChar2.Part39qEvenAxis
import SuperPolyChar2.Part41n3DilatedAxisLift
import SuperPolyChar2.Part41n2DilatedFibre
import SuperPolyChar2.Part41g3AxisLift

/-! # The true marked Möbius fibre at upper moving height -/

namespace SuperPolyChar2.Part42r
open SuperPolyChar2.Part41n

open Polynomial Finset Char2Chowla.Part1 Char2Chowla.Part27a1 Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B Char2Chowla.Part27a3A Char2Chowla.Part27a3B Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A Char2Chowla.Part27b2C
open SuperPolyChar2.Part32a SuperPolyChar2.Part32d SuperPolyChar2.Part34
open SuperPolyChar2.Part39a SuperPolyChar2.Part39c SuperPolyChar2.Part39j
open SuperPolyChar2.Part41e SuperPolyChar2.Part41g3
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

private theorem frozen_upper_row {k n r d : ℕ} (π : K[X]) (c z : Fin k → K[X]) (F : MonicDegK K n)
    (w v : K[X]) (i : Fin k) (hπ : Irreducible π) (hm : π.Monic) (hpd : π.natDegree=r)
    (ho : n+r=2*d) (hd : 0<d) (hc : (c i).Monic)
    (hzm : (z i).Monic) (hz : (z i).natDegree=n+2*(c i).natDegree+1)
    (hp : ¬π ∣ rows π c z F.1 i)
    (hW : (((π*c i)*(w+freezeMod (rows π c z F.1)*v))).natDegree ≤ d+(c i).natDegree) :
    let D := rows π c z F.1
    let R := freezeMod D
    let U := axisE π ((c i)^2*F.1+z i)+(π*c i)*w
    muK ((c i)^2*(F.1+π*(w+R*v)^2)+z i) =
      -(oddInfSignK K (d+(c i).natDegree)*chiSingleHcanK (D i) 0 (splitPairK U) *
        ∏ P ∈ irredSuppK (sqfreePartK (D i)),
          chiMultiPK (D i) {0} P (splitPairK (U+((π*c i)*R)*v))) := by
  intro D R U
  obtain ⟨hDm,hDd,hEd⟩ := dil_axisD_monic_and_deg_moving hm hpd ho hc F.2.1 F.2.2 hzm hz
  rw [muK_dil_axis_case1 hπ hp]
  let E := axisE π ((c i)^2*F.1+z i)
  have e : E+(π*c i)*(w+R*v) = U+R*((π*c i)*v) := by dsimp [U,E]; ring
  have e' : R*((π*c i)*v) = ((π*c i)*R)*v := by ring
  have hu : (U+R*((π*c i)*v)).natDegree≤d+(c i).natDegree := by
    rw [←e]
    exact (Polynomial.natDegree_add_le ..).trans (max_le hEd hW)
  have hh := odd_row_on_class D i U ((π*c i)*v) hDm hDd (by omega) hu
  change -muK ((E+(π*c i)*(w+R*v))^2+X*(D i)^2) = _
  change muK ((U+R*((π*c i)*v))^2+X*(D i)^2) = _ at hh
  rw [e,hh]
  change -(_ * ∏ P ∈ _,chiMultiPK _ _ P (splitPairK (U+R*((π*c i)*v)))) = _
  rw [e']

theorem upper_dilated_marked_axis {k n r d m J : ℕ} (i₀ : Fin k) (π : K[X]) (c z P : Fin k → K[X])
    (hπ : Irreducible π) (hm : π.Monic) (hpd : π.natDegree=r)
    (ho : n+r=2*d) (hs : d+m=n) (hd : 0<d) (hc : ∀ i, (c i).Monic)
    (hzm : ∀ i,(z i).Monic) (hz : ∀ i,(z i).natDegree=n+2*(c i).natDegree+1) (x : degreeLT K n)
    (hp : ∀ i, ¬π ∣ rows π c z (monicOfDegLT n x).1 i)
    (hPm : ∀ i, (P i).Monic) (hir : ∀ i, Irreducible (P i)) (hinj : Function.Injective P)
    (hJ : J ≤ (P i₀).natDegree)
    (H :
      let D := rows π c z (monicOfDegLT n x).1
      let R := freezeMod D
      (∀ i, P i ∈ irredSuppK (sqfreePartK (D i))) ∧
      (∀ i, i≠i₀ → ¬ P i₀ ∣ D i) ∧ (P i₀ ∣ D i₀) ∧ (¬(P i₀)^2 ∣ D i₀) ∧
      (¬ P i₀ ∣ ((π*c i₀)*R)) ∧ 2*(P i₀).natDegree+R.natDegree ≤ m ∧
      (∀ i, (D i).natDegree+J+R.natDegree ≤ m+(P i).natDegree) ∧
      (∑ i ∈ univ.erase i₀,(P i).natDegree)+J+R.natDegree ≤ m) :
    |fibreMean (axisSubgroupK π (mW:=m) (n:=n) (by omega)) (dilCorrIntegrandK c z n) x| ≤
      dilatedRate K k (P i₀).natDegree J := by
  classical
  let F := monicOfDegLT n x
  let D := rows π c z F.1
  let R := freezeMod D
  let f (W : K[X]) : ℝ := ∏ i,(muK ((c i)^2*(F.1+π*W^2)+z i):ℝ)
  have haxis : π.natDegree+2*m ≤ n+1 := by omega
  have heq : fibreMean (axisSubgroupK π haxis) (dilCorrIntegrandK c z n) x =
      (∑ W : degreeLT K m, f W.1)/(qK K:ℝ)^m := by
    rw [fibreMean,subgroupCard_axisSubgroupK hπ.ne_zero,
      sum_axisSubgroupK_eq hπ.ne_zero haxis (fun v => dilCorrIntegrandK c z n (x+v))]
    simp only [Nat.cast_pow,div_eq_mul_inv,one_mul]
    rw [mul_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro W _
    simp only [dilCorrIntegrandK,monicOfDegLT_add,Int.cast_prod]; rfl
  rw [heq]
  obtain ⟨hmark,hiso,hdiv,hsimple,hunit,hbox,hrow,hothers⟩ := H
  change 2*(P i₀).natDegree+R.natDegree ≤ m at hbox
  have hfit : R.natDegree ≤ m := by omega
  apply Part41f.abs_box_mean_le_of_residue (freeze_monic D) hfit f
  intro w
  let U i := axisE π ((c i)^2*F.1+z i)+(π*c i)*w.1
  let C i := (π*c i)*R
  let g (v : degreeLT K (m-R.natDegree)) := ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)),
    (chiMultiPK (D i) {0} p (splitPairK (U i+C i*v.1)):ℝ)
  let b := ∏ i, ((-(oddInfSignK K (d+(c i).natDegree)*chiSingleHcanK (D i) 0 (splitPairK (U i))):ℤ):ℝ)
  have hb : |b| ≤ 1 := by
    unfold b; rw [Finset.abs_prod]
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro i _
    exact_mod_cast (show |-(oddInfSignK K (d+(c i).natDegree)*chiSingleHcanK (D i) 0 (splitPairK (U i)))| ≤1 by
      rw [abs_neg,abs_mul,abs_oddInfSignK,one_mul]; exact abs_chiSingleHcanK_le_one ..)
  have hf (v : degreeLT K (m-R.natDegree)) : f (w.1+R*v.1) = b*g v := by
    unfold f b g; rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    let W := w.1+R*v.1
    have hW : ((π*c i)*W).natDegree ≤ d+(c i).natDegree := by
      by_cases h0 : W=0
      · simp [h0]
      · rw [Polynomial.natDegree_mul (mul_ne_zero hπ.ne_zero (hc i).ne_zero) h0,
          Polynomial.natDegree_mul hπ.ne_zero (hc i).ne_zero]
        have hw := natDegree_lt_of_mem_degreeLTK (class_mem (freeze_monic D) hfit w v) h0
        change W.natDegree < m at hw
        omega
    have hh := frozen_upper_row π c z F w.1 v.1 i hπ hm hpd ho hd (hc i) (hzm i) (hz i) (hp i) hW
    rw [hh]
    push_cast
    ring
  change |(∑ v : degreeLT K (m-R.natDegree), f (w.1+R*v.1))/(qK K:ℝ)^(m-R.natDegree)| ≤ _
  simp_rw [hf]
  rw [←Finset.mul_sum,mul_div_assoc,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) hb).trans
  have hD (i) := dil_axisD_monic_and_deg_moving hm hpd ho (hc i) F.2.1 F.2.2 (hzm i) (hz i)
  have Hpow := marked_dilated_walsh (m:=m-R.natDegree) i₀ D P U C (fun i => (hD i).1)
    hPm hir hinj hmark hiso hdiv hsimple hunit hJ (by omega)
    (fun i => by have hh := hrow i; change (D i).natDegree+J+R.natDegree ≤ m+(P i).natDegree at hh; omega)
    (by change (∑ i ∈ univ.erase i₀,(P i).natDegree)+J+R.natDegree ≤ m at hothers; omega)
    0 0
  have hpow : |wAvg g|^(8^(k+1)) ≤ 2/Real.sqrt ((qK K:ℝ)^(P i₀).natDegree) +
      ((2:ℝ)^(3*(k+1))-1)*((qK K:ℝ)^J)⁻¹ := by
    simpa only [AddMonoidHom.zero_apply,add_zero,signZ2_zero,Int.cast_one,one_mul] using Hpow
  have hnn : 0 ≤ 2/Real.sqrt ((qK K:ℝ)^(P i₀).natDegree) +
      ((2:ℝ)^(3*(k+1))-1)*((qK K:ℝ)^J)⁻¹ := by
    have : 0 ≤ (2:ℝ)^(3*(k+1))-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    positivity
  have hh : |wAvg g| ≤ dilatedRate K k (P i₀).natDegree J :=
    (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) hnn (by positivity : 0<((8^(k+1):ℕ):ℝ))).mpr
      (by simpa only [Real.rpow_natCast] using hpow)
  simpa only [wAvg,card_degreeLTK,Nat.cast_pow] using hh

end SuperPolyChar2.Part42r
