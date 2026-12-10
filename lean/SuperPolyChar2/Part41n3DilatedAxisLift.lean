import SuperPolyChar2.Part41nDilatedAxes
import SuperPolyChar2.Part41n2DilatedFibre
import SuperPolyChar2.Part41g3AxisLift

/-! # Lifting the marked unequal-slope cube to the true Möbius axis -/

namespace SuperPolyChar2.Part41n

open Polynomial Finset Char2Chowla.Part1 Char2Chowla.Part27a1 Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B Char2Chowla.Part27a3A Char2Chowla.Part27a3B Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A Char2Chowla.Part27b2C
open SuperPolyChar2.Part32a SuperPolyChar2.Part32d SuperPolyChar2.Part34
open SuperPolyChar2.Part39a SuperPolyChar2.Part39c SuperPolyChar2.Part39j
open SuperPolyChar2.Part41e SuperPolyChar2.Part41g3
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

noncomputable def dilatedRate (K : Type*) [Field K] [Fintype K] (k T J : ℕ) : ℝ :=
  (2/Real.sqrt ((qK K:ℝ)^T) + ((2:ℝ)^(3*(k+1))-1)*((qK K:ℝ)^J)⁻¹)^(((8^(k+1):ℕ):ℝ)⁻¹)


noncomputable def dilWalsh {k : ℕ} (c z : Fin k → K[X]) (n : ℕ) (γ : K[X] →+ ZMod 2)
    (x : degreeLT K n) : ℝ :=
  dilCorrIntegrandK c z n x * (signZ2 (γ (monicOfDegLT n x).1) : ℝ)

omit [Fintype K] in
theorem dilWalsh_zero {k : ℕ} (c z : Fin k → K[X]) (n : ℕ) :
    dilWalsh c z n 0 = dilCorrIntegrandK c z n := by
  funext x
  simp only [dilWalsh,AddMonoidHom.zero_apply,signZ2_zero,Int.cast_one,mul_one]

omit [Fintype K] in
theorem abs_dilWalsh {k : ℕ} (c z : Fin k → K[X]) (n : ℕ) (γ : K[X] →+ ZMod 2)
    (x : degreeLT K n) : |dilWalsh c z n γ x| ≤ 1 := by
  rw [dilWalsh,abs_mul,←Int.cast_abs,abs_signZ2_K,Int.cast_one,mul_one]
  exact abs_dilCorrIntegrandK_le_one c z n x

theorem dilated_marked_axis_walsh {k n r d m J : ℕ} (i₀ : Fin k) (π : K[X]) (c z P : Fin k → K[X]) (γ : K[X] →+ ZMod 2)
    (hπ : Irreducible π) (hm : π.Monic) (hpd : π.natDegree=r)
    (ho : n+r=2*d+1) (hs : d+m=n) (hd : 0<d) (hc : ∀ i, (c i).Monic)
    (hz : ∀ i, (z i).natDegree<n+2*(c i).natDegree) (x : degreeLT K n)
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
    |fibreMean (axisSubgroupK π (mW:=m) (n:=n) (by omega)) (dilWalsh c z n γ) x| ≤
      dilatedRate K k (P i₀).natDegree J := by
  classical
  let F := monicOfDegLT n x
  let D := rows π c z F.1
  let R := freezeMod D
  let f₀ (W : K[X]) : ℝ := ∏ i,(muK ((c i)^2*(F.1+π*W^2)+z i):ℝ)
  let f (W : K[X]) : ℝ := f₀ W * (signZ2 (γ (F.1+π*W^2)):ℝ)
  have haxis : π.natDegree+2*m ≤ n+1 := by omega
  have heq : fibreMean (axisSubgroupK π haxis) (dilWalsh c z n γ) x =
      (∑ W : degreeLT K m, f W.1)/(qK K:ℝ)^m := by
    rw [fibreMean,subgroupCard_axisSubgroupK hπ.ne_zero,
      sum_axisSubgroupK_eq hπ.ne_zero haxis (fun v => dilWalsh c z n γ (x+v))]
    simp only [Nat.cast_pow,div_eq_mul_inv,one_mul]
    rw [mul_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro W _
    simp only [dilWalsh,dilCorrIntegrandK,monicOfDegLT_add,Int.cast_prod]; rfl
  rw [heq]
  obtain ⟨hmark,hiso,hdiv,hsimple,hunit,hbox,hrow,hothers⟩ := H
  change 2*(P i₀).natDegree+R.natDegree ≤ m at hbox
  have hfit : R.natDegree ≤ m := by omega
  apply Part41f.abs_box_mean_le_of_residue (freeze_monic D) hfit f
  intro w
  let U i := axisE π ((c i)^2*F.1+z i)+(π*c i)*w.1
  let C i := (π*c i)*R
  let g₀ (v : degreeLT K (m-R.natDegree)) := ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)),
    (chiMultiPK (D i) {0} p (splitPairK (U i+C i*v.1)):ℝ)
  let l := squareWalsh γ π R (m-R.natDegree)
  let a := γ (F.1+π*w.1^2)
  let g (v : degreeLT K (m-R.natDegree)) := (signZ2 (a+l v):ℝ)*g₀ v
  let b := ∏ i, ((-(oddInfSignK K (d+(c i).natDegree)*chiSingleHcanK (D i) 0 (splitPairK (U i))):ℤ):ℝ)
  have hb : |b| ≤ 1 := by
    unfold b; rw [Finset.abs_prod]
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro i _
    exact_mod_cast (show |-(oddInfSignK K (d+(c i).natDegree)*chiSingleHcanK (D i) 0 (splitPairK (U i)))| ≤1 by
      rw [abs_neg,abs_mul,abs_oddInfSignK,one_mul]; exact abs_chiSingleHcanK_le_one ..)
  have hf (v : degreeLT K (m-R.natDegree)) : f₀ (w.1+R*v.1) = b*g₀ v := by
    unfold f₀ b g₀; rw [←Finset.prod_mul_distrib]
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
    have hh := frozen_dilated_row π c z F w.1 v.1 i hπ hm hpd ho hd (hc i) (hz i) (hp i) hW
    rw [hh]
    push_cast
    ring
  change |(∑ v : degreeLT K (m-R.natDegree), f (w.1+R*v.1))/(qK K:ℝ)^(m-R.natDegree)| ≤ _
  have hfg (v : degreeLT K (m-R.natDegree)) : f (w.1+R*v.1) = b*g v := by
    have he : γ (F.1+π*(w.1+R*v.1)^2)=a+l v := by
      dsimp [a,l,squareWalsh]
      rw [CharTwo.add_sq,mul_add,←add_assoc,map_add]
    change f₀ (w.1+R*v.1)*(signZ2 (γ (F.1+π*(w.1+R*v.1)^2)):ℝ)=b*((signZ2 (a+l v):ℝ)*g₀ v)
    rw [hf,he]
    ring
  simp_rw [hfg]
  rw [←Finset.mul_sum,mul_div_assoc,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) hb).trans
  have hD (i) := Part39x.odd_leading_shape hm hpd ho (hc i) (hz i) F
  have Hpow := marked_dilated_walsh (m:=m-R.natDegree) i₀ D P U C (fun i => (hD i).1)
    hPm hir hinj hmark hiso hdiv hsimple hunit hJ (by omega)
    (fun i => by have hh := hrow i; change (D i).natDegree+J+R.natDegree ≤ m+(P i).natDegree at hh; omega)
    (by change (∑ i ∈ univ.erase i₀,(P i).natDegree)+J+R.natDegree ≤ m at hothers; omega)
    l a
  have hpow : |wAvg g|^(8^(k+1)) ≤ 2/Real.sqrt ((qK K:ℝ)^(P i₀).natDegree) +
      ((2:ℝ)^(3*(k+1))-1)*((qK K:ℝ)^J)⁻¹ := by
    exact Hpow
  have hnn : 0 ≤ 2/Real.sqrt ((qK K:ℝ)^(P i₀).natDegree) +
      ((2:ℝ)^(3*(k+1))-1)*((qK K:ℝ)^J)⁻¹ := by
    have : 0 ≤ (2:ℝ)^(3*(k+1))-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    positivity
  have hh : |wAvg g| ≤ dilatedRate K k (P i₀).natDegree J :=
    (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) hnn (by positivity : 0<((8^(k+1):ℕ):ℝ))).mpr
      (by simpa only [Real.rpow_natCast] using hpow)
  simpa only [wAvg,card_degreeLTK,Nat.cast_pow] using hh


theorem dilated_marked_axis {k n r d m J : ℕ} (i₀ : Fin k) (π : K[X]) (c z P : Fin k → K[X])
    (hπ : Irreducible π) (hm : π.Monic) (hpd : π.natDegree=r)
    (ho : n+r=2*d+1) (hs : d+m=n) (hd : 0<d) (hc : ∀ i, (c i).Monic)
    (hz : ∀ i, (z i).natDegree<n+2*(c i).natDegree) (x : degreeLT K n)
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
  simpa only [dilWalsh_zero] using dilated_marked_axis_walsh i₀ π c z P 0 hπ hm hpd ho hs hd hc hz x hp hPm hir hinj hJ H

end SuperPolyChar2.Part41n
