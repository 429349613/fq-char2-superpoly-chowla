import SuperPolyChar2.Part41eFrozenRows
import SuperPolyChar2.Part41fGoodFibre
import SuperPolyChar2.Part41hAxisErrors
import SuperPolyChar2.Part41g2ProductEstimate

/-! # Lifting the signed estimate on each frozen class to an actual Möbius–Walsh axis -/

namespace SuperPolyChar2.Part41g3

open Polynomial Finset
open Char2Chowla.Part1 Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A Char2Chowla.Part27a3B Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C
open SuperPolyChar2.Part32a SuperPolyChar2.Part32d SuperPolyChar2.Part39a SuperPolyChar2.Part39c
open SuperPolyChar2.Part41e
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (n : ℕ) : Fintype (degreeLT K n) := fintypeDegreeLTK K n

omit [Fintype K] [CharP K 2] in
theorem freeze_monic {k : ℕ} (D : Fin k → K[X]) : (freezeMod D).Monic :=
  (monic_X.pow 2).mul (Polynomial.monic_prod_of_monic _ _ (fun i _ => (sqfullPartK_monic (D i)).pow _))

omit [Fintype K] [CharP K 2] in
theorem class_mem {R : K[X]} (hR : R.Monic) {m : ℕ} (hfit : R.natDegree ≤ m)
    (w : degreeLT K R.natDegree) (v : degreeLT K (m-R.natDegree)) :
    w.1+R*v.1 ∈ degreeLT K m := by
  apply add_mem
  · rw [Polynomial.mem_degreeLT]
    exact (Polynomial.mem_degreeLT.mp w.2).trans_le (WithBot.coe_le_coe.mpr hfit)
  · by_cases hz : v.1=0
    · simp [hz]
    · apply mem_degreeLTK_of_natDegree_lt
      rw [Polynomial.natDegree_mul hR.ne_zero hz]
      have := natDegree_lt_of_mem_degreeLTK v.2 hz
      omega

omit [Fintype K] in
/-- The restriction of the polynomial Walsh character to the varying square term. -/
noncomputable def squareWalsh (γ : K[X] →+ ZMod 2) (π R : K[X]) (m : ℕ) : degreeLT K m →+ ZMod 2 where
  toFun v := γ (π*(R*v.1)^2)
  map_zero' := by simp
  map_add' x y := by
    change γ (π*(R*(x.1+y.1))^2) = _
    rw [mul_add,CharTwo.add_sq,mul_add,map_add]

/-- Averaging the signed simple-prime products on the frozen congruence classes
gives the same uniform bound on the translated axis in the original polynomial box. -/
theorem fibreMean_le_of_frozen_classes {k n d m : ℕ} (π : K[X]) (h : Fin k → K[X])
    (γ : K[X] →+ ZMod 2) (x : degreeLT K n) (hπ : Irreducible π) (hπm : π.Monic)
    (hh : ∀ i, (h i).natDegree < n) (hodd : n+π.natDegree=2*d+1) (hsplit : d+m=n)
    (hd : 1 ≤ d) (hgood : ∀ i, ¬π ∣ axisD π ((monicOfDegLT n x).1+h i))
    {C : ℝ}
    (hfit : (freezeMod (fun i => axisD π ((monicOfDegLT n x).1+h i))).natDegree ≤ m)
    (hclass :
      let F := (monicOfDegLT n x).1
      let D := fun i => axisD π (F+h i)
      let R := freezeMod D
      ∀ w : degreeLT K R.natDegree, ∀ l : degreeLT K (m-R.natDegree) →+ ZMod 2, ∀ a : ZMod 2,
        |wAvg (fun v : degreeLT K (m-R.natDegree) => (signZ2 (a+l v):ℝ) *
          ∏ i, ∏ P ∈ irredSuppK (sqfreePartK (D i)),
            (chiMultiPK (D i) {0} P (splitPairK (axisE π (F+h i) + π*w.1 + (R*π)*v.1)) : ℝ))| ≤ C) :
    |fibreMean (axisSubgroupK π (mW:=m) (n:=n) (by omega))
      (Part35.walshCorrIntegrandK h n γ) x| ≤ C := by
  classical
  let F := (monicOfDegLT n x).1
  let G := fun i => F+h i
  let D := fun i => axisD π (G i)
  let R := freezeMod D
  let f (W : K[X]) : ℝ := (∏ i, (muK (G i+π*W^2):ℝ)) * (signZ2 (γ (F+π*W^2)) : ℝ)
  have haxis : π.natDegree+2*m ≤ n+1 := by omega
  have heq : fibreMean (axisSubgroupK π haxis) (Part35.walshCorrIntegrandK h n γ) x =
      (∑ W : degreeLT K m, f W.1)/(qK K:ℝ)^m := by
    rw [fibreMean,subgroupCard_axisSubgroupK hπ.ne_zero,
      sum_axisSubgroupK_eq hπ.ne_zero haxis (fun v => Part35.walshCorrIntegrandK h n γ (x+v))]
    simp only [Nat.cast_pow,div_eq_mul_inv,one_mul]
    rw [mul_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro W _
    unfold Part35.walshCorrIntegrandK corrIntegrandK
    rw [monicOfDegLT_add]
    simp only [axisShiftEl,Int.cast_prod]
    dsimp only [f,G,F]
    simp only [add_right_comm _ (π*W.1^2)]
  rw [heq]
  apply Part41f.abs_box_mean_le_of_residue (freeze_monic D) hfit f C
  intro w
  let U := fun i => axisE π (G i) + π*w.1
  let l := squareWalsh γ π R (m-R.natDegree)
  let a := γ (F+π*w.1^2)
  let g (v : degreeLT K (m-R.natDegree)) : ℝ :=
    (signZ2 (a+l v):ℝ) * ∏ i, ∏ P ∈ irredSuppK (sqfreePartK (D i)),
      (chiMultiPK (D i) {0} P (splitPairK (U i+(R*π)*v.1)):ℝ)
  let b : ℝ := ∏ i, ((-oddInfSignK K d * chiSingleHcanK (D i) 0 (splitPairK (U i)) : ℤ):ℝ)
  have hb : |b| ≤ 1 := by
    dsimp only [b]
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => ?_)).trans_eq Finset.prod_const_one
    exact_mod_cast (show |-oddInfSignK K d * chiSingleHcanK (D i) 0 (splitPairK (U i))| ≤ (1:ℤ) by
      rw [abs_mul,abs_neg,abs_oddInfSignK,one_mul]
      exact abs_chiSingleHcanK_le_one _ _ _)
  have hrow (i) := monic_add_shift_of_lt (monicOfDegLT n x).2.1 (monicOfDegLT n x).2.2 (hh i)
  have hdeg (i) : (π*G i).natDegree=2*d+1 := by
    rw [Polynomial.natDegree_mul hπ.ne_zero (hrow i).1.ne_zero,show (G i).natDegree=n from (hrow i).2,
      add_comm,hodd]
  have hf (v : degreeLT K (m-R.natDegree)) : f (w.1+R*v.1)=b*g v := by
    let W := w.1+R*v.1
    have hw : (π*W).natDegree ≤ d := by
      by_cases hz : W=0
      · simp [hz]
      · rw [Polynomial.natDegree_mul hπ.ne_zero hz]
        have hW : W.natDegree < m := natDegree_lt_of_mem_degreeLTK (class_mem (freeze_monic D) hfit w v) hz
        omega
    have hp := axis_product_on_class π G w.1 v.1 hπ hπm (fun i => (hrow i).1) hd hdeg hgood hw
    have hx : (∏ i, (muK (G i+π*W^2):ℝ)) = b * ∏ i, ∏ P ∈ irredSuppK (sqfreePartK (D i)),
        (chiMultiPK (D i) {0} P (splitPairK (U i+(R*π)*v.1)) : ℝ) := by
      dsimp only [b]
      exact_mod_cast (by simpa only [mul_assoc] using hp)
    have ha : γ (F+π*W^2) = a+l v := by
      dsimp [W,a,l,squareWalsh]
      rw [CharTwo.add_sq,mul_add,←add_assoc,map_add]
    change (∏ i, (muK (G i+π*W^2):ℝ)) * (signZ2 (γ (F+π*W^2)):ℝ) = _
    rw [hx,ha]
    dsimp only [g]
    ring
  change |(∑ v : degreeLT K (m-R.natDegree), f (w.1+R*v.1))/(qK K:ℝ)^(m-R.natDegree)| ≤ C
  simp_rw [hf]
  rw [← Finset.mul_sum,mul_div_assoc,abs_mul]
  have hg : |wAvg g| ≤ C := hclass w l a
  unfold wAvg at hg
  rw [card_degreeLTK,Nat.cast_pow] at hg
  exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans (by simpa using hg)

open SuperPolyChar2.Part41b SuperPolyChar2.Part41h

/-- Local rate after extracting the subgroup-differencing power. -/
noncomputable def markedRate (K : Type*) [Field K] [Fintype K] (k T J : ℕ) : ℝ :=
  let t := if k=1 then 1 else k+1
  (2 / Real.sqrt ((qK K:ℝ)^T) + ((2:ℝ)^(3*t)-1)*((qK K:ℝ)^J)⁻¹) ^
    (((8^t : ℕ):ℝ)⁻¹)

/-- With sufficient free coefficients after freezing, every marked translate has
the explicit local rate, including the affine Walsh character. -/
theorem walsh_fibre_le_of_marked {k n r d m T H J : ℕ} (h : Fin k → K[X]) (i₀ : Fin k)
    (γ : K[X] →+ ZMod 2) (hh : ∀ i, (h i).natDegree<n)
    (hodd : n+r=2*d+1) (hsplit : d+m=n) (hd : 1 ≤ d)
    (hX : 1<T) (hsm : H<T) (hsep : r<T) (hJ : J ≤ T)
    (hbudget : k*T ≤ d) (hm : 2*T + (2+2*k*H) ≤ m) (hmargin : d-T+J + (2+2*k*H) ≤ m)
    (π : K[X]) (hp : π ∈ shiftAxes r h) (x : degreeLT K n) (p : Fin k → K[X])
    (hw : MarkedRows T H π h p i₀ (monicOfDegLT n x).1) :
    |fibreMean (axisSubgroupK π (mW:=m) (n:=n) (by
      have := (mem_monicIrredFinsetK_iff.mp (shiftAxes_spec hp).1).2.2; omega))
      (Part35.walshCorrIntegrandK h n γ) x| ≤ markedRate K k T J := by
  classical
  let F := (monicOfDegLT n x).1
  let D := fun i => axisD π (F+h i)
  let R := freezeMod D
  obtain ⟨hπm,hπ,hπd⟩ := mem_monicIrredFinsetK_iff.mp (shiftAxes_spec hp).1
  have hD (i) : (D i).Monic ∧ (D i).natDegree=d := by
    have hg := monic_add_shift_of_lt (monicOfDegLT n x).2.1 (monicOfDegLT n x).2.2 (hh i)
    have hy := axisD_monic_and_deg_of_odd_prod hπm hg.1 (show (π*(F+h i)).natDegree=2*d+1 by
      rw [Polynomial.natDegree_mul hπ.ne_zero hg.1.ne_zero,show (F+h i).natDegree=n from hg.2,
        hπd,add_comm,hodd])
    exact ⟨hy.1,hy.2.1⟩
  have hR : R.natDegree ≤ 2+2*k*H := freeze_degree D hw.squarefull
  have hpdata := distinctPrimeTuples_spec hw.tuple
  have hn (i) : D i ≠ 0 := (hD i).1.ne_zero
  have hmemb (i) : p i ∈ irredSuppK (sqfreePartK (D i)) := by
    have hs := (mem_irredSuppK_iff (hn i)).mpr ⟨(hpdata.2 i).1,(hpdata.2 i).2.1,hw.divides i⟩
    apply mem_irredSuppK_sqfreePartK.mpr
    refine ⟨hs,?_⟩
    have hpos := multK_pos_of_mem_irredSuppK hs
    have htwo : ¬ 2 ≤ multK (D i) (p i) := fun ht => hw.simple_all hsm hn i
      ((pow_dvd_iff_multK_le (hpdata.2 i).1 (hpdata.2 i).2.1.prime (hn i) 2).mpr ht)
    omega
  have hprime := (hpdata.2 i₀).2.1.prime
  have hT := (hpdata.2 i₀).2.2
  have hc : ¬ p i₀ ∣ R*π := by
    intro hz
    rcases hprime.dvd_or_dvd hz with hz | hz
    · rcases hprime.dvd_or_dvd (show p i₀ ∣ X^2 * ∏ i, (sqfullPartK (D i))^2 from hz) with hz | hz
      · have hle := Polynomial.natDegree_le_of_dvd (hprime.dvd_of_dvd_pow hz) Polynomial.X_ne_zero
        rw [Polynomial.natDegree_X,hT] at hle
        omega
      · obtain ⟨i,_,hv⟩ := (hprime.dvd_finsetProd_iff _).mp hz
        have hle := Polynomial.natDegree_le_of_dvd (hprime.dvd_of_dvd_pow hv) (sqfullPartK_monic (D i)).ne_zero
        have hs : (sqfullPartK (D i)).natDegree ≤ H := hw.squarefull i
        omega
    · have hle := Polynomial.natDegree_le_of_dvd hz hπ.ne_zero
      omega
  apply fibreMean_le_of_frozen_classes π h γ x hπ hπm hh (by omega) hsplit hd hw.axis_unit (show R.natDegree ≤ m by omega)
  dsimp only
  intro w l a
  let U i := axisE π (F+h i)+π*w.1
  have hpow := Part41g.good_marked_product i₀ D p U (R*π) (fun i => (hD i).1)
    (fun i => (hD i).2.le) (fun i => (hpdata.2 i).1) (fun i => (hpdata.2 i).2.1)
    (fun i => (hpdata.2 i).2.2) hpdata.1 hmemb hw.isolated (hw.divides i₀) hw.simple hc
    hbudget (show 2*T ≤ m-R.natDegree by omega) hJ (show d-T+J ≤ m-R.natDegree by omega) l a
  let t := if k=1 then 1 else k+1
  have hpow0 : ∀ j : ℕ, (1:ℝ) ≤ 2^j := fun j => one_le_pow₀ (by norm_num)
  have hRHS : 0 ≤ 2/Real.sqrt ((qK K:ℝ)^T) + ((2:ℝ)^(3*t)-1)*((qK K:ℝ)^J)⁻¹ := by
    have : 0 ≤ (2:ℝ)^(3*t)-1 := sub_nonneg.mpr (hpow0 _)
    positivity
  unfold markedRate
  apply (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) hRHS (by positivity : 0<((8^t:ℕ):ℝ))).mpr
  simpa only [Real.rpow_natCast] using hpow

/-- The finite Walsh estimate with all marked-fibre hypotheses discharged. -/
theorem walsh_le_of_params {k n r d m T H J : ℕ} (h : Fin k → K[X]) (i₀ : Fin k)
    (hinj : Function.Injective h) (hh : ∀ i, (h i).natDegree<n) (γ : K[X] →+ ZMod 2)
    (haxes : k.choose 2+2 ≤ Iq K r) (hmarks : 2*k ≤ Iq K T)
    (hodd : n+r=2*d+1) (hsplit : d+m=n) (hr : r ≤ d)
    (hX : 1<T) (hsm : H<T) (hsep : r<T) (hJ : J ≤ T)
    (hsize : k*T ≤ m) (hbudget : k*T ≤ d) (hm : 2*T + (2+2*k*H) ≤ m)
    (hmargin : d-T+J + (2+2*k*H) ≤ m) :
    |Char2Chowla.Part30a.fullSpaceWalshCorrK K h n γ| ≤
      (((d/T:ℕ):ℝ)^k * (markedRate K k T J+k*(12*(qK K:ℝ)^(-(H:ℝ)/2)+1/(qK K:ℝ)^r)+
        (((k-1)*((r+n)/T):ℕ):ℝ)/(qK K:ℝ)^T))/distinctWitnessMean K k T +
      Real.sqrt ((((d/T:ℕ):ℝ)^k)^2 /
        (((shiftAxes r h).card:ℝ)*(distinctWitnessMean K k T)^2)) := by
  have ht : 0 ≤ (2:ℝ)^(3*(if k=1 then 1 else k+1))-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hε : 0 ≤ markedRate K k T J := by
    unfold markedRate
    exact Real.rpow_nonneg (by positivity) _
  refine walsh_le_of_marked_fibres h i₀ hinj hh γ haxes hmarks hodd hsplit hr (by omega)
    hsep.le hsm hsize hε ?_
  exact walsh_fibre_le_of_marked h i₀ γ hh hodd hsplit (by omega) hX hsm hsep hJ hbudget hm hmargin

end SuperPolyChar2.Part41g3
