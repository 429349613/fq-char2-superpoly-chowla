import SuperPolyChar2.Part64LowMixedFibre
import SuperPolyChar2.Part64EvenRowLeaf
import SuperPolyChar2.Part64LowTopBox
import SuperPolyChar2.Part63LowDiagonalGatedCubic

/-! Retain the target cubic on the odd row and average out the one
additional frozen top digit of the actual even row. -/
namespace SuperPolyChar2.Part64

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part63 SuperPolyChar2.Part39a
open SuperPolyChar2.Part50SwanBridge
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK

omit [Fintype K] [CharP K 2] in
private theorem goldbachLow_mark_simple {P C : K[X]} (hp : P.Monic) (hir : Irreducible P)
    (hC : C ≠ 0) (hdiv : P ∣ C) (hS : ¬ P^2 ∣ C) :
    P ∈ irredSuppK (sqfreePartK C) := by
  have h0 := (dvd_iff_multK_pos hp hir.prime hC).mp hdiv
  have h1 : ¬ 2 ≤ multK C P := fun hh => hS ((pow_dvd_iff_multK_le hp hir.prime hC 2).mpr hh)
  exact mem_irredSuppK_sqfreePartK.mpr
    ⟨(mem_irredSuppK_iff hC).mpr ⟨hp,hir,hdiv⟩,by omega⟩

set_option maxHeartbeats 950000 in
theorem goldbachLow_mixed_good_residue {a r k m H : ℕ} {π Z R : K[X]}
    (hp : π.IsMonicOfDegree r) (hπ : Irreducible π)
    (hZ : Z.IsMonicOfDegree a) (ha : r+2*m=a+1) (hk : r+a=2*k+1)
    (hk₀ : 1≤k) (hH : 1≤H)
    (s Q e P : Fin 2 → K[X]) (ρ : Fin 2 → ℕ)
    (hs : ∀ i, (s i).Monic) (hQm : ∀ i, (Q i).Monic) (hQsq : ∀ i, Squarefree (Q i))
    (hπQ : ∀ i, ¬ π ∣ Q i)
    (hπA : ∀ i, ¬ π ∣ compactLowActualRow (s i) (Q i) (e i) Z)
    (heC : ∀ i, IsCoprime ((s i)^2*Q i) (e i))
    (he₀ : (e 0).degree < ((2*(s 0).natDegree+(Q 0).natDegree+a:ℕ):WithBot ℕ))
    (he₁ : (e 1).IsMonicOfDegree (2*(s 1).natDegree+(Q 1).natDegree+a+1))
    (ht : coeffTrace π ≠ lowForbiddenTrace (Q 1) (e 1))
    (hPw : ∀ i, P i ∈ compactLowWitnessPool (ρ i) ((s 1)^2*Q 1) ((s 0)^2*Q 0))
    (hρ : Function.Injective ρ)
    (hR : R.Monic) (hRh : R.natDegree≤H)
    (hGood :
      let C := fun i => compactLowOdd π (s i) (Q i) (e i) Z
      (∀ i, P i ∣ C i ∧ ¬(P i)^2 ∣ C i) ∧ ¬ P 0 ∣ C 1 ∧
        (∀ i, (sqfullPartK (C i)).natDegree≤H))
    (hGap : ∀ i, 2*(s i).natDegree+(Q i).natDegree+r+6*H+3≤ρ i)
    (hRoom : 2*ρ 0+5*H+3≤ m) (hOther : ρ 1+6*H+3≤ m) :
    let C := fun i => compactLowOdd π (s i) (Q i) (e i) Z
    let Rf := compactLowFreeze C R
    ∀ w : degreeLT K Rf.natDegree,
    |wAvg (fun x : degreeLT K (m-Rf.natDegree) =>
        ∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) (Z+π*(w.val+Rf*x.val)^2)):ℝ))| ≤
      compactLowCubicRate K (ρ 0) H := by
  intro C Rf w
  obtain ⟨hMarkers,hIso,hFull⟩ := hGood
  have hRf : Rf.natDegree≤5*H+2 := compactLowFreeze_degree C hR hRh hFull
  have hfit : Rf.natDegree+1≤ m := by omega
  let ℓ := m-Rf.natDegree-1
  have hℓ : ℓ+1=m-Rf.natDegree := by unfold ℓ; omega
  let f (W : K[X]) := ∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) (Z+π*W^2)):ℝ)
  have hCdeg (i : Fin 2) : C i ≠ 0 ∧ (C i).natDegree=k+(s i).natDegree+(Q i).natDegree := by
    fin_cases i
    · have h := goldbachLow_odd_shape hp hZ (hs 0) (hQm 0) hk he₀
      exact ⟨h.1.ne_zero,h.2.1⟩
    · change C 1 ≠ 0 ∧ (C 1).natDegree=k+(s 1).natDegree+(Q 1).natDegree
      have h := goldbachLow_even_actual_split hp (hs 1) (hQm 1) he₁ hZ hk ht
      refine ⟨h.2.1,?_⟩
      have hd : (C 1).natDegree=(s 1).natDegree+(Q 1).natDegree+k := h.2.2.1
      rw [hd]
      omega
  have hPC (i : Fin 2) := compactLowWitnessPool_spec.mp (hPw i)
  have hPi : Function.Injective P := by
    intro i j h
    exact hρ ((hPC i).2.2.1.symm.trans ((congrArg natDegree h).trans (hPC j).2.2.1))
  have hMark (i : Fin 2) : P i ∈ irredSuppK (sqfreePartK (C i)) :=
    goldbachLow_mark_simple (hPC i).1 (hPC i).2.1 (hCdeg i).1 (hMarkers i).1 (hMarkers i).2
  have hIso' (i : Fin 2) (hi : i ≠ 0) : ¬ P 0 ∣ C i := by
    have h : i=1 := by fin_cases i <;> simp_all
    rwa [h]
  let L (i : Fin 2) := (π*s i*Q i)*Rf
  have hpdeg : (P 0).natDegree=ρ 0 := (hPC 0).2.2.1
  have hGap0 := hGap 0
  have hpdegH : H<(P 0).natDegree := by omega
  have hnoRf : ¬ P 0 ∣ Rf := compactLowFreeze_target_unit C (hPC 0).2.1 hH hpdegH hR hRh hFull
  have hnoπ : ¬ P 0 ∣ π := by
    intro hd
    have hn := natDegree_le_of_dvd hd hp.monic.ne_zero
    rw [hp.natDegree_eq,hpdeg] at hn
    omega
  have hnoL₀ : ¬ P 0 ∣ s 0*Q 0 := by
    intro hd
    apply (hPC 0).2.2.2
    exact hd.trans ⟨((s 1)^2*Q 1)*s 0,by ring⟩
  have hUnit : ¬ P 0 ∣ L 0 := by
    intro hL
    rcases (hPC 0).2.1.prime.dvd_or_dvd hL with h | h
    · rw [mul_assoc] at h
      exact ((hPC 0).2.1.prime.dvd_or_dvd h).elim hnoπ hnoL₀
    · exact hnoRf h
  have hGeom (i : Fin 2) : (C i).natDegree+H≤ℓ+(P i).natDegree := by
    have h := hGap i
    rw [(hCdeg i).2,(hPC i).2.2.1]
    unfold ℓ
    omega
  have hErase : (univ : Finset (Fin 2)).erase 0={1} := by decide
  have hTail : (∑ i ∈ univ.erase (0:Fin 2), (P i).natDegree)+H≤ℓ := by
    rw [hErase,sum_singleton,(hPC 1).2.2.1]
    unfold ℓ
    omega
  let g (x : K[X]) := f (w.val+Rf*x)
  change |wAvg (fun x : degreeLT K (m-Rf.natDegree) => g x.val)| ≤ _
  rw [←hℓ]
  refine goldbachLow_top_average (ℓ := ℓ) g ?_
  intro t
  let w₀ := w.val+Rf*(Polynomial.C t*X^ℓ)
  let Z₀ := Z+π*w₀^2
  let U (i : Fin 2) := compactLowEven π (s i) (Q i) (e i) Z₀
  obtain ⟨b,hb,hEq⟩ := goldbachLow_mixed_frozen_product hp hπ hZ ha hk hk₀ s Q e hs hQm hQsq
    hπQ hπA heC he₀ he₁ ht hR hfit w t
  let c (i : Fin 2) := (C i).leadingCoeff⁻¹
  let N (i : Fin 2) := oddModulus (C i)
  let V (i : Fin 2) := Polynomial.C (c i)*U i
  let A (i : Fin 2) := Polynomial.C (c i)*L i
  have hNorm (w : K[X]) :
      (∏ i, ∏ P' ∈ irredSuppK (sqfreePartK (N i)),
        (chiMultiPK (N i) {0} P' (splitPairK (V i+A i*w)):ℝ)) =
      (∏ i, ∏ P' ∈ irredSuppK (sqfreePartK (C i)),
        (chiMultiPK (C i) {0} P' (splitPairK (U i+L i*w)):ℝ)) :=
    goldbachLow_finite_affine_norm C U L (fun i => (hCdeg i).1) w
  let f' (x : degreeLT K ℓ) := ∏ i, ∏ P' ∈ irredSuppK (sqfreePartK (N i)),
    (chiMultiPK (N i) {0} P' (splitPairK (V i+A i*x.val)):ℝ)
  have hx (x : degreeLT K ℓ) : g (Polynomial.C t*X^ℓ+x.val) = (b:ℝ)*f' x := by
    unfold g
    have h : w.val+Rf*(Polynomial.C t*X^ℓ+x.val)=w₀+Rf*x.val := by unfold w₀; ring
    rw [h]
    unfold f'
    rw [hNorm x.val]
    unfold f
    exact_mod_cast hEq x
  have hAvg : wAvg (fun x : degreeLT K ℓ => g (Polynomial.C t*X^ℓ+x.val))=(b:ℝ)*wAvg f' := by
    unfold wAvg
    simp only [hx,←mul_sum,mul_div_assoc]
  have hcn (i : Fin 2) : c i ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr (hCdeg i).1)
  have hN (i : Fin 2) : (N i).Monic := oddModulus_monic (hCdeg i).1
  have hNs (i : Fin 2) : sqfreePartK (N i)=sqfreePartK (C i) :=
    (goldbachEvenRow_oddModulus_support (hCdeg i).1).2.1
  have hNd (i : Fin 2) : (N i).natDegree=(C i).natDegree := by
    change (Polynomial.C (c i)*C i).natDegree=(C i).natDegree
    rw [natDegree_C_mul (hcn i)]
  have hNdiv (i : Fin 2) (q : K[X]) : q ∣ N i ↔ q ∣ C i :=
    goldbachEvenRow_dvd_scale (hcn i)
  have hNMark (i : Fin 2) : P i ∈ irredSuppK (sqfreePartK (N i)) := by
    rw [hNs i]; exact hMark i
  have hNGeom (i : Fin 2) : (N i).natDegree+H≤ℓ+(P i).natDegree := by
    rw [hNd i]; exact hGeom i
  have hA : ¬ P 0 ∣ A 0 := fun hd => hUnit ((goldbachEvenRow_dvd_scale (hcn 0)).mp hd)
  have hLeaf := Part41n.marked_dilated_walsh (m:=ℓ) (J:=H) (0:Fin 2) N P V A
    hN (fun i => (hPC i).1) (fun i => (hPC i).2.1) hPi hNMark
    (fun i hi hd => hIso' i hi ((hNdiv i _).mp hd))
    ((hNdiv 0 _).mpr (hMarkers 0).1) (fun hd => (hMarkers 0).2 ((hNdiv 0 _).mp hd))
    hA hpdegH.le (by rw [hpdeg]; unfold ℓ; omega) hNGeom hTail 0 0
  rw [hpdeg] at hLeaf
  simp only [AddMonoidHom.zero_apply,add_zero,Char2Chowla.Part1.signZ2_zero,Int.cast_one,one_mul] at hLeaf
  have hG : |wAvg f'|^(512:ℕ)≤
      2/Real.sqrt ((qK K:ℝ)^(ρ 0))+511*((qK K:ℝ)^H)⁻¹ := by
    change |wAvg f'|^(512:ℕ) ≤ 2 / Real.sqrt ((qK K:ℝ)^(ρ 0)) +
      ((2:ℝ)^9-1)*((qK K:ℝ)^H)⁻¹ at hLeaf
    rw [show (2:ℝ)^9-1 = 511 by norm_num] at hLeaf
    exact hLeaf
  unfold compactLowCubicRate
  rw [hAvg]
  apply (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) (by positivity) (show (0:ℝ)<512 by norm_num)).2
  rw [show (512:ℝ)=((512:ℕ):ℝ) by norm_num,Real.rpow_natCast,abs_mul]
  have hb' : |(b:ℝ)| ≤ 1 := by exact_mod_cast hb
  have hB : |(b:ℝ)| * |wAvg f'| ≤ |wAvg f'| :=
    (mul_le_mul_of_nonneg_right hb' (abs_nonneg (wAvg f'))).trans_eq (one_mul _)
  exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB _).trans hG

end
end SuperPolyChar2.Part64
