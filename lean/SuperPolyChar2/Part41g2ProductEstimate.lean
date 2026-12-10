import SuperPolyChar2.Part41gMarkedFactors
import SuperPolyChar2.Part41fGoodFibre

/-! # Exponential bound on a polynomial box with a marked simple prime in each row -/

namespace SuperPolyChar2.Part41g

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b2A
open SuperPolyChar2.Part41a SuperPolyChar2.Part41f SuperPolyChar2.Part39a
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (n : ℕ) : Fintype (degreeLT K n) := fintypeDegreeLTK K n

private theorem withBins_scalar {G : Type*} [AddCommGroup G] (bs : List (Bin G)) (f g : G → ℝ) (x : G) :
    withBins bs (fun y => g y * f y) x = g x * withBins bs f x := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [withBins,ih]; ring

private theorem raw_target {P D : K[X]} (c U : K[X]) {m : ℕ} (x : degreeLT K m) :
    target P D 1 c (splitPairK U) 0 0 x =
      (chiMultiPK D {0} P (splitPairK (U+c*x.1)) : ℝ) := by
  unfold target SuperPolyChar2.Part32b.chiMultiPK_genLam
  congr 2
  apply frobNormMapK_injective
  rw [SuperPolyChar2.Part32b.frobNormMapK_genLamAffineK,
      frobNormMapK_splitPairK,frobNormMapK_splitPairK,frobNormMapK_splitPairK]
  ring

theorem good_marked_product {k T d m J : ℕ} (i₀ : Fin k) (D P U : Fin k → K[X]) (c : K[X])
    (hmon : ∀ i, (D i).Monic) (hd : ∀ i, (D i).natDegree ≤ d)
    (hPm : ∀ i, (P i).Monic) (hPi : ∀ i, Irreducible (P i))
    (hPT : ∀ i, (P i).natDegree = T) (hdist : Function.Injective P)
    (hmark : ∀ i, P i ∈ irredSuppK (sqfreePartK (D i)))
    (hiso : ∀ i, i ≠ i₀ → ¬ P i₀ ∣ D i)
    (hdiv : P i₀ ∣ D i₀) (hsimple : ¬(P i₀)^2 ∣ D i₀) (hc : ¬ P i₀ ∣ c)
    (hbudget : k*T ≤ d) (hm : 2*T ≤ m) (hJ : J ≤ T) (hmargin : d-T+J ≤ m)
    (l : degreeLT K m →+ ZMod 2) (a : ZMod 2) :
    |wAvg (fun x : degreeLT K m => (Char2Chowla.Part1.signZ2 (a+l x):ℝ) *
      ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)),
        (chiMultiPK (D i) {0} p (splitPairK (U i+c*x.1)) : ℝ))|^(8^(if k=1 then 1 else k+1)) ≤
        2/Real.sqrt ((qK K:ℝ)^T) + ((2:ℝ)^(3*(if k=1 then 1 else k+1))-1)*((qK K:ℝ)^J)⁻¹ := by
  classical
  let Q := P i₀
  let _ : Fact (Irreducible Q) := ⟨hPi i₀⟩
  let _ : CharP (AdjoinRoot Q) 2 := charPAdjoinRootK Q
  let _ : Fintype (AdjoinRoot Q) := fintypeAdjoinRootK Q
  let _ : Module (ZMod 2) (AdjoinRoot Q) := AddCommGroup.zmodModule (fun x => by rw [two_nsmul,CharTwo.add_self_eq_zero])
  let bs := if k=1 then [rowBin m (D i₀) Q c (U i₀)] else markedBins i₀ D P U c hPi m
  have hlen : bs.length = if k=1 then 1 else k+1 := by dsimp [bs]; split <;> simp
  have hbs : bs ≠ [] := by intro hz; rw [hz] at hlen; dsimp at hlen; split at hlen <;> omega
  have hunit : IsCoprime c Q := ((hPi i₀).coprime_iff_not_dvd.mpr hc).symm
  have hrow (i : Fin k) :
      ∃ B : K[X], (rowBin m (D i) (P i) c (U i)).subgroup = binSubgroup m B ∧ B ≠ 0 ∧
        IsCoprime ((1*c)*B) Q ∧ J ≤ m-B.natDegree := by
    have he : Q ∉ unmarked (D i) (P i) := by
      by_cases hi : i=i₀
      · subst i
        exact Finset.notMem_erase _ _
      · intro hx
        have hv := ((mem_irredSuppK_iff (sqfreePartK_monic (D i)).ne_zero).mp
          (Finset.mem_of_mem_erase hx)).2.2
        exact hiso i hi (dvd_trans hv ⟨_,monic_eq_sqfreePartK_mul_sqfullPartK (hmon i)⟩)
    obtain ⟨hBm,hBd,hcop⟩ := row_modulus_spec (hmon i) (hmark i) (hPm i₀) (hPi i₀) he
    refine ⟨_,rfl,hBm.ne_zero,by simpa using hunit.mul_left hcop,?_⟩
    rw [hPT] at hBd
    have := hd i
    omega
  have hbins (b) (hb : b ∈ bs) : ∃ B : K[X], b.subgroup = binSubgroup m B ∧ B ≠ 0 ∧
        IsCoprime ((1*c)*B) Q ∧ J ≤ m-B.natDegree := by
    dsimp only [bs] at hb
    split at hb
    · exact (List.mem_singleton.mp hb) ▸ hrow i₀
    · rw [markedBins,List.mem_append] at hb
      rcases hb with hb | hb
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
        exact hrow i
      · have he := List.mem_singleton.mp hb
        subst b
        obtain ⟨hBm,hBd,hcop⟩ := other_modulus_spec i₀ P hPm hPi hdist hPT
        refine ⟨_,rfl,hBm.ne_zero,by simpa using hunit.mul_left hcop,?_⟩
        rw [hBd]
        have hk : 0<k := Nat.pos_of_ne_zero (fun hz => by have := i₀.isLt; omega)
        have he : (k-1)*T+T=k*T := by conv_rhs => rw [show k=(k-1)+1 by omega,Nat.add_mul,one_mul]
        omega
  have H := good_fibre_walsh (P:=Q) (D:=D i₀) (hPm i₀) 1 c (by simpa using hc)
    hdiv hsimple (hPT i₀ ▸ hm) (hPT i₀ ▸ hJ) bs hbs hbins (splitPairK (U i₀)) 0 0 l a
  have he (x : degreeLT K m) :
      withBins bs (target Q (D i₀) 1 c (splitPairK (U i₀)) 0 0) x =
        ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)), (chiMultiPK (D i) {0} p (splitPairK (U i+c*x.1)):ℝ) := by
    simp_rw [show target Q (D i₀) 1 c (splitPairK (U i₀)) 0 0 =
        (fun y : degreeLT K m => (chiMultiPK (D i₀) {0} Q (splitPairK (U i₀+c*y.1)):ℝ)) from funext (raw_target c (U i₀))]
    dsimp only [bs]
    split
    · rename_i hk
      subst k
      have hi : i₀ = 0 := Subsingleton.elim _ _
      simpa [Fin.prod_univ_one, Q, hi] using oneBin_value m (D i₀) (P i₀) c (U i₀) (hmark i₀) x
    · exact markedBins_value i₀ D P U c hPi m hmark x
  simp_rw [show withBins bs (fun x => (Char2Chowla.Part1.signZ2 (a+l x):ℝ) *
      target Q (D i₀) 1 c (splitPairK (U i₀)) 0 0 x) =
      (fun x => (Char2Chowla.Part1.signZ2 (a+l x):ℝ) * ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)),
       (chiMultiPK (D i) {0} p (splitPairK (U i+c*x.1)):ℝ)) from
      funext (fun x => (withBins_scalar ..).trans (congrArg _ (he x)))] at H
  simpa only [hlen,Q,hPT] using H

end SuperPolyChar2.Part41g
