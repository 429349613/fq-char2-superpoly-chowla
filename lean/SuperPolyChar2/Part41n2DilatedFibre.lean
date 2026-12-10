import SuperPolyChar2.Part41g2ProductEstimate

/-! # The marked polynomial box with one slope and mark degree per row -/

namespace SuperPolyChar2.Part41n

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b2A
open SuperPolyChar2.Part41a SuperPolyChar2.Part41g SuperPolyChar2.Part41f SuperPolyChar2.Part39a
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK

private theorem withBins_value {G : Type*} [AddCommGroup G] (bs : List (Bin G)) (f : G → ℝ) (x : G) :
    withBins bs f x = (bs.map (fun b => b.mask x*b.phase x)).prod * f x := by
  induction bs with
  | nil => simp [withBins]
  | cons b bs ih => simp only [withBins,List.map_cons,List.prod_cons,ih]; ring

private theorem target_eq_raw {P D : K[X]} (c U : K[X]) {m : ℕ} (x : degreeLT K m) :
    target P D 1 c (splitPairK U) 0 0 x = (chiMultiPK D {0} P (splitPairK (U+c*x.1)) : ℝ) := by
  unfold target Part32b.chiMultiPK_genLam
  congr 2
  apply frobNormMapK_injective
  rw [Part32b.frobNormMapK_genLamAffineK,frobNormMapK_splitPairK,frobNormMapK_splitPairK,
    frobNormMapK_splitPairK]
  ring

/-- Full simple-prime product, with distinct slopes, degrees, and offsets.
The individual nonmarker budgets and the aggregate marker budget are explicit. -/
theorem marked_dilated_walsh {k m J : ℕ} (i₀ : Fin k) (D P U c : Fin k → K[X])
    (hmon : ∀ i, (D i).Monic) (hPm : ∀ i, (P i).Monic) (hir : ∀ i, Irreducible (P i))
    (hinj : Function.Injective P) (hmark : ∀ i, P i ∈ irredSuppK (sqfreePartK (D i)))
    (hiso : ∀ i, i≠i₀ → ¬ P i₀ ∣ D i) (hdiv : P i₀ ∣ D i₀) (hsimple : ¬(P i₀)^2 ∣ D i₀)
    (hc : ¬ P i₀ ∣ c i₀) (hJ : J ≤ (P i₀).natDegree) (hbox : 2*(P i₀).natDegree ≤ m)
    (hrow : ∀ i, (D i).natDegree+J ≤ m+(P i).natDegree)
    (hothers : (∑ i ∈ univ.erase i₀,(P i).natDegree)+J ≤ m)
    (l : degreeLT K m →+ ZMod 2) (a : ZMod 2) :
    |wAvg (fun x : degreeLT K m => (Char2Chowla.Part1.signZ2 (a+l x):ℝ) *
      ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)), (chiMultiPK (D i) {0} p
        (splitPairK (U i+c i*x.1)):ℝ))|^(8^(k+1)) ≤
      2/Real.sqrt ((qK K:ℝ)^(P i₀).natDegree) + ((2:ℝ)^(3*(k+1))-1)*((qK K:ℝ)^J)⁻¹ := by
  classical
  let Q := P i₀
  let _ : Fact (Irreducible Q) := ⟨hir i₀⟩
  let _ : CharP (AdjoinRoot Q) 2 := charPAdjoinRootK Q
  let _ : Fintype (AdjoinRoot Q) := fintypeAdjoinRootK Q
  let _ : Module (ZMod 2) (AdjoinRoot Q) := AddCommGroup.zmodModule
    (fun x => by rw [two_nsmul,CharTwo.add_self_eq_zero])
  let E : Fin k → PrimeFactor K := fun i => ⟨P i,D i,{0},c i,U i,hir i⟩
  let S := univ.erase i₀
  let B := ∏ i ∈ S, P i
  let tail := polynomialBin m B S E (fun i hi => Finset.dvd_prod_of_mem P hi)
  let row := fun i => rowBin m (D i) (P i) (c i) (U i)
  let bs := (List.finRange k).map row ++ [tail]
  have hlen : bs.length=k+1 := by simp [bs]
  have hn : bs≠[] := by intro hz; rw [hz] at hlen; simp at hlen
  have hunit : IsCoprime (c i₀) Q := ((hir i₀).coprime_iff_not_dvd.mpr hc).symm
  have hfits (b : Bin (degreeLT K m)) (hb : b∈bs) :
      ∃ Y : K[X], b.subgroup = binSubgroup m Y ∧ Y≠0 ∧ IsCoprime ((1*c i₀)*Y) Q ∧ J ≤ m-Y.natDegree := by
    rcases List.mem_append.mp hb with hr | ht
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      have havoid : Q ∉ unmarked (D i) (P i) := by
        by_cases he : i=i₀
        · subst i; exact Finset.notMem_erase _ _
        · intro hp
          have hv := ((mem_irredSuppK_iff (sqfreePartK_monic (D i)).ne_zero).mp
            (Finset.mem_of_mem_erase hp)).2.2
          exact hiso i he (dvd_trans hv ⟨_,monic_eq_sqfreePartK_mul_sqfullPartK (hmon i)⟩)
      obtain ⟨hm,hd,hcp⟩ := row_modulus_spec (hmon i) (hmark i) (hPm i₀) (hir i₀) havoid
      exact ⟨_,rfl,hm.ne_zero,by simpa using hunit.mul_left hcp,by have := hrow i; omega⟩
    · have he := List.mem_singleton.mp ht
      subst b
      have hm : B.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => hPm i)
      have hd : B.natDegree=∑ i ∈ S,(P i).natDegree :=
        Polynomial.natDegree_prod_of_monic _ _ (fun i _ => hPm i)
      have hcp : IsCoprime B Q := by
        apply IsCoprime.prod_left
        intro i hi
        apply (hir i).coprime_iff_not_dvd.mpr
        intro hz
        exact (Finset.ne_of_mem_erase hi) (hinj (monic_prime_dvd_prime_eq (hPm i) (hPm i₀)
          (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hir i))
          (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hir i₀)) hz))
      exact ⟨B,rfl,hm.ne_zero,by simpa using hunit.mul_left hcp,by rw [hd]; dsimp [S]; omega⟩
  have H := good_fibre_walsh (P:=Q) (D:=D i₀) (hPm i₀) 1 (c i₀) (by simpa using hc)
    hdiv hsimple hbox hJ bs hn hfits (splitPairK (U i₀)) 0 0 l a
  have hv (x : degreeLT K m) : withBins bs (fun y => (Char2Chowla.Part1.signZ2 (a+l y):ℝ) *
        target Q (D i₀) 1 (c i₀) (splitPairK (U i₀)) 0 0 y) x =
      (Char2Chowla.Part1.signZ2 (a+l x):ℝ) * ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)),
        (chiMultiPK (D i) {0} p (splitPairK (U i+c i*x.1)):ℝ) := by
    let g (i : Fin k) (p : K[X]) := (chiMultiPK (D i) {0} p (splitPairK (U i+c i*x.1)):ℝ)
    have ht : tail.mask x*tail.phase x = ∏ i ∈ S, g i (P i) :=
      polynomialBin_factorization m B S E _ x
    rw [withBins_value,target_eq_raw]
    simp only [bs,row,List.map_append,List.map_map,List.map_cons,List.map_nil,List.prod_append,
      List.prod_cons,List.prod_nil,mul_one,Function.comp_def,rowBin_value,ht,←Fin.prod_univ_def]
    change ((∏ i,∏ p ∈ unmarked (D i) (P i),g i p) * (∏ i ∈ S,g i (P i))) *
      (_*g i₀ (P i₀)) = _ * _
    have hg : (∏ i,∏ p ∈ unmarked (D i) (P i),g i p) *
        ((∏ i ∈ S,g i (P i))*g i₀ (P i₀)) = ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)),g i p := by
      rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i₀),←Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => Finset.prod_erase_mul _ _ (hmark i))
    rw [←hg]; ring
  rw [funext hv] at H
  simpa only [hlen] using H

end SuperPolyChar2.Part41n
