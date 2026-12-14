import SuperPolyChar2.Part45iCubicPhaseBridge
import SuperPolyChar2.Part41n2DilatedFibre
import SuperPolyChar2.Part41eFrozenRows
import SuperPolyChar2.Part41g3AxisLift

/-! # Three-bin differencing with an incomplete target box

The nondegenerate leaves are bounded after averaging the pole parameter.
Degenerate directions retain their original product measure and contribute
at most one per leaf. The two rows may have different slopes and share
nonmarker primes.
-/

namespace SuperPolyChar2.Part45p

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part32b SuperPolyChar2.Part39a
open SuperPolyChar2.Part41a SuperPolyChar2.Part41f SuperPolyChar2.Part41g
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK

private theorem incomplete_target_mean {P D : K[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] [Module (ZMod 2) (AdjoinRoot P)]
    (hPm : P.Monic) (Λ R : K[X]) (hunit : ¬ P ∣ Λ*R)
    (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D) {m : ℕ} (hm : P.natDegree ≤ m) (hm' : m ≤ 2*P.natDegree)
    (ds : List (K[X] × K[X])) (hk : ds.length ≤ 9) (c_aff : K[X] × K[X]) (W s : K[X])
    (hind : LinearIndependent (ZMod 2) (fun i : Fin ds.length => genLamPoleCoordK P Λ ds[i])) :
    |wAvg (fun x : degreeLT K m => (deltaList ds (chiMultiPK_genLam Λ c_aff D {s} P)
        (splitPairK (W+R*x.1)) : ℝ))| ≤ 33 / Real.sqrt ((qK K:ℝ)^(m-P.natDegree)) := by
  let F (x : K[X]) := deltaList ds (chiMultiPK_genLam Λ c_aff D {s} P) (splitPairK (W+R*x))
  have h := Part45i.genLam_nine_step_affine_box hPm hD hD2 (n:=m-P.natDegree) (by omega)
    ds hk W R Λ s c_aff hunit hind
  change |wAvg (fun x : degreeLT K m => (F x.1 : ℝ))| ≤ _
  rw [wAvg,card_degreeLTK,Nat.cast_pow,sum_box_by_remainders hPm hm (fun x => (F x : ℝ))]
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos (α:=K))
  rw [abs_div,abs_of_pos (pow_pos hq _)]
  apply (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (pow_pos hq _).le).trans
  rw [← pow_add, Nat.add_sub_of_le hm] at h
  push_cast at h
  exact h

private theorem delta_affine {G J : Type*} [Add G] [Add J] (A B : G → J)
    (ha : ∀ x h, A (x+h) = A x + B h) (ds : List G) (f : J → ℤ) (x : G) :
    deltaList ds (fun y => f (A y)) x = deltaList (ds.map B) f (A x) := by
  induction ds generalizing f x with
  | nil => rfl
  | cons h ds ih =>
    have e : deltaOne h (fun y => f (A y)) = fun y => deltaOne (B h) f (A y) := by
      funext y
      simp [deltaOne,ha]
    simp only [deltaList_cons,List.map_cons,e,ih]

private theorem incomplete_leaf {P D : K[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] [Module (ZMod 2) (AdjoinRoot P)]
    (hPm : P.Monic) (Λ R : K[X]) (hunit : ¬ P ∣ Λ*R)
    (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D) {m : ℕ} (hm : P.natDegree ≤ m) (hm' : m ≤ 2*P.natDegree)
    (ds : List (degreeLT K m)) (hk : ds.length ≤ 9) (c_aff : K[X] × K[X]) (W s : K[X])
    (hind : LinearIndependent (ZMod 2) (fun i : Fin ds.length =>
      genLamPoleCoordK P Λ (splitPairK (R*(ds[i]:K[X]))))) :
    |wAvg (deltaListR ds (target P D Λ R c_aff W s))| ≤
      33 / Real.sqrt ((qK K:ℝ)^(m-P.natDegree)) := by
  let A (x : degreeLT K m) := splitPairK (W+R*x.1)
  let B (x : degreeLT K m) := splitPairK (R*x.1)
  have hA (x h : degreeLT K m) : A (x+h) = A x + B h := by
    change splitPairK (W+R*(x.1+h.1)) = _
    rw [mul_add, ←add_assoc,splitPairK_add]
  have hind' : LinearIndependent (ZMod 2)
      (fun i : Fin (ds.map B).length => genLamPoleCoordK P Λ (ds.map B)[i]) := by
    let e := finCongr (List.length_map B (as := ds))
    have h := hind.comp e e.injective
    convert h using 1
    funext i
    simp [e,B]
  have hf : deltaListR ds (target P D Λ R c_aff W s) = fun x =>
      (deltaList (ds.map B) (chiMultiPK_genLam Λ c_aff D {s} P) (A x) : ℝ) := by
    funext x
    change deltaListR ds (fun y => ((chiMultiPK_genLam Λ c_aff D {s} P (A y):ℤ):ℝ)) x = _
    rw [deltaListR_intCast,delta_affine A B hA]
  rw [hf]
  exact incomplete_target_mean hPm Λ R hunit hD hD2 hm hm' (ds.map B) (by simpa using hk) c_aff W s hind'

/-- Three invariant polynomial bins on a box of dimension between T and 2T.
The second summand is the probability bound for the dependent nine-tuples. -/
theorem three_bin_incomplete {P D : K[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] [Module (ZMod 2) (AdjoinRoot P)]
    (hPm : P.Monic) (Λ R : K[X]) (hunit : ¬ P ∣ Λ*R) (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D)
    {m J : ℕ} (hm : P.natDegree ≤ m) (hm' : m ≤ 2*P.natDegree) (hJ : J ≤ P.natDegree)
    (bs : List (Bin (degreeLT K m))) (hlen : bs.length=3)
    (hbins : ∀ b ∈ bs, ∃ B : K[X], b.subgroup = binSubgroup m B ∧ B ≠ 0 ∧
      IsCoprime ((Λ*R)*B) P ∧ J ≤ m-B.natDegree)
    (c_aff : K[X] × K[X]) (W s : K[X]) (l : degreeLT K m →+ ZMod 2) (a : ZMod 2) :
    |wAvg (withBins bs (fun x => (Char2Chowla.Part1.signZ2 (a+l x):ℝ) *
      target P D Λ R c_aff W s x))|^512 ≤
      33 / Real.sqrt ((qK K:ℝ)^(m-P.natDegree)) + 511 * ((qK K:ℝ)^J)⁻¹ := by
  classical
  let Hs := bs.flatMap fun b => [b.subgroup,b.subgroup,b.subgroup]
  let wt := (Hs.map (fun H => (1:ℝ)/(subgroupCard H:ℝ))).prod
  let φ := Part41b2.poleIncrement (P:=P) (m:=m) (Λ*R)
  let f (x : degreeLT K m) := (Char2Chowla.Part1.signZ2 (a+l x):ℝ)*target P D Λ R c_aff W s x
  let C := 33 / Real.sqrt ((qK K:ℝ)^(m-P.natDegree))
  let bad (ds : List (degreeLT K m)) : ℝ :=
    if LinearIndependent (ZMod 2) (Part41b2.increments φ ds) then 0 else 1
  have hlen' : Hs.length=9 := by simp [Hs,hlen]
  have hw : 0 ≤ wt := by
    apply List.prod_nonneg
    intro y hy
    obtain ⟨H,_,rfl⟩ := List.mem_map.mp hy
    positivity
  have hatom H (hH : H ∈ Hs) (y : AdjoinRoot P) :
      (((univ : Finset (degreeLT K m)).filter (fun x => x∈H ∧ φ x=y)).card:ℝ) ≤
        (subgroupCard H:ℝ)*((qK K:ℝ)^J)⁻¹ := by
    obtain ⟨b,hb,hbH⟩ := List.mem_flatMap.mp hH
    have he : H=b.subgroup := by simpa using hbH
    obtain ⟨B,hsub,hB,hcop,hfit⟩ := hbins b hb
    rw [he,hsub]
    exact Part41b2.bin_atom_le hPm hB hcop hJ hfit y
  have hd := Part41b2.listProd_dependent_le Hs φ (p:=((qK K:ℝ)^J)⁻¹) (by positivity) hatom
  rw [hlen'] at hd
  have hmass : wt * ((listProd Hs).card:ℝ)=1 := Part41b2.normalized_mass Hs
  have htree := bins_bound bs f
  rw [hlen] at htree
  apply htree.trans
  calc
    _ ≤ wt * ∑ ds ∈ listProd Hs, (C+bad ds) := by
      apply mul_le_mul_of_nonneg_left _ hw
      apply Finset.sum_le_sum
      intro ds hds
      have hk : ds.length=9 := (mem_listProd_length hds).trans hlen'
      have he : deltaListR ds f = deltaListR ds (target P D Λ R c_aff W s) := by
        funext x
        dsimp only [f]
        rw [delta_product,delta_affine_walsh l a ds (by omega),one_mul]
      rw [he]
      by_cases hind : LinearIndependent (ZMod 2) (Part41b2.increments φ ds)
      · simp only [bad,hind,ite_true,add_zero]
        apply incomplete_leaf hPm Λ R hunit hD hD2 hm hm' ds hk.le
        convert hind using 1
        funext i
        exact genLam_bin_pole_eq Λ R ds[i]
      · simp only [bad,hind,ite_false]
        have hf (x : degreeLT K m) : |target P D Λ R c_aff W s x| ≤ 1 := by
          unfold target
          exact_mod_cast abs_chiMultiPK_genLam_le_one Λ c_aff D {s} P _
        have hcap := delta_abs_le ds _ hf
        have hcard : (0:ℝ) < Fintype.card (degreeLT K m) := by exact_mod_cast Fintype.card_pos
        unfold wAvg
        rw [abs_div,abs_of_pos hcard,div_le_iff₀ hcard]
        have hsum := (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun x (_ : x ∈ univ) => hcap x))
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hsum
        exact hsum.trans (le_mul_of_one_le_left hcard.le (le_add_of_nonneg_left (by dsimp [C]; positivity)))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_add,← mul_assoc,hmass,one_mul]
      apply add_le_add (le_refl _)
      norm_num at hd
      simpa only [wt,bad,one_div] using hd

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
theorem three_bin_marked_product {m J : ℕ} (i₀ : Fin 2) (D P U c : Fin 2 → K[X])
    (hmon : ∀ i, (D i).Monic) (hPm : ∀ i, (P i).Monic) (hir : ∀ i, Irreducible (P i))
    (hinj : Function.Injective P) (hmark : ∀ i, P i ∈ irredSuppK (sqfreePartK (D i)))
    (hiso : ∀ i, i≠i₀ → ¬ P i₀ ∣ D i) (hdiv : P i₀ ∣ D i₀) (hsimple : ¬(P i₀)^2 ∣ D i₀)
    (hc : ¬ P i₀ ∣ c i₀) (hJ : J ≤ (P i₀).natDegree) (hbox : (P i₀).natDegree ≤ m) (hshort : m ≤ 2*(P i₀).natDegree)
    (hrow : ∀ i, (D i).natDegree+J ≤ m+(P i).natDegree)
    (hothers : (∑ i ∈ univ.erase i₀,(P i).natDegree)+J ≤ m)
    (l : degreeLT K m →+ ZMod 2) (a : ZMod 2) :
    |wAvg (fun x : degreeLT K m => (Char2Chowla.Part1.signZ2 (a+l x):ℝ) *
      ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)), (chiMultiPK (D i) {0} p
        (splitPairK (U i+c i*x.1)):ℝ))|^512 ≤
      33/Real.sqrt ((qK K:ℝ)^(m-(P i₀).natDegree)) + 511*((qK K:ℝ)^J)⁻¹ := by
  classical
  let Q := P i₀
  let _ : Fact (Irreducible Q) := ⟨hir i₀⟩
  let _ : CharP (AdjoinRoot Q) 2 := charPAdjoinRootK Q
  let _ : Fintype (AdjoinRoot Q) := fintypeAdjoinRootK Q
  let _ : Module (ZMod 2) (AdjoinRoot Q) := AddCommGroup.zmodModule
    (fun x => by rw [two_nsmul,CharTwo.add_self_eq_zero])
  let E : Fin 2 → PrimeFactor K := fun i => ⟨P i,D i,{0},c i,U i,hir i⟩
  let S := univ.erase i₀
  let B := ∏ i ∈ S, P i
  let tail := polynomialBin m B S E (fun i hi => Finset.dvd_prod_of_mem P hi)
  let row := fun i => rowBin m (D i) (P i) (c i) (U i)
  let bs := (List.finRange 2).map row ++ [tail]
  have hlen : bs.length=3 := by simp [bs]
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
  have H := three_bin_incomplete (P:=Q) (D:=D i₀) (hPm i₀) 1 (c i₀) (by simpa using hc)
    hdiv hsimple hbox hshort hJ bs hlen hfits (splitPairK (U i₀)) 0 0 l a
  have hv (x : degreeLT K m) : withBins bs (fun y => (Char2Chowla.Part1.signZ2 (a+l y):ℝ) *
        target Q (D i₀) 1 (c i₀) (splitPairK (U i₀)) 0 0 y) x =
      (Char2Chowla.Part1.signZ2 (a+l x):ℝ) * ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)),
        (chiMultiPK (D i) {0} p (splitPairK (U i+c i*x.1)):ℝ) := by
    let g (i : Fin 2) (p : K[X]) := (chiMultiPK (D i) {0} p (splitPairK (U i+c i*x.1)):ℝ)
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
  exact H



open Char2Chowla.Part27a2A Char2Chowla.Part27a2B Char2Chowla.Part27a3B Char2Chowla.Part27b2C
open SuperPolyChar2.Part41e

/-- Two genuine Möbius rows on the full input box. The squarefull part and
the sign at infinity are kept in every frozen residue class. The slopes can
differ, in particular after division by a compatible square divisor. -/
theorem three_bin_mobius_fibre {m J : ℕ} (i₀ : Fin 2) (D P U c : Fin 2 → K[X]) (R : K[X])
    (hmon : ∀ i, (D i).Monic) (hPm : ∀ i, (P i).Monic) (hir : ∀ i, Irreducible (P i))
    (hinj : Function.Injective P) (hmark : ∀ i, P i ∈ irredSuppK (sqfreePartK (D i)))
    (hiso : ∀ i, i≠i₀ → ¬ P i₀ ∣ D i) (hdiv : P i₀ ∣ D i₀) (hsimple : ¬(P i₀)^2 ∣ D i₀)
    (hRm : R.Monic) (hR : R.natDegree ≤ m) (hfreeze : ∀ i, freezeMod D ∣ c i * R)
    (hc : ¬ P i₀ ∣ c i₀*R) (hJ : J ≤ (P i₀).natDegree)
    (hbox : (P i₀).natDegree ≤ m-R.natDegree) (hshort : m-R.natDegree ≤ 2*(P i₀).natDegree)
    (hrow : ∀ i, (D i).natDegree+J ≤ (m-R.natDegree)+(P i).natDegree)
    (hothers : (∑ i ∈ univ.erase i₀, (P i).natDegree)+J ≤ m-R.natDegree)
    (height : ∀ i (x : degreeLT K m), (U i+c i*x.1).natDegree ≤ (D i).natDegree) :
    |wAvg (fun x : degreeLT K m => ∏ i, (muK ((U i+c i*x.1)^2 + X*(D i)^2) : ℝ))| ≤
      (33/Real.sqrt ((qK K:ℝ)^(m-R.natDegree-(P i₀).natDegree)) +
        511*((qK K:ℝ)^J)⁻¹)^((512:ℝ)⁻¹) := by
  classical
  let F (x : K[X]) := ∏ i, (muK ((U i+c i*x)^2+X*(D i)^2):ℝ)
  change |wAvg (fun x : degreeLT K m => F x.1)| ≤ _
  rw [wAvg,card_degreeLTK,Nat.cast_pow]
  apply abs_box_mean_le_of_residue hRm hR F
  intro w
  let M := m-R.natDegree
  let A i := U i + c i*w.1
  let S i := c i*R
  let v : ℝ := ∏ i, ((oddInfSignK K (D i).natDegree *
    chiSingleHcanK (D i) 0 (splitPairK (A i)) : ℤ):ℝ)
  have hv : |v| ≤ 1 := by
    dsimp [v]
    rw [Finset.abs_prod]
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro i _
    exact_mod_cast (show |oddInfSignK K (D i).natDegree *
      chiSingleHcanK (D i) 0 (splitPairK (A i))| ≤ 1 by
      rw [abs_mul,abs_oddInfSignK,one_mul]
      exact abs_chiSingleHcanK_le_one ..)
  let g (x : degreeLT K M) : ℝ := ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)),
    (chiMultiPK (D i) {0} p (splitPairK (A i+S i*x.1)):ℝ)
  have hf (x : degreeLT K M) : F (w.1+R*x.1)=v*g x := by
    dsimp only [F,v,g]
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    obtain ⟨t,ht⟩ := hfreeze i
    have he : U i+c i*(w.1+R*x.1)=A i+freezeMod D*(t*x.1) := by
      dsimp only [A]
      rw [mul_add,←add_assoc,←mul_assoc (c i) R,ht,mul_assoc]
    have hvv : A i+S i*x.1 = A i+freezeMod D*(t*x.1) := by dsimp [S]; rw [ht,mul_assoc]
    have hd : 1 ≤ (D i).natDegree := by
      have hpd := Irreducible.natDegree_pos (hir i)
      have hfac := ((mem_irredSuppK_iff (sqfreePartK_monic (D i)).ne_zero).mp (hmark i)).2.2
      have hdvd : P i ∣ D i := dvd_trans hfac ⟨_,monic_eq_sqfreePartK_mul_sqfullPartK (hmon i)⟩
      have := Polynomial.natDegree_le_of_dvd hdvd (hmon i).ne_zero
      omega
    have hh := height i ⟨w.1+R*x.1,Part41g3.class_mem hRm hR w x⟩
    change (U i+c i*(w.1+R*x.1)).natDegree ≤ _ at hh
    rw [he] at hh ⊢
    rw [hvv]
    exact_mod_cast odd_row_on_class D i (A i) (t*x.1) (hmon i) rfl hd hh
  have hg := three_bin_marked_product (m:=M) i₀ D P A S hmon hPm hir hinj hmark hiso hdiv hsimple
    hc hJ hbox hshort hrow hothers 0 0
  have hg' : |wAvg g|^512 ≤ 33/Real.sqrt ((qK K:ℝ)^(M-(P i₀).natDegree)) +
      511*((qK K:ℝ)^J)⁻¹ := by
    have hsign (x : degreeLT K M) :
        (Char2Chowla.Part1.signZ2 ((0:ZMod 2)+(0:degreeLT K M →+ ZMod 2) x):ℝ)=1 := by rfl
    simpa only [hsign,one_mul,g] using hg
  have H := (Real.le_rpow_inv_iff_of_pos (abs_nonneg (wAvg g))
    (show 0 ≤ 33/Real.sqrt ((qK K:ℝ)^(M-(P i₀).natDegree)) + 511*((qK K:ℝ)^J)⁻¹ by positivity)
    (by norm_num : (0:ℝ)<512)).mpr (by exact_mod_cast hg')
  simp_rw [hf]
  rw [← Finset.mul_sum,mul_div_assoc,abs_mul]
  exact (mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans (by
    simpa [wAvg,card_degreeLTK,M] using H)


omit [CharP K 2] in
/-- Removing the two fixed squarefree factors used to put primitive Möbius
rows in Frobenius coordinates preserves the absolute value of the average. -/
theorem remove_squarefree_multipliers {m : ℕ} (N : Fin 2 → K[X]) (F : Fin 2 → K[X] → K[X])
    (sqf : ∀ i, Squarefree (N i))
    (cop : ∀ i (x : degreeLT K m), IsCoprime (N i) (F i x.1)) :
    |wAvg (fun x : degreeLT K m => ∏ i, (muK (N i*F i x.1):ℝ))| =
      |wAvg (fun x : degreeLT K m => ∏ i, (muK (F i x.1):ℝ))| := by
  classical
  let c := ∏ i, (muK (N i):ℝ)
  have hpoint (x : degreeLT K m) :
      (∏ i, (muK (N i*F i x.1):ℝ)) = c * ∏ i, (muK (F i x.1):ℝ) := by
    dsimp [c]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    exact_mod_cast muK_mul_coprime (cop i x)
  have hc : |c|=1 := by
    rw [show c = ∏ i,(muK (N i):ℝ) by rfl, Finset.abs_prod]
    refine Finset.prod_eq_one (fun i _ => ?_)
    exact_mod_cast (show |muK (N i)|=1 by simp [muK,sqf i])
  simp_rw [hpoint]
  rw [wAvg,← Finset.mul_sum,mul_div_assoc,abs_mul,hc,one_mul]
  rfl

end SuperPolyChar2.Part45p
