import SuperPolyChar2.Part45pThreeBinFibre

/-! # A single invariant bin for a marked polynomial fibre

Three differences produce eight corners. Dependent triples cost at most
seven times the largest pole atom. In the short box only the outer pole
coordinate covers the full residue field. The inner Weyl sum has
`q^(m - natDegree P)` terms.
-/

namespace SuperPolyChar2.Part48d4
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

/-- A single invariant bin with the incomplete polynomial quotient sum. -/
theorem single_bin_incomplete {P D : K[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] [Module (ZMod 2) (AdjoinRoot P)]
    (hPm : P.Monic) (Λ R : K[X]) (hunit : ¬ P ∣ Λ*R) (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D)
    {m J : ℕ} (hm : P.natDegree ≤ m) (hm' : m ≤ 2*P.natDegree) (hJ : J ≤ P.natDegree)
    (bs : List (Bin (degreeLT K m))) (hlen : bs.length=1)
    (hbins : ∀ b ∈ bs, ∃ B : K[X], b.subgroup = binSubgroup m B ∧ B ≠ 0 ∧
      IsCoprime ((Λ*R)*B) P ∧ J ≤ m-B.natDegree)
    (c_aff : K[X] × K[X]) (W s : K[X]) (l : degreeLT K m →+ ZMod 2) (a : ZMod 2) :
    |wAvg (withBins bs (fun x => (Char2Chowla.Part1.signZ2 (a+l x):ℝ) *
      target P D Λ R c_aff W s x))|^8 ≤
      33 / Real.sqrt ((qK K:ℝ)^(m-P.natDegree)) + 7 * ((qK K:ℝ)^J)⁻¹ := by
  classical
  let Hs := bs.flatMap fun b => [b.subgroup,b.subgroup,b.subgroup]
  let wt := (Hs.map (fun H => (1:ℝ)/(subgroupCard H:ℝ))).prod
  let φ := Part41b2.poleIncrement (P:=P) (m:=m) (Λ*R)
  let f (x : degreeLT K m) := (Char2Chowla.Part1.signZ2 (a+l x):ℝ)*target P D Λ R c_aff W s x
  let C := 33 / Real.sqrt ((qK K:ℝ)^(m-P.natDegree))
  let bad (ds : List (degreeLT K m)) : ℝ :=
    if LinearIndependent (ZMod 2) (Part41b2.increments φ ds) then 0 else 1
  have hlen' : Hs.length=3 := by simp [Hs,hlen]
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
      have hk : ds.length=3 := (mem_listProd_length hds).trans hlen'
      have he : deltaListR ds f = deltaListR ds (target P D Λ R c_aff W s) := by
        funext x
        dsimp only [f]
        rw [delta_product,delta_affine_walsh l a ds (by omega),one_mul]
      rw [he]
      by_cases hind : LinearIndependent (ZMod 2) (Part41b2.increments φ ds)
      · simp only [bad,hind,ite_true,add_zero]
        apply incomplete_leaf hPm Λ R hunit hD hD2 hm hm' ds (by omega)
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

private theorem target_eq_raw {P D : K[X]} (c U : K[X]) {m : ℕ} (x : degreeLT K m) :
    target P D 1 c (splitPairK U) 0 0 x = (chiMultiPK D {0} P (splitPairK (U+c*x.1)) : ℝ) := by
  unfold target Part32b.chiMultiPK_genLam
  congr 2
  apply frobNormMapK_injective
  rw [Part32b.frobNormMapK_genLamAffineK,frobNormMapK_splitPairK,frobNormMapK_splitPairK,
    frobNormMapK_splitPairK]
  ring


/-- Select the complete-field leaf only when the box has two complete
residue coordinates. -/
noncomputable def leafBound (q : ℝ) (m d : ℕ) : ℝ :=
  if 2*d ≤ m then 2/Real.sqrt (q^d) else 33/Real.sqrt (q^(m-d))

set_option maxHeartbeats 550000 in
/-- The full product of simple local factors of one genuine marked row,
with its single bin equal to the product of all nonmarker primes. -/
theorem marked_row {m J : ℕ} (D P U c : K[X]) (hmon : D.Monic) (hp : P.Monic)
    (hir : Irreducible P) (hmark : P ∈ irredSuppK (sqfreePartK D))
    (hdiv : P ∣ D) (hsi : ¬ P^2 ∣ D) (hc : ¬ P ∣ c) (hJ : J ≤ P.natDegree)
    (hm : P.natDegree ≤ m) (hfit : D.natDegree+J ≤ m+P.natDegree)
    (l : degreeLT K m →+ ZMod 2) (a : ZMod 2) :
    |wAvg (fun x : degreeLT K m => (Char2Chowla.Part1.signZ2 (a+l x):ℝ) *
      ∏ p ∈ irredSuppK (sqfreePartK D), (chiMultiPK D {0} p
        (splitPairK (U+c*x.1)):ℝ))|^8 ≤
      leafBound (qK K) m P.natDegree + 7*((qK K:ℝ)^J)⁻¹ := by
  classical
  let _ : Fact (Irreducible P) := ⟨hir⟩
  let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
  let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
  let _ : Module (ZMod 2) (AdjoinRoot P) := AddCommGroup.zmodModule
    (fun x => by rw [two_nsmul,CharTwo.add_self_eq_zero])
  let bs := [rowBin m D P c U]
  have hbin : ∀ b ∈ bs, ∃ B : K[X], b.subgroup = binSubgroup m B ∧ B ≠ 0 ∧
      IsCoprime ((1*c)*B) P ∧ J ≤ m-B.natDegree := by
    intro b hb
    have hx : b=rowBin m D P c U := by simpa only [bs,List.mem_singleton] using hb
    subst b
    obtain ⟨hB,hdeg,hcop⟩ := row_modulus_spec hmon hmark hp hir (Finset.notMem_erase _ _)
    exact ⟨_,rfl,hB.ne_zero,by simpa using (hir.coprime_iff_not_dvd.mpr hc).symm.mul_left hcop,by omega⟩
  have bound :
      |wAvg (withBins bs (fun x => (Char2Chowla.Part1.signZ2 (a+l x):ℝ) *
        target P D 1 c (splitPairK U) 0 0 x))|^8 ≤
        leafBound (qK K) m P.natDegree + 7*((qK K:ℝ)^J)⁻¹ := by
    by_cases hfull : 2*P.natDegree ≤ m
    · have H := good_fibre_walsh hp 1 c (by simpa using hc) hdiv hsi hfull hJ bs
          (by simp [bs]) hbin (splitPairK U) 0 0 l a
      rw [leafBound,ite_eq_left hfull]
      rw [show bs.length=1 from rfl] at H
      norm_num only [Nat.pow_one,Nat.mul_one,show (2:ℝ)^3-1=7 by norm_num] at H
      exact H
    · rw [leafBound,ite_eq_right hfull]
      exact single_bin_incomplete hp 1 c (by simpa using hc) hdiv hsi hm (by omega) hJ bs
        rfl hbin (splitPairK U) 0 0 l a
  have he (x : degreeLT K m) : withBins bs (fun y => (Char2Chowla.Part1.signZ2 (a+l y):ℝ) *
      target P D 1 c (splitPairK U) 0 0 y) x = (Char2Chowla.Part1.signZ2 (a+l x):ℝ) *
      ∏ p ∈ irredSuppK (sqfreePartK D), (chiMultiPK D {0} p (splitPairK (U+c*x.1)):ℝ) := by
    rw [show bs=[rowBin m D P c U] by rfl]
    simp only [withBins,target_eq_raw]
    rw [←mul_assoc,rowBin_value]
    rw [← Finset.prod_erase_mul _ (fun p => (chiMultiPK D {0} p (splitPairK (U+c*x.1)):ℝ)) hmark]
    dsimp only [unmarked]
    ring
  rw [funext he] at bound
  exact bound


open Char2Chowla.Part27a2A Char2Chowla.Part27a2B Char2Chowla.Part27a3B Char2Chowla.Part27b2C
open SuperPolyChar2.Part41e

/-- Actual Möbius on a frozen residue fibre of an odd-degree polynomial row.
The affine Walsh weight is allowed to vary throughout this fibre. -/
theorem mobius_on_frozen_fibre {m J : ℕ} (D P U c : K[X]) (hmon : D.Monic) (hp : P.Monic)
    (hir : Irreducible P) (hmark : P ∈ irredSuppK (sqfreePartK D))
    (hdiv : P ∣ D) (hsi : ¬ P^2 ∣ D) (hc : ¬ P ∣ c) (hJ : J ≤ P.natDegree)
    (hm : P.natDegree ≤ m) (hfit : D.natDegree+J ≤ m+P.natDegree)
    (hfreeze : freezeMod (fun _ : Fin 1 => D) ∣ c)
    (height : ∀ x : degreeLT K m, (U+c*x.1).natDegree ≤ D.natDegree)
    (l : degreeLT K m →+ ZMod 2) (a : ZMod 2) :
    |wAvg (fun x : degreeLT K m => (Char2Chowla.Part1.signZ2 (a+l x):ℝ) *
      (muK ((U+c*x.1)^2 + X*D^2):ℝ))|^8 ≤
      leafBound (qK K) m P.natDegree + 7*((qK K:ℝ)^J)⁻¹ := by
  classical
  let family (_ : Fin 1) := D
  let C : ℝ := (oddInfSignK K D.natDegree * chiSingleHcanK D 0 (splitPairK U) : ℤ)
  let L (x : degreeLT K m) := (Char2Chowla.Part1.signZ2 (a+l x):ℝ) *
    ∏ p ∈ irredSuppK (sqfreePartK D), (chiMultiPK D {0} p (splitPairK (U+c*x.1)):ℝ)
  obtain ⟨s,hs⟩ := hfreeze
  have hd : 1 ≤ D.natDegree := (Irreducible.natDegree_pos hir).trans_le
    (Polynomial.natDegree_le_of_dvd hdiv hmon.ne_zero)
  have huv (x : degreeLT K m) : U+c*x.1 = U+freezeMod family*(s*x.1) := by
    dsimp only [family];rw [hs,mul_assoc]
  have point (x : degreeLT K m) : (Char2Chowla.Part1.signZ2 (a+l x):ℝ) *
      (muK ((U+c*x.1)^2 + X*D^2):ℝ) = C*L x := by
    have eq := odd_row_on_class family 0 U (s*x.1) hmon rfl hd (huv x ▸ height x)
    dsimp only [family] at eq
    rw [←huv x] at eq
    simp only [eq,Int.cast_mul,Int.cast_prod,L,C]
    ring
  have cap : |C| ≤ 1 := by
    dsimp only [C]
    exact_mod_cast (show |oddInfSignK K D.natDegree*chiSingleHcanK D 0 (splitPairK U)| ≤ 1 by
      rw [abs_mul,abs_oddInfSignK,one_mul];exact abs_chiSingleHcanK_le_one ..)
  have avg : wAvg (fun x => C*L x)=C*wAvg L := by rw [wAvg,wAvg,←Finset.mul_sum,mul_div_assoc]
  simp_rw [point]
  rw [avg,abs_mul,mul_pow]
  apply (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg C) cap (n:=8)) (pow_nonneg (abs_nonneg _) 8)).trans
  rw [one_mul]
  exact marked_row D P U c hmon hp hir hmark hdiv hsi hc hJ hm hfit l a

end SuperPolyChar2.Part48d4
