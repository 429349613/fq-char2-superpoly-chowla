import SuperPolyChar2.Part41n2DilatedFibre

/-!
# Compact long-axis signs: many marks on each of two rows

The single-mark bound would require each large conductor to fit after
only one mark has been removed. Here every selected factor gets its own
bin except the target. Each row contributes one further residual bin.
There is no disjointness assumption between the two lists of primes.
-/

namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b2A
open Part41a Part41f Part39a
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J m H : ℕ}

/-- Only the simple local factors not selected as witnesses. -/
def compactAxisRest (D : K[X]) (P : Fin J → K[X]) : Finset K[X] :=
  irredSuppK (sqfreePartK D) \ univ.image P

omit [Fintype K] [CharP K 2] in
theorem compact_axis_rest_degree {D : K[X]} {P : Fin J → K[X]}
    (j₀ : Fin J) (hD : D.Monic) (hinj : Function.Injective P)
    (hP : ∀ j, P j ∈ irredSuppK (sqfreePartK D)) :
    (∏ p ∈ compactAxisRest D P, p).natDegree + (∑ j, (P j).natDegree) ≤ D.natDegree := by
  have hsub : univ.image P ⊆ irredSuppK (sqfreePartK D) := by
    intro p hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    exact hP j
  have hb := Part41d.row_bin_budget (sqfreePartK_monic D).ne_zero (hP j₀)
  rw [sum_erase_add _ _ (hP j₀),←sum_sdiff hsub,sum_image hinj.injOn] at hb
  have hm (p) (hp : p ∈ compactAxisRest D P) :=
    monic_of_mem_irredSuppK (mem_sdiff.mp hp).1
  rw [Polynomial.natDegree_prod_of_monic _ _ hm]
  exact hb.trans (natDegree_le_of_dvd
    (show sqfreePartK D ∣ D from ⟨_,monic_eq_sqfreePartK_mul_sqfullPartK hD⟩) hD.ne_zero)

private def compactRestEntry (D : K[X]) (P : Fin J → K[X]) (c U : K[X])
    (i : ↥(compactAxisRest D P)) : PrimeFactor K :=
  ⟨i.1,D,{0},c,U,irreducible_of_mem_irredSuppK (mem_sdiff.mp i.2).1⟩

private def compactRestBin (m : ℕ) (D : K[X]) (P : Fin J → K[X]) (c U : K[X]) :
    Bin (degreeLT K m) :=
  polynomialBin m (∏ p ∈ compactAxisRest D P, p) univ (compactRestEntry D P c U)
    (fun i _ => dvd_prod_of_mem id i.2)

private theorem compact_rest_bin_value (D : K[X]) (P : Fin J → K[X]) (c U : K[X])
    (x : degreeLT K m) :
    (compactRestBin m D P c U).mask x * (compactRestBin m D P c U).phase x =
    ∏ p ∈ compactAxisRest D P, (chiMultiPK D {0} p (splitPairK (U+c*x.1)) : ℝ) := by
  unfold compactRestBin
  rw [polynomialBin_factorization]
  exact (Finset.prod_subtype (compactAxisRest D P) (fun _ => Iff.rfl)
    (fun p : K[X] => (chiMultiPK D {0} p (splitPairK (U+c*x.1)) : ℝ))).symm

private def compactSingleBin (m : ℕ) (D P c U : K[X]) (hP : Irreducible P) :
    Bin (degreeLT K m) :=
  polynomialBin m P (univ : Finset Unit) (fun _ => ⟨P,D,{0},c,U,hP⟩) (fun _ _ => dvd_rfl)

private theorem compact_single_bin_value (D P c U : K[X]) (hP : Irreducible P)
    (x : degreeLT K m) :
    (compactSingleBin m D P c U hP).mask x * (compactSingleBin m D P c U hP).phase x =
      (chiMultiPK D {0} P (splitPairK (U+c*x.1)) : ℝ) := by
  unfold compactSingleBin
  rw [polynomialBin_factorization]
  simp only [Fintype.prod_unique]
  rfl

variable (j₀ : Fin J) (D U c : Fin 2 → K[X]) (P : Fin 2 → Fin J → K[X])
    (hir : ∀ i j, Irreducible (P i j))

private def compactMultiBins (m : ℕ) : List (Bin (degreeLT K m)) :=
  (List.finRange 2).map (fun i => compactRestBin m (D i) (P i) (c i) (U i)) ++
    ((univ : Finset (Fin 2 × Fin J)).erase (0,j₀)).toList.map
      (fun z => compactSingleBin m (D z.1) (P z.1 z.2) (c z.1) (U z.1) (hir z.1 z.2))

private theorem compact_bins_length (m : ℕ) :
    (compactMultiBins j₀ D U c P hir m).length = 2*J+1 := by
  have hj := j₀.isLt
  simp only [compactMultiBins,List.length_append,List.length_map,List.length_finRange,
    Finset.length_toList,Finset.card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_prod,Fintype.card_fin]
  omega

private theorem compact_with_bins {G : Type*} [AddCommGroup G]
    (bs : List (Bin G)) (f : G → ℝ) (x : G) :
    withBins bs f x = (bs.map (fun b => b.mask x*b.phase x)).prod * f x := by
  induction bs with
  | nil => simp [withBins]
  | cons b bs ih => simp only [withBins,List.map_cons,List.prod_cons,ih]; ring

private theorem compact_target_raw {p A : K[X]} (v w : K[X]) (x : degreeLT K m) :
    target p A 1 v (splitPairK w) 0 0 x =
      (chiMultiPK A {0} p (splitPairK (w+v*x.1)) : ℝ) := by
  unfold target Part32b.chiMultiPK_genLam
  congr 2
  apply frobNormMapK_injective
  rw [Part32b.frobNormMapK_genLamAffineK,frobNormMapK_splitPairK,frobNormMapK_splitPairK,
    frobNormMapK_splitPairK]
  ring

private theorem compact_bins_value (hinj : ∀ i, Function.Injective (P i))
    (hmark : ∀ i j, P i j ∈ irredSuppK (sqfreePartK (D i)))
    (x : degreeLT K m) :
    withBins (compactMultiBins j₀ D U c P hir m)
      (target (P 0 j₀) (D 0) 1 (c 0) (splitPairK (U 0)) 0 0) x =
      ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)),
        (chiMultiPK (D i) {0} p (splitPairK (U i+c i*x.1)) : ℝ) := by
  let g (i : Fin 2) (p : K[X]) := (chiMultiPK (D i) {0} p (splitPairK (U i+c i*x.1)):ℝ)
  rw [compact_with_bins,compact_target_raw]
  simp only [compactMultiBins,List.map_append,List.map_map,List.prod_append,Function.comp_def,
    compact_rest_bin_value,compact_single_bin_value,← Fin.prod_univ_def,Finset.prod_map_toList]
  change ((∏ i, ∏ p ∈ compactAxisRest (D i) (P i),g i p) *
    (∏ z ∈ (univ : Finset (Fin 2 × Fin J)).erase (0,j₀),g z.1 (P z.1 z.2))) *
    g 0 (P 0 j₀) = _
  rw [mul_assoc,prod_erase_mul _ (fun z => g z.1 (P z.1 z.2)) (mem_univ (0,j₀)),
    Fintype.prod_prod_type,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hsub : univ.image (P i) ⊆ irredSuppK (sqfreePartK (D i)) := by
    intro p hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    exact hmark i j
  have h := prod_sdiff (f:=g i) hsub
  rw [prod_image (hinj i).injOn] at h
  exact h

private theorem compact_bins_fit (hD : ∀ i, (D i).Monic)
    (hinj : ∀ i, Function.Injective (P i))
    (hmark : ∀ i j, P i j ∈ irredSuppK (sqfreePartK (D i)))
    (hiso : ¬ P 0 j₀ ∣ D 1) (hc : ¬ P 0 j₀ ∣ c 0)
    (hrow : ∀ i, (D i).natDegree+H ≤ m+∑ j, (P i j).natDegree)
    (hshort : ∀ i j, (P i j).natDegree+H ≤ m)
    (b : Bin (degreeLT K m)) (hb : b ∈ compactMultiBins j₀ D U c P hir m) :
    ∃ B : K[X], b.subgroup = binSubgroup m B ∧ B ≠ 0 ∧
      IsCoprime ((1*c 0)*B) (P 0 j₀) ∧ H ≤ m-B.natDegree := by
  have hPm (i j) := monic_of_mem_irredSuppK (hmark i j)
  have hunit := ((hir 0 j₀).coprime_iff_not_dvd.mpr hc).symm
  have hdvd (i) (p : K[X]) (hp : p ∈ irredSuppK (sqfreePartK (D i))) : p ∣ D i :=
    (((mem_irredSuppK_iff (sqfreePartK_monic (D i)).ne_zero).mp hp).2.2).trans
      ⟨_,monic_eq_sqfreePartK_mul_sqfullPartK (hD i)⟩
  have hcp (i) (p : K[X]) (hp : p ∈ irredSuppK (sqfreePartK (D i)))
      (hne : i = 0 → p ≠ P 0 j₀) : IsCoprime p (P 0 j₀) := by
    apply (irreducible_of_mem_irredSuppK hp).coprime_iff_not_dvd.mpr
    intro hx
    have he := monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hp) (hPm 0 j₀)
      (irreducible_of_mem_irredSuppK hp).prime (hir 0 j₀).prime hx
    by_cases hi : i = 0
    · exact hne hi he
    · have hi' : i = 1 := by omega
      exact hiso (by rw [← hi',← he]; exact hdvd i p hp)
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    let B := ∏ p ∈ compactAxisRest (D i) (P i), p
    have hBm : B.Monic := Polynomial.monic_prod_of_monic _ _
      (fun p hp => monic_of_mem_irredSuppK (mem_sdiff.mp hp).1)
    have hco : IsCoprime B (P 0 j₀) := by
      apply IsCoprime.prod_left
      intro p hp
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
      apply hcp i p h₁
      rintro rfl he
      exact h₂ (mem_image.mpr ⟨j₀,mem_univ _,he.symm⟩)
    refine ⟨B,rfl,hBm.ne_zero,by simpa using hunit.mul_left hco,?_⟩
    have hb' := compact_axis_rest_degree j₀ (hD i) (hinj i) (hmark i)
    have hr := hrow i
    unfold B
    omega
  · obtain ⟨⟨i,j⟩,hij,rfl⟩ := List.mem_map.mp h
    have hne : (i,j) ≠ (0,j₀) := ne_of_mem_erase (Finset.mem_toList.mp hij)
    have hco := hcp i (P i j) (hmark i j) (by
      rintro rfl he
      exact hne (Prod.ext rfl (hinj 0 he)))
    refine ⟨P i j,rfl,(hPm i j).ne_zero,by simpa using hunit.mul_left hco,?_⟩
    have := hshort i j
    omega

include hir in
/-- Two actual simple-sign rows with J marked factors **per row**.
The only common-prime exclusion is the distinguished marker in the other
row. The residual budget removes all J degrees, not a single one. -/
theorem compact_axis_multi_walsh (hD : ∀ i, (D i).Monic)
    (hinj : ∀ i, Function.Injective (P i))
    (hmark : ∀ i j, P i j ∈ irredSuppK (sqfreePartK (D i)))
    (hiso : ¬ P 0 j₀ ∣ D 1) (hdiv : P 0 j₀ ∣ D 0) (hsimple : ¬(P 0 j₀)^2 ∣ D 0)
    (hc : ¬ P 0 j₀ ∣ c 0)
    (hrow : ∀ i, (D i).natDegree+H ≤ m+∑ j, (P i j).natDegree)
    (hshort : ∀ i j, (P i j).natDegree+H ≤ m)
    (hH : H ≤ (P 0 j₀).natDegree) (hbox : 2*(P 0 j₀).natDegree ≤ m) :
    |wAvg (fun x : degreeLT K m => ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (D i)),
      (chiMultiPK (D i) {0} p (splitPairK (U i+c i*x.1)):ℝ))|^(8^(2*J+1)) ≤
      2/Real.sqrt ((qK K:ℝ)^(P 0 j₀).natDegree) +
        ((2:ℝ)^(3*(2*J+1))-1)*((qK K:ℝ)^H)⁻¹ := by
  let Q := P 0 j₀
  let _ : Fact (Irreducible Q) := ⟨hir 0 j₀⟩
  let _ : CharP (AdjoinRoot Q) 2 := charPAdjoinRootK Q
  let _ : Fintype (AdjoinRoot Q) := fintypeAdjoinRootK Q
  let _ : Module (ZMod 2) (AdjoinRoot Q) := AddCommGroup.zmodModule
    (fun x => by rw [two_nsmul,CharTwo.add_self_eq_zero])
  let bs := compactMultiBins j₀ D U c P hir m
  have hlen : bs.length = 2*J+1 := compact_bins_length j₀ D U c P hir m
  have hn : bs ≠ [] := by intro hz; rw [hz] at hlen; simp at hlen
  have hPm := monic_of_mem_irredSuppK (hmark 0 j₀)
  have ht := good_fibre_walsh (P:=Q) (D:=D 0) hPm 1 (c 0) (by simpa using hc)
    hdiv hsimple hbox hH bs hn
    (compact_bins_fit j₀ D U c P hir hD hinj hmark hiso hc hrow hshort)
    (splitPairK (U 0)) 0 0 0 0
  rw [hlen] at ht
  simp only [AddMonoidHom.zero_apply,add_zero,Char2Chowla.Part1.signZ2_zero,
    Int.cast_one,one_mul] at ht
  have he := funext (compact_bins_value (m:=m) j₀ D U c P hir hinj hmark)
  unfold bs Q at ht
  rw [he] at ht
  exact ht

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.compact_axis_rest_degree
#print axioms SuperPolyChar2.Part63.compact_rest_bin_value
#print axioms SuperPolyChar2.Part63.compact_single_bin_value
#print axioms SuperPolyChar2.Part63.compact_bins_length
#print axioms SuperPolyChar2.Part63.compact_with_bins
#print axioms SuperPolyChar2.Part63.compact_target_raw
#print axioms SuperPolyChar2.Part63.compact_bins_value
#print axioms SuperPolyChar2.Part63.compact_bins_fit
#print axioms SuperPolyChar2.Part63.compact_axis_multi_walsh
