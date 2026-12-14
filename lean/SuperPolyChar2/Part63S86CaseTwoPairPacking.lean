import SuperPolyChar2.Part63S86CaseTwoActualPack
import SuperPolyChar2.Part63MovingPrimePower

/-! Pack, then sum the true two-polynomial Fourier weight. Keeping the
indicator and both upper weights inside the finite average preserves
coupling at the shared primes. -/

namespace SuperPolyChar2.Part63.S86CaseTwo

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part52LocalDensity SuperPolyChar2.Part46h1
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

def tags (K : Type*) [Field K] [Fintype K] (n z : ℕ) : Finset (Finset K[X]) :=
  (primeBand K (z+1) n).powerset.filter (fun T => (∑ P∈T,P.natDegree)≤n/100)

def tagPoly (T : Finset K[X]) : K[X] := ∏ P∈T,P

def prunedLocal (h : K[X]) (L R : Finset K[X]) (f y : K[X]→ℝ)
    (D M F : K[X]) : ℝ :=
  ∏ P∈(L∪R).filter (fun P => ¬P∣D*M),
    (1-mergedHit h (leftBad h L f) (rightBad h R y) F P)

omit [CharP K 2] in
theorem tagMembers {n z : ℕ} {T : Finset K[X]} (hT : T ∈ tags K n z) :
    ∀ P∈T, P.Monic ∧ Irreducible P := by
  intro P hp
  obtain ⟨d,_,hP⟩ := mem_biUnion.mp ((mem_powerset.mp (mem_filter.mp hT).1) hp)
  have H := mem_monicIrredFinsetK_iff.mp hP
  exact ⟨H.1,H.2.1⟩

omit [CharP K 2] in
theorem tagPoly_monic {n z : ℕ} {T : Finset K[X]} (hT : T ∈ tags K n z) :
    (tagPoly T).Monic := monic_prod_of_monic _ _ (fun P hp => (tagMembers hT P hp).1)

omit [CharP K 2] in
theorem tagPoly_degree {n z : ℕ} {T : Finset K[X]} (hT : T ∈ tags K n z) :
    (tagPoly T).natDegree = ∑ P∈T,P.natDegree := by
  unfold tagPoly
  simpa only [id_eq] using natDegree_prod_of_monic T id (fun P hp => (tagMembers hT P hp).1)

omit [CharP K 2] in
theorem tagPoly_support {n z : ℕ} {T : Finset K[X]} (hT : T ∈ tags K n z) :
    irredSuppK (tagPoly T) = T := irredSuppK_prod_monic_primes _ (fun P hp =>
      ⟨(tagMembers hT P hp).1,(tagMembers hT P hp).2.prime⟩)

private theorem pack_tags {F : K[X]} (fm : F.Monic) (z : ℕ) (u : K[X]→ℝ)
    {B : ℝ} (hB : 1≤B) (u0 : ∀ P,0≤u P) (uB : ∀ P,u P≤B) :
    ∃ T∈tags K F.natDegree z, tagPoly T∣F ∧
      (∏ P∈irredSuppK F,u P) ≤
        B^(qK K+99)*(B^202)^T.card*(∏ P∈primeBand K 2 z,divFactor u F P) := by
  obtain ⟨T,hTs,hTf,hTdeg,he⟩ := actual_pack_factor fm z u hB u0 uB
  refine ⟨T,mem_filter.mpr ⟨mem_powerset.mpr hTs,?_⟩,hTf,he⟩
  have H (P : K[X]) (hp : P∈T) : P.Monic := by
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp (hTs hp)
    exact (mem_monicIrredFinsetK_iff.mp hd).1
  have e := natDegree_prod_of_monic T id H
  simp only [id_eq] at e
  rwa [←e]

omit [Fintype K] [CharP K 2] in
theorem prunedLocal_nonneg (h : K[X]) (L R : Finset K[X]) (f y : K[X]→ℝ)
    (f0 : ∀ P,0≤f P) (f1 : ∀ P,f P≤1) (y0 : ∀ P,0≤y P) (y1 : ∀ P,y P≤1)
    (D M F : K[X]) : 0 ≤ prunedLocal h L R f y D M F := by
  apply prod_nonneg
  intro P _
  exact sub_nonneg.mpr (mergedHit_le_one (bad_left_unit L f0 f1 P).2
    (bad_right_unit R y0 y1 P).2 (fun ph => by simp [rightBad,ph]))

omit [CharP K 2] in
private theorem primeBand_prime {L R : ℕ} {P : K[X]} (hp : P∈primeBand K L R) : Prime P := by
  obtain ⟨d,_,hd⟩ := mem_biUnion.mp hp
  exact (mem_monicIrredFinsetK_iff.mp hd).2.1.prime

/-- Complete finite positive envelope on the actual F,F+h layer. The
coefficients are squares of no arbitrary functions: each tag weight is
`(B^202)^ω(D)` on a canonical squarefree short modulus. -/
theorem actual_pair_packing {n : ℕ} {h : K[X]} (hh : h.degree<n)
    (zF zY : ℕ) (f y : K[X]→ℝ) {B C : ℝ} (hB : 1≤B) (hC : 1≤C)
    (f0 : ∀ P,0≤f P) (fB : ∀ P,f P≤B) (y0 : ∀ P,0≤y P) (yC : ∀ P,y P≤C)
    (f1 : ∀ P∈primeBand K 2 zF,f P≤1) (y1 : ∀ P∈primeBand K 2 zY,y P≤1) :
    let L := primeBand K 2 zF
    let R := primeBand K 2 zY
    let f' := fun P => min 1 (f P)
    let y' := fun P => min 1 (y P)
    (∑ F : MonicDegK K n, if IsCoprime h F.val then
      (∏ P∈irredSuppK F.val,f P)*(∏ P∈irredSuppK (F.val+h),y P) else 0) ≤
      (B^(qK K+99)*C^(qK K+99)) *
        ∑ T ∈ tags K n zF, ∑ U ∈ tags K n zY,
          if IsCoprime (tagPoly T) (tagPoly U) then
            ((B^202)^T.card*(C^202)^U.card) *
              ∑ F ∈ compactCRTLayer n (tagPoly T) (tagPoly U) h,
                prunedLocal h L R f' y' (tagPoly T) (tagPoly U) F.val
          else 0 := by
  intro L R f' y'
  let Const := B^(qK K+99)*C^(qK K+99)
  let box (T U : Finset K[X]) (F : MonicDegK K n) :=
    if IsCoprime (tagPoly T) (tagPoly U) ∧ F∈compactCRTLayer n (tagPoly T) (tagPoly U) h then
      ((B^202)^T.card*(C^202)^U.card) * prunedLocal h L R f' y' (tagPoly T) (tagPoly U) F.val
    else 0
  have B0 : 0≤B := by linarith only [hB]
  have C0 : 0≤C := by linarith only [hC]
  have fn (P : K[X]) : 0≤f' P := le_min (by norm_num) (f0 P)
  have yn (P : K[X]) : 0≤y' P := le_min (by norm_num) (y0 P)
  have fU (P : K[X]) : f' P≤1 := min_le_left _ _
  have yU (P : K[X]) : y' P≤1 := min_le_left _ _
  have box0 (T U : Finset K[X]) (F : MonicDegK K n) : 0 ≤ box T U F := by
    unfold box
    split
    · exact mul_nonneg (by positivity) (prunedLocal_nonneg h L R f' y' fn fU yn yU _ _ _)
    · exact le_rfl
  have lowF (F : K[X]) : (∏ P∈L,divFactor f F P)=(∏ P∈L,divFactor f' F P) := by
    apply prod_congr rfl
    intro P hp
    unfold divFactor
    rw [show f' P=f P from min_eq_right (f1 P hp)]
  have lowY (F : K[X]) : (∏ P∈R,divFactor y F P)=(∏ P∈R,divFactor y' F P) := by
    apply prod_congr rfl
    intro P hp
    unfold divFactor
    rw [show y' P=y P from min_eq_right (y1 P hp)]
  have term (F : MonicDegK K n) :
      (if IsCoprime h F.val then
        (∏ P∈irredSuppK F.val,f P)*(∏ P∈irredSuppK (F.val+h),y P) else 0) ≤
      Const*∑ T ∈ tags K n zF, ∑ U ∈ tags K n zY, box T U F := by
    by_cases fg : IsCoprime h F.val
    · rw [ite_eq_left fg]
      obtain ⟨T,hm,hT,HT⟩ := pack_tags F.prop.1 zF f hB f0 fB
      have mf := Part63.MovingPrimePower.shift_mem hh (mem_monic_layer.mpr F.prop)
      obtain ⟨U,um,hU,HU⟩ := pack_tags (mem_monic_layer.mp mf).1 zY y hC y0 yC
      rw [F.prop.2] at hm
      rw [(mem_monic_layer.mp mf).2] at um
      have cop := pack_coprime fg hT hU
      have mem : F ∈ compactCRTLayer n (tagPoly T) (tagPoly U) h :=
        mem_compactCRTLayer.mpr ⟨hT,hU⟩
      have loc := actual_low_factor_le (D:=tagPoly T) (M:=tagPoly U) (L:=L) (R:=R) fg
        (fun P hp => (mem_union.mp hp).elim primeBand_prime primeBand_prime) f' y' fn fU yn yU
      rw [←lowF,←lowY] at loc
      have positive : 0≤∏ P∈irredSuppK (F.val+h),y P := prod_nonneg fun P _ => y0 P
      have HT0 : 0≤B^(qK K+99)*(B^202)^T.card*(∏ P∈L,divFactor f F.val P) :=
        mul_nonneg (by positivity) (prod_nonneg fun P _ => by unfold divFactor; split_ifs <;> simp [f0 P])
      calc
        _ ≤ (B^(qK K+99)*(B^202)^T.card*(∏ P∈L,divFactor f F.val P))*
            (C^(qK K+99)*(C^202)^U.card*(∏ P∈R,divFactor y (F.val+h) P)) :=
          mul_le_mul HT HU positive HT0
        _ = Const*(((B^202)^T.card*(C^202)^U.card)*
            ((∏ P∈L,divFactor f F.val P)*(∏ P∈R,divFactor y (F.val+h) P))) := by unfold Const; ring
        _ ≤ Const*box T U F := by
          rw [show box T U F = _ from ite_eq_left ⟨cop,mem⟩]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left loc (by positivity)) (by unfold Const; positivity)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by unfold Const; positivity)
          apply (single_le_sum (fun V _ => box0 T V F) um).trans
          exact single_le_sum (fun V _ => sum_nonneg (fun W _ => box0 V W F)) hm
    · rw [ite_eq_right fg]
      exact mul_nonneg (by unfold Const; positivity) (sum_nonneg (fun T _ => sum_nonneg (fun U _ => box0 T U F)))
  apply (sum_le_sum (fun F _ => term F)).trans_eq
  rw [←mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro T _
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  by_cases cop : IsCoprime (tagPoly T) (tagPoly U)
  · rw [ite_eq_left cop]
    unfold box
    simp only [cop,true_and,←sum_filter,←mul_sum,filter_mem_eq_inter,univ_inter]
  · simp [box,cop]

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.actual_pair_packing
