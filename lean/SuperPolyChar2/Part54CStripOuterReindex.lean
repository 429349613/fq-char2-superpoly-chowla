import SuperPolyChar2.Part54CStripBinaryBox
import SuperPolyChar2.Part54CStripBoxes
import SuperPolyChar2.Part54CMixedCompletion

/-! # Actual strip row: exact affine hyperbola reindexing -/
namespace SuperPolyChar2.Part54CStripOuterReindex

open Polynomial Finset Char2Chowla.Part27a1 Part54CStripBinaryBox
open scoped Classical BigOperators

attribute [local instance] fintypeMonicDegK

private theorem cast_monic_val {A B : ℕ} (e : A = B) (x : MonicDegK F B) :
    ((Equiv.cast (congrArg (MonicDegK F) e)).symm x).1 = x.1 := by
  cases e
  rfl

theorem binary_inv_val {A : ℕ} {a r : F[X]} (ha : a.Monic)
    (hr : r.degree < (2:ℕ)) (hA : a.natDegree+2 ≤ A)
    (ar : AdjoinRoot.mk shift a * AdjoinRoot.mk shift r = 1)
    (x : MonicDegK F (A-a.natDegree-2)) :
    ((binaryBoxEquiv ha hr hA ar).symm x).1.1 = a*(r+shift*x.1) := by
  have hr' : r.degree < shift.natDegree := by rwa [shift_natDegree]
  have hA' : a.natDegree+shift.natDegree ≤ A := by rwa [shift_natDegree]
  let eqdeg := congrArg (fun d : ℕ => A-a.natDegree-d) shift_natDegree
  let y := (Equiv.cast (congrArg (MonicDegK F) eqdeg)).symm x
  change ((Part54CStripMonicBox.residueBoxEquiv ha shift_monic hr' hA'
    (IsUnit.of_mul_eq_one _ ar) ar).symm y).1.1 = _
  rw [Part54CStripMonicBox.residueBoxEquiv_inv_val, show y.1 = x.1 from cast_monic_val eqdeg x]

/-- For a compatible auxiliary target t, the original shifted product
condition is exactly the completed modular hyperbola condition. -/
theorem row_dvd_iff {a b c t x y : F[X]}
    (co : IsCoprime (a*b) c)
    (ht : AdjoinRoot.mk c (a*b) * AdjoinRoot.mk c t = -AdjoinRoot.mk c shift) :
    c ∣ (a*x)*(b*y)+shift ↔ c ∣ x*y-t := by
  have u := (Part46l5.unit_mk_iff c (a*b)).mpr co
  rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.mk_eq_zero, map_sub, sub_eq_zero]
  have div_eq : (a*x)*(b*y) = (a*b)*(x*y) := by ring
  rw [div_eq, map_add, map_mul, ← eq_neg_iff_add_eq_zero, ← ht]
  exact ⟨u.mul_left_cancel, congrArg _⟩

theorem rowCount_eq_hyperbola {n A : ℕ} {a b c r s t : F[X]}
    (am : a.Monic) (bm : b.Monic)
    (hr : r.degree < (2:ℕ)) (hs : s.degree < (2:ℕ))
    (ha : a.natDegree+2 ≤ A) (hb : b.natDegree+2 ≤ n-A)
    (ar : AdjoinRoot.mk shift a * AdjoinRoot.mk shift r = 1)
    (bs : AdjoinRoot.mk shift b * AdjoinRoot.mk shift s = 1)
    (co : IsCoprime (a*b) c)
    (ht : AdjoinRoot.mk c (a*b) * AdjoinRoot.mk c t = -AdjoinRoot.mk c shift) :
    Part54CStripBoxes.rowCount shift n A (a,b,c) =
      (Part54CMixedCompletion.hyperbolaCount
        (A-a.natDegree-2) (n-A-b.natDegree-2) shift r shift s c t : ℝ) := by
  let U := MonicDegK F (A-a.natDegree-2)
  let V := MonicDegK F (n-A-b.natDegree-2)
  let S := Part54CStripBoxes.unitMonics shift A ×ˢ Part54CStripBoxes.unitMonics shift (n-A)
  let p : F[X] × F[X] → Prop := fun z => a∣z.1 ∧ b∣z.2 ∧ c∣z.1*z.2+shift
  let q : U × V → Prop := fun z => c∣(shift*z.1.1+r)*(shift*z.2.1+s)-t
  let e := binaryBoxEquiv am hr ha ar
  let f := binaryBoxEquiv bm hs hb bs
  have inv₁ (x : U) : (e.symm x).1.1 = a*(shift*x.1+r) := by
    rw [binary_inv_val am hr ha ar, add_comm r]
  have inv₂ (x : V) : (f.symm x).1.1 = b*(shift*x.1+s) := by
    rw [binary_inv_val bm hs hb bs, add_comm s]
  let L := S.filter p
  let R := (univ : Finset (U × V)).filter q
  have LF (z : L) : z.1 ∈ S ∧ p z.1 := mem_filter.mp z.2
  have RF (z : R) : q z.1 := (mem_filter.mp z.2).2
  let eL (z : L) : {P : MonicDegK F A // a∣P.1 ∧ IsCoprime shift P.1} :=
    let h := Part54CStripBoxes.mem_unitMonics.mp (mem_product.mp (LF z).1).1
    ⟨⟨z.1.1,h.1,h.2.1⟩,(LF z).2.1,h.2.2⟩
  let fL (z : L) : {P : MonicDegK F (n-A) // b∣P.1 ∧ IsCoprime shift P.1} :=
    let h := Part54CStripBoxes.mem_unitMonics.mp (mem_product.mp (LF z).1).2
    ⟨⟨z.1.2,h.1,h.2.1⟩,(LF z).2.2.1,h.2.2⟩
  have hp (z : L) : q (e (eL z),f (fL z)) := by
    have he := inv₁ (e (eL z))
    have hf := inv₂ (f (fL z))
    rw [e.symm_apply_apply] at he
    rw [f.symm_apply_apply] at hf
    change z.1.1 = _ at he
    change z.1.2 = _ at hf
    have hz := (LF z).2.2.2
    change c∣z.1.1*z.1.2+shift at hz
    rw [he,hf] at hz
    exact (row_dvd_iff co ht).mp hz
  let lift (z : R) : L := by
    let x := e.symm z.1.1
    let y := f.symm z.1.2
    refine ⟨(x.1.1,y.1.1),mem_filter.mpr ⟨mem_product.mpr
      ⟨Part54CStripBoxes.mem_unitMonics.mpr ⟨x.1.2.1,x.1.2.2,x.2.2⟩,
       Part54CStripBoxes.mem_unitMonics.mpr ⟨y.1.2.1,y.1.2.2,y.2.2⟩⟩,x.2.1,y.2.1,?_⟩⟩
    change c ∣ (e.symm z.1.1).1.1 * (f.symm z.1.2).1.1 + shift
    rw [inv₁,inv₂]
    exact (row_dvd_iff co ht).mpr (RF z)
  let E : L ≃ R :=
    { toFun := fun z => ⟨(e (eL z),f (fL z)), mem_filter.mpr ⟨mem_univ _,hp z⟩⟩
      invFun := lift
      left_inv := fun z => Subtype.ext (Prod.ext
        (congrArg (fun x => x.1.1) (e.symm_apply_apply (eL z)))
        (congrArg (fun x => x.1.1) (f.symm_apply_apply (fL z))))
      right_inv := fun z => Subtype.ext (Prod.ext
        (e.apply_symm_apply z.1.1) (f.apply_symm_apply z.1.2)) }
  have hcard : L.card = R.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr E
  have lhs : Part54CStripBoxes.rowCount shift n A (a,b,c) = L.card := by
    unfold Part54CStripBoxes.rowCount
    change (∑ z∈S, (if a∣z.1 then (1:ℝ) else 0) * (if b∣z.2 then 1 else 0) *
      (if c∣z.1*z.2+shift then 1 else 0)) = _
    calc
      _ = ∑ z∈S, if p z then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro z _
        by_cases ha : a∣z.1 <;> by_cases hb : b∣z.2 <;>
          by_cases hc : c∣z.1*z.2+shift <;> simp [p,ha,hb,hc]
      _ = L.card := by rw [← sum_filter]; simp [L]
  have sumOne {T : Type} (S : Finset T) : (∑ _x∈S, (1:ℕ)) = S.card := by simp
  have rhs : R.card = Part54CMixedCompletion.hyperbolaCount
      (A-a.natDegree-2) (n-A-b.natDegree-2) shift r shift s c t := by
    unfold R Part54CMixedCompletion.hyperbolaCount Part54CMixedCompletion.rowCount
    rw [← sumOne ((univ : Finset (U × V)).filter q), sum_filter, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    rw [← sumOne ((univ : Finset V).filter (fun y => q (x,y))), sum_filter]
  rw [lhs,hcard,rhs]

/-- Existence and uniqueness of the canonical auxiliary target -h/(ab). -/
theorem compatible_target {a b c : F[X]} (cm : c.Monic) (co : IsCoprime (a*b) c) :
    ∃! t : F[X], t.degree < c.natDegree ∧
      AdjoinRoot.mk c (a*b) * AdjoinRoot.mk c t = -AdjoinRoot.mk c shift := by
  obtain ⟨v,⟨_,hv⟩,_⟩ := Part54CStripMonicBox.inverse_residue cm co
  let z := -(v*shift)
  have hz : AdjoinRoot.mk c (a*b) * AdjoinRoot.mk c z = -AdjoinRoot.mk c shift := by
    simp only [z,map_neg,map_mul (AdjoinRoot.mk c) v shift,mul_neg,← mul_assoc,hv,one_mul]
  have rem : AdjoinRoot.mk c (z %ₘ c) = AdjoinRoot.mk c z := by
    have he := congrArg (AdjoinRoot.mk c) (modByMonic_add_div z c)
    simpa only [map_add,map_mul,AdjoinRoot.mk_self,zero_mul,add_zero] using he
  refine ⟨z %ₘ c, ⟨?_, rem ▸ hz⟩, ?_⟩
  · rw [← degree_eq_natDegree cm.ne_zero]
    exact degree_modByMonic_lt _ cm
  · rintro t ⟨hd,ht⟩
    have au := (Part46l5.unit_mk_iff c (a*b)).mpr co
    have eq := au.mul_left_cancel (ht.trans hz.symm)
    have hzero : AdjoinRoot.mk c (t-z) = 0 := by rw [map_sub,eq,sub_self]
    have H := (modByMonic_eq_zero_iff_dvd cm).mpr (AdjoinRoot.mk_eq_zero.mp hzero)
    have hself := (modByMonic_eq_self_iff cm).mpr
      (hd.trans_eq (degree_eq_natDegree cm.ne_zero).symm)
    rwa [sub_modByMonic,hself,sub_eq_zero] at H


end SuperPolyChar2.Part54CStripOuterReindex

#print axioms SuperPolyChar2.Part54CStripOuterReindex.rowCount_eq_hyperbola




#print axioms SuperPolyChar2.Part54CStripOuterReindex.compatible_target
