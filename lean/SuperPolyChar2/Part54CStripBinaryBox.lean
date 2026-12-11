import SuperPolyChar2.Part54CStripMonicBox

/-! # The binary shift X²+X has a single reduced residue class -/
namespace SuperPolyChar2.Part54CStripBinaryBox

open Polynomial

abbrev F := ZMod 2

noncomputable def shift : F[X] := X^2+X

theorem shift_factor : shift = (X:F[X])*(X+1) := by unfold shift; ring

theorem shift_monic : shift.Monic := by
  rw [shift_factor]
  exact monic_X.mul (by simpa only [map_one] using (monic_X_add_C (1:F)))

theorem shift_natDegree : shift.natDegree = 2 := by
  have hm : (X+1:F[X]).Monic := by simpa only [map_one] using (monic_X_add_C (1:F))
  rw [shift_factor, natDegree_mul X_ne_zero hm.ne_zero, natDegree_X]
  rw [show (X+1:F[X]) = X+C (1:F) by rw [map_one], natDegree_X_add_C]

private theorem shift_eval_zero : shift.eval 0 = 0 := by simp [shift]

private theorem shift_eval_one : shift.eval 1 = 0 := by
  rw [shift_factor, eval_mul, eval_add, eval_X, eval_one]
  decide

/-- The only unit residue modulo X(X+1) over F₂ is 1. -/
theorem coprime_shift_iff_mk (P : F[X]) :
    IsCoprime shift P ↔ AdjoinRoot.mk shift P = 1 := by
  constructor
  · rintro ⟨a,b,bez⟩
    have hp (x : F) (hx : shift.eval x = 0) : P.eval x = 1 := by
      have he := congrArg (eval x) bez
      simp only [eval_add,eval_mul,eval_one,hx,mul_zero,zero_add] at he
      have split : ∀ z : F, z=0 ∨ z=1 := by decide
      rcases split (P.eval x) with hz|ho
      · rw [hz,mul_zero] at he
        exact (zero_ne_one he).elim
      · exact ho
    have hzero : (X:F[X]) ∣ P-1 := by
      rw [← sub_zero (X:F[X]), ← C_0, dvd_iff_isRoot, IsRoot, eval_sub, eval_one,
        hp 0 shift_eval_zero, sub_self]
    have hone : (X+1:F[X]) ∣ P-1 := by
      have e : (X+1:F[X]) = X-C (1:F) := by simp only [map_one,sub_eq_add_neg,CharTwo.neg_eq]
      rw [e, dvd_iff_isRoot, IsRoot, eval_sub, eval_one, hp 1 shift_eval_one, sub_self]
    have cop : IsCoprime (X:F[X]) (X+1) := by
      refine ⟨-1,1,?_⟩
      ring
    have hd : shift ∣ P-1 := by rw [shift_factor]; exact cop.mul_dvd hzero hone
    have hz := (AdjoinRoot.mk_eq_zero (f:=shift)).mpr hd
    rwa [map_sub,map_one,sub_eq_zero] at hz
  · intro he
    have hz : AdjoinRoot.mk shift (P-1) = 0 := by rw [map_sub,map_one,he,sub_self]
    obtain ⟨t,ht⟩ := AdjoinRoot.mk_eq_zero.mp hz
    refine ⟨-t,1,?_⟩
    linear_combination ht

/-- Concrete degree-A binary box with the unique reduced inverse r. -/
noncomputable def binaryBoxEquiv {A : ℕ} {a r : F[X]} (ha : a.Monic)
    (hr : r.degree < (2:ℕ)) (hA : a.natDegree+2 ≤ A)
    (ar : AdjoinRoot.mk shift a * AdjoinRoot.mk shift r = 1) :
    {P : Char2Chowla.Part27a1.MonicDegK F A // a ∣ P.1 ∧ IsCoprime shift P.1} ≃
      Char2Chowla.Part27a1.MonicDegK F (A-a.natDegree-2) := by
  have hr' : r.degree < shift.natDegree := by rwa [shift_natDegree]
  have hA' : a.natDegree+shift.natDegree ≤ A := by rwa [shift_natDegree]
  let e := Part54CStripMonicBox.residueBoxEquiv ha shift_monic hr' hA'
    (IsUnit.of_mul_eq_one _ ar) ar
  have eqdeg := congrArg (fun d : ℕ => A-a.natDegree-d) shift_natDegree
  exact (show _ ≃ {P : Char2Chowla.Part27a1.MonicDegK F A //
      a ∣ P.1 ∧ AdjoinRoot.mk shift P.1 = 1} from
    { toFun := fun P => ⟨P.1,P.2.1,(coprime_shift_iff_mk _).mp P.2.2⟩
      invFun := fun P => ⟨P.1,P.2.1,(coprime_shift_iff_mk _).mpr P.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans (e.trans
        (Equiv.cast (congrArg (Char2Chowla.Part27a1.MonicDegK F) eqdeg)))


end SuperPolyChar2.Part54CStripBinaryBox

#print axioms SuperPolyChar2.Part54CStripBinaryBox.coprime_shift_iff_mk


#print axioms SuperPolyChar2.Part54CStripBinaryBox.binaryBoxEquiv
