import SuperPolyChar2.Part51BoundaryTransfer

/-! # Part54C strip: exact monic divisor-and-residue boxes -/
namespace SuperPolyChar2.Part54CStripMonicBox

open Polynomial Char2Chowla.Part27a1 SuperPolyChar2.Part51BoundaryTransfer

variable {K : Type*} [Field K]

/-- A precise residue-quotient box. It fixes the residue of the quotient
P/a; when a is a unit modulo h this is equivalent to fixing that of P. -/
def Box (K : Type*) [Field K] (A : ℕ) (a h r : K[X]) :=
  {P : MonicDegK K A // a ∣ P.1 ∧ (P.1 /ₘ a) %ₘ h = r}

private theorem quotient_monic {a P : K[X]} (ha : a.Monic) (hP : P.Monic)
    (hle : a.natDegree ≤ P.natDegree) : (P /ₘ a).Monic := by
  have eq := leadingCoeff_divByMonic_of_monic (p:=P) ha (by
    rw [degree_eq_natDegree ha.ne_zero, degree_eq_natDegree hP.ne_zero]
    exact_mod_cast hle)
  simpa [Monic,hP.leadingCoeff] using eq

/-- Explicit bijection; reconstruction is P=a*(r+h*U). -/
noncomputable def boxEquiv {A : ℕ} {a h r : K[X]} (ha : a.Monic) (hh : h.Monic)
    (hr : r.degree < h.natDegree) (hA : a.natDegree + h.natDegree ≤ A) :
    Box K A a h r ≃ MonicDegK K (A-a.natDegree-h.natDegree) where
  toFun P := by
    have le : a.natDegree ≤ P.1.1.natDegree := by rw [P.1.2.2]; omega
    let Q : MonicDegK K (A-a.natDegree) :=
      ⟨P.1.1 /ₘ a, quotient_monic ha P.1.2.1 le,
        (natDegree_divByMonic _ ha).trans (by rw [P.1.2.2])⟩
    exact (monicResidueEquiv hh (by omega) Q).2
  invFun U := by
    let e := monicResidueEquiv (K:=K) (n:=A-a.natDegree) hh (by omega)
    let Q := e.symm (⟨r, mem_degreeLT.mpr hr⟩,U)
    have Qdef : Q.1 = r+h*U.1 := rfl
    have Pdeg : (a*Q.1).natDegree = A := by
      rw [natDegree_mul ha.ne_zero Q.2.1.ne_zero,Q.2.2]; omega
    refine ⟨⟨a*Q.1,ha.mul Q.2.1,Pdeg⟩,dvd_mul_right _ _,?_⟩
    change (a*Q.1 /ₘ a) %ₘ h = r
    rw [mul_divByMonic_cancel_left _ ha]
    exact congrArg (fun x => x.1.val) (e.apply_symm_apply (⟨r,mem_degreeLT.mpr hr⟩,U))
  left_inv P := by
    apply Subtype.ext
    apply Subtype.ext
    let e := monicResidueEquiv (K:=K) (n:=A-a.natDegree) hh (by omega)
    have le : a.natDegree ≤ P.1.1.natDegree := by rw [P.1.2.2]; omega
    let Q : MonicDegK K (A-a.natDegree) :=
      ⟨P.1.1 /ₘ a, quotient_monic ha P.1.2.1 le,
        (natDegree_divByMonic _ ha).trans (by rw [P.1.2.2])⟩
    have he : (⟨r,mem_degreeLT.mpr hr⟩,(e Q).2) = e Q :=
      Prod.ext (Subtype.ext P.2.2.symm) rfl
    change a*(e.symm (⟨r,mem_degreeLT.mpr hr⟩,(e Q).2)).1 = P.1.1
    rw [he,e.symm_apply_apply]
    obtain ⟨V,hV⟩ := P.2.1
    change a*(P.1.1 /ₘ a) = P.1.1
    rw [hV,mul_divByMonic_cancel_left _ ha]
  right_inv U := by
    let e := monicResidueEquiv (K:=K) (n:=A-a.natDegree) hh (by omega)
    let Q := e.symm (⟨r,mem_degreeLT.mpr hr⟩,U)
    have hq : (a*Q.1 /ₘ a) = Q.1 := mul_divByMonic_cancel_left _ ha
    have he : (e Q).2 = U := congrArg Prod.snd (e.apply_symm_apply (⟨r,mem_degreeLT.mpr hr⟩,U))
    apply Subtype.ext
    change ((a*Q.1 /ₘ a) /ₘ h) = U.1
    rw [hq]
    exact congrArg Subtype.val he

theorem boxEquiv_inv_val {A : ℕ} {a h r : K[X]} (ha : a.Monic) (hh : h.Monic)
    (hr : r.degree < h.natDegree) (hA : a.natDegree + h.natDegree ≤ A)
    (U : MonicDegK K (A-a.natDegree-h.natDegree)) :
    ((boxEquiv ha hh hr hA).symm U).1.1 = a*(r+h*U.1) := rfl

/-- At any auxiliary modulus the monic box reduces to the expected
affine map, whose linear coefficient is a unit if both inputs are. -/
theorem box_reduction {A : ℕ} {a h r c : K[X]} (ha : a.Monic) (hh : h.Monic)
    (hr : r.degree < h.natDegree) (hA : a.natDegree + h.natDegree ≤ A)
    (U : MonicDegK K (A-a.natDegree-h.natDegree)) :
    AdjoinRoot.mk c ((boxEquiv ha hh hr hA).symm U).1.1 =
      AdjoinRoot.mk c a * AdjoinRoot.mk c r +
        (AdjoinRoot.mk c a * AdjoinRoot.mk c h) * AdjoinRoot.mk c U.1 := by
  rw [boxEquiv_inv_val,map_mul,map_add,map_mul,mul_add,mul_assoc]

/-- Exact residue condition on P itself, rather than on its quotient. -/
theorem quotient_residue_iff {a h r P : K[X]} (ha : a.Monic) (hh : h.Monic)
    (hr : r.degree < h.degree) (hdiv : a ∣ P) (au : IsUnit (AdjoinRoot.mk h a)) :
    (P /ₘ a) %ₘ h = r ↔
      AdjoinRoot.mk h P = AdjoinRoot.mk h a * AdjoinRoot.mk h r := by
  obtain ⟨V,rfl⟩ := hdiv
  rw [mul_divByMonic_cancel_left _ ha, map_mul]
  rw [show AdjoinRoot.mk h a * AdjoinRoot.mk h V = AdjoinRoot.mk h a * AdjoinRoot.mk h r ↔
      AdjoinRoot.mk h V = AdjoinRoot.mk h r from ⟨au.mul_left_cancel, congrArg _⟩]
  have hv : AdjoinRoot.mk h (V %ₘ h) = AdjoinRoot.mk h V := by
    have he := congrArg (AdjoinRoot.mk h) (modByMonic_add_div V h)
    simpa only [map_add,map_mul,AdjoinRoot.mk_self,zero_mul,add_zero] using he
  constructor
  · intro e
    rw [← hv,e]
  · intro e
    have hz : AdjoinRoot.mk h (V-r) = 0 := by rw [map_sub,e,sub_self]
    have hd := (modByMonic_eq_zero_iff_dvd hh).mpr (AdjoinRoot.mk_eq_zero.mp hz)
    rwa [sub_modByMonic, (modByMonic_eq_self_iff hh).mpr hr, sub_eq_zero] at hd


/-- Monic P divisible by a and lying in one specified residue class
of P itself. The reconstruction is the same as in boxEquiv. -/
noncomputable def residueBoxEquiv {A : ℕ} {a h r : K[X]} {j : AdjoinRoot h}
    (ha : a.Monic) (hh : h.Monic) (hr : r.degree < h.natDegree)
    (hA : a.natDegree + h.natDegree ≤ A)
    (au : IsUnit (AdjoinRoot.mk h a)) (ar : AdjoinRoot.mk h a * AdjoinRoot.mk h r = j) :
    {P : MonicDegK K A // a ∣ P.1 ∧ AdjoinRoot.mk h P.1 = j} ≃
      MonicDegK K (A-a.natDegree-h.natDegree) :=
  (show {P : MonicDegK K A // a ∣ P.1 ∧ AdjoinRoot.mk h P.1 = j} ≃ Box K A a h r from
    { toFun := fun P => ⟨P.1,P.2.1,(quotient_residue_iff ha hh
          (hr.trans_eq (degree_eq_natDegree hh.ne_zero).symm) P.2.1 au).mpr
          (P.2.2.trans ar.symm)⟩
      invFun := fun P => ⟨P.1,P.2.1,((quotient_residue_iff ha hh
          (hr.trans_eq (degree_eq_natDegree hh.ne_zero).symm) P.2.1 au).mp P.2.2).trans ar⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans (boxEquiv ha hh hr hA)

theorem residueBoxEquiv_inv_val {A : ℕ} {a h r : K[X]} {j : AdjoinRoot h}
    (ha : a.Monic) (hh : h.Monic) (hr : r.degree < h.natDegree)
    (hA : a.natDegree + h.natDegree ≤ A)
    (au : IsUnit (AdjoinRoot.mk h a)) (ar : AdjoinRoot.mk h a * AdjoinRoot.mk h r = j)
    (U : MonicDegK K (A-a.natDegree-h.natDegree)) :
    ((residueBoxEquiv ha hh hr hA au ar).symm U).1.1 = a*(r+h*U.1) := rfl

/-- The slope in the auxiliary reduction is a unit exactly as needed for
transport under unit scalings. -/
theorem box_reduction_slope_unit {c a h : K[X]} (au : IsUnit (AdjoinRoot.mk c a))
    (hu : IsUnit (AdjoinRoot.mk c h)) : IsUnit (AdjoinRoot.mk c a * AdjoinRoot.mk c h) :=
  au.mul hu


/-- A Bézout inverse gives the unique reduced representative of a⁻¹. -/
theorem inverse_residue {a h : K[X]} (hh : h.Monic) (cop : IsCoprime a h) :
    ∃! r : K[X], r.degree < h.natDegree ∧
      AdjoinRoot.mk h a * AdjoinRoot.mk h r = 1 := by
  obtain ⟨s,t,bez⟩ := cop
  have base : AdjoinRoot.mk h a * AdjoinRoot.mk h s = 1 := by
    have he := congrArg (AdjoinRoot.mk h) bez
    simpa only [map_add,map_mul,map_one,AdjoinRoot.mk_self,mul_zero,zero_mul,add_zero,mul_comm] using he
  have au : IsUnit (AdjoinRoot.mk h a) := IsUnit.of_mul_eq_one _ base
  have rem : AdjoinRoot.mk h (s %ₘ h) = AdjoinRoot.mk h s := by
    have he := congrArg (AdjoinRoot.mk h) (modByMonic_add_div s h)
    simpa only [map_add,map_mul,AdjoinRoot.mk_self,zero_mul,add_zero] using he
  refine ⟨s %ₘ h, ⟨?_, rem ▸ base⟩, ?_⟩
  · rw [← degree_eq_natDegree hh.ne_zero]
    exact degree_modByMonic_lt _ hh
  · rintro r ⟨hr,he⟩
    have eq : AdjoinRoot.mk h r = AdjoinRoot.mk h s := au.mul_left_cancel (he.trans base.symm)
    have hz : AdjoinRoot.mk h (r-s) = 0 := by rw [map_sub,eq,sub_self]
    have hd := (modByMonic_eq_zero_iff_dvd hh).mpr (AdjoinRoot.mk_eq_zero.mp hz)
    have rself := (modByMonic_eq_self_iff hh).mpr
      (hr.trans_eq (degree_eq_natDegree hh.ne_zero).symm)
    rwa [sub_modByMonic, rself, sub_eq_zero] at hd


end SuperPolyChar2.Part54CStripMonicBox

#print axioms SuperPolyChar2.Part54CStripMonicBox.boxEquiv



#print axioms SuperPolyChar2.Part54CStripMonicBox.residueBoxEquiv


#print axioms SuperPolyChar2.Part54CStripMonicBox.inverse_residue
