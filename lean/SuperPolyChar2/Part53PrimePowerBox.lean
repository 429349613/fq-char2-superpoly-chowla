import SuperPolyChar2.Part53AbsoluteRayBins
import SuperPolyChar2.Part53RayTransport

/-! # Absolute box weights at prime-power moduli -/
namespace SuperPolyChar2.Part53PrimePowerBox
open Polynomial Finset Char2Chowla.Part27a1
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000

section Fibres
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

private def splitFibres (f : A →+ B) (sur : Function.Surjective f) :
    A ≃ B × f.ker where
  toFun a := (f a, ⟨a-Classical.choose (sur (f a)), by
    change f (a-Classical.choose (sur (f a)))=0
    rw [map_sub,Classical.choose_spec (sur (f a)),sub_self]⟩)
  invFun p := Classical.choose (sur p.1)+p.2.val
  left_inv a := by
    change Classical.choose (sur (f a))+(a-Classical.choose (sur (f a)))=a
    abel
  right_inv := by
    rintro ⟨b,k⟩
    have H : f k.val=0 := k.property
    have E : f (Classical.choose (sur b)+k.val)=b := by
      rw [map_add,Classical.choose_spec (sur b),H,add_zero]
    apply Prod.ext
    · exact E
    · apply Subtype.ext
      change Classical.choose (sur b)+k.val-Classical.choose (sur (f (Classical.choose (sur b)+k.val)))=k.val
      rw [E]
      abel

private def eventEquiv (f : A →+ B) (sur : Function.Surjective f) (p : B → Prop) :
    {x : A // p (f x)} ≃ {y : B // p y} × f.ker := by
  let E := (splitFibres f sur).subtypeEquiv
    (p:=fun x => p (f x)) (q:=fun y => p y.1) (fun _ => by rfl)
  exact E.trans {
    toFun := fun u => (⟨u.val.1,u.property⟩,u.val.2)
    invFun := fun u => ⟨(u.1.val,u.2),u.1.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

end Fibres

variable {K : Type*} [Field K]

def primePowerReduce (P : K[X]) (m : ℕ) : AdjoinRoot (P^(m+1)) →+* AdjoinRoot P :=
  Part53RayTransport.reduce (by rw [pow_succ]; exact dvd_mul_left P (P^m))

@[simp] theorem primePowerReduce_mk (P : K[X]) (m : ℕ) (a : K[X]) :
    primePowerReduce P m (AdjoinRoot.mk (P^(m+1)) a)=AdjoinRoot.mk P a := rfl

theorem primePowerReduce_surjective (P : K[X]) (m : ℕ) :
    Function.Surjective (primePowerReduce P m) := by
  intro a
  obtain ⟨A,e⟩ := AdjoinRoot.mk_surjective a
  exact ⟨AdjoinRoot.mk (P^(m+1)) A,e⟩

variable [Fintype K]

private theorem card_residue {P : K[X]} (pm : P.Monic) [Fintype (AdjoinRoot P)] :
    Fintype.card (AdjoinRoot P)=qK K^P.natDegree := by
  rw [Fintype.card_congr (AdjoinRoot.powerBasisAux' pm).equivFun.toEquiv]
  simp [qK]

theorem primePowerReduce_ker_card {P : K[X]} (pm : P.Monic) (m : ℕ)
    [Fintype (AdjoinRoot P)] [Fintype (AdjoinRoot (P^(m+1)))] :
    Fintype.card (primePowerReduce P m).toAddMonoidHom.ker=qK K^(m*P.natDegree) := by
  let f := (primePowerReduce P m).toAddMonoidHom
  have E := Fintype.card_congr (splitFibres f (primePowerReduce_surjective P m))
  rw [Fintype.card_prod,card_residue pm,card_residue (pm.pow (m+1)),pm.natDegree_pow] at E
  rw [show (m+1)*P.natDegree=P.natDegree+m*P.natDegree by ring,pow_add] at E
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (by unfold qK; exact Fintype.card_pos) _) E.symm

/-- Every fixed residue modulo P has exactly q^(m*deg P) lifts
modulo P^(m+1), for all monic P including degree zero. -/
theorem primePower_lift_count {P : K[X]} (pm : P.Monic) (m : ℕ)
    [Fintype (AdjoinRoot P)] [Fintype (AdjoinRoot (P^(m+1)))] (a : AdjoinRoot P) :
    (univ.filter (fun x : AdjoinRoot (P^(m+1)) => primePowerReduce P m x=a)).card =
      qK K^(m*P.natDegree) := by
  let f := (primePowerReduce P m).toAddMonoidHom
  have E := Fintype.card_congr
    (eventEquiv f (primePowerReduce_surjective P m) (fun x => x=a))
  have base : Fintype.card {x : AdjoinRoot P // x=a}=1 := by
    rw [Fintype.card_subtype]
    rw [show (univ.filter (fun x : AdjoinRoot P => x=a))={a} by ext z; simp,card_singleton]
  rw [Fintype.card_prod,Fintype.card_subtype,base,one_mul,primePowerReduce_ker_card pm] at E
  exact E

omit [Fintype K] in
theorem primePower_unit_iff {P : K[X]} (m : ℕ) [Fact (Irreducible P)]
    (x : AdjoinRoot (P^(m+1))) :
    IsUnit x ↔ primePowerReduce P m x ≠ 0 := by
  constructor
  · intro h
    exact isUnit_iff_ne_zero.mp (h.map (primePowerReduce P m))
  · obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
    intro hu
    apply (Part46l4.unit_mk_iff _ _).mpr
    exact ((Part46l4.unit_mk_iff P a).mp (isUnit_iff_ne_zero.mpr hu)).pow_right

/-- The true pair count over one prime-power component, with the
collision test on the reduction of the shift. -/
theorem primePower_pair_count {P : K[X]} (pm : P.Monic) (m : ℕ)
    [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] [Fintype (AdjoinRoot (P^(m+1)))]
    (h : AdjoinRoot (P^(m+1))) :
    (univ.filter (fun x : AdjoinRoot (P^(m+1)) => IsUnit x ∧ IsUnit (x+h))).card =
      (qK K^P.natDegree - if primePowerReduce P m h=0 then 1 else 2) *
        qK K^(m*P.natDegree) := by
  let f := primePowerReduce P m
  let p (x : AdjoinRoot P) := x≠0 ∧ x+f h≠0
  have loc : ∀ x : AdjoinRoot (P^(m+1)),
      (IsUnit x ∧ IsUnit (x+h)) ↔ p (f x) := by
    intro x
    simp only [p,f,primePower_unit_iff,map_add]
  simp_rw [loc]
  have E := Fintype.card_congr (eventEquiv f.toAddMonoidHom (primePowerReduce_surjective P m) p)
  rw [Fintype.card_prod,Fintype.card_subtype,primePowerReduce_ker_card pm,Fintype.card_subtype] at E
  change (univ.filter (fun x : AdjoinRoot (P^(m+1)) => p (f.toAddMonoidHom x))).card =
    (qK K^P.natDegree - if f h=0 then 1 else 2) * qK K^(m*P.natDegree)
  rw [E]
  dsimp only [p]
  rw [Part53AbsoluteBins.local_units_pair_count,card_residue pm]

/-- CRT product of the individual prime-power factors, with all w highest
digits free. The two unit tests are taken in the actual nonreduced box. -/
theorem primePower_absolute_pair_count {I : Type*} [Fintype I]
    (P : I → K[X]) (m : I → ℕ) (pm : ∀ i, (P i).Monic)
    (cop : Pairwise (Function.onFun IsCoprime P))
    [∀ i, Fact (Irreducible (P i))]
    [∀ i, Fintype (AdjoinRoot (P i))]
    [∀ i, Fintype (AdjoinRoot ((P i)^(m i+1)))]
    [Fintype (AdjoinRoot (∏ i, (P i)^(m i+1)))]
    (w : ℕ) (h : AdjoinRoot (∏ i, (P i)^(m i+1))) :
    let cp : Pairwise (Function.onFun IsCoprime (fun i : I => (P i)^(m i+1))) :=
      fun _ _ ne => (cop ne).pow
    let hbar (i : I) : AdjoinRoot (P i) :=
      primePowerReduce (P i) (m i)
        (Part53AbsoluteRayBins.crtProduct (fun j => (P j)^(m j+1)) cp h i)
    (univ.filter (fun x : AdjoinRoot (∏ i, (P i)^(m i+1)) × (Fin w → K) =>
      IsUnit x.1 ∧ IsUnit (x.1+h))).card =
      qK K^w * ∏ i, (qK K^(P i).natDegree - if hbar i=0 then 1 else 2) *
        qK K^(m i*(P i).natDegree) := by
  dsimp only
  let cp : Pairwise (Function.onFun IsCoprime (fun i : I => (P i)^(m i+1))) :=
    fun _ _ ne => (cop ne).pow
  let e := Part53AbsoluteRayBins.crtProduct (fun i => (P i)^(m i+1)) cp
  let S (i : I) := {x : AdjoinRoot ((P i)^(m i+1)) // IsUnit x ∧ IsUnit (x+e h i)}
  have prop (x : AdjoinRoot (∏ i, (P i)^(m i+1))) :
      (IsUnit x ∧ IsUnit (x+h)) ↔ ∀ i, IsUnit (e x i) ∧ IsUnit (e x i+e h i) := by
    have isU (z : AdjoinRoot (∏ i, (P i)^(m i+1))) : IsUnit z ↔ IsUnit (e z) := by
      constructor
      · exact fun hz => hz.map e.toRingHom
      · intro hz
        simpa using hz.map e.symm.toRingHom
    rw [isU x,isU (x+h),map_add,Pi.isUnit_iff,Pi.isUnit_iff,forall_and]
    rfl
  let E : {x : AdjoinRoot (∏ i, (P i)^(m i+1)) × (Fin w → K) //
        IsUnit x.1 ∧ IsUnit (x.1+h)} ≃ (Fin w → K) × (∀ i, S i) :=
    (((e.toEquiv).prodCongr (Equiv.refl (Fin w → K))).subtypeEquiv
      (q := fun y => ∀ i, IsUnit (y.1 i) ∧ IsUnit (y.1 i+e h i))
      (fun x => prop x.1)).trans {
        toFun := fun x => (x.val.2,fun i => ⟨x.val.1 i,x.property i⟩)
        invFun := fun x => ⟨(fun i => (x.2 i).val,x.1),fun i => (x.2 i).property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have H := Fintype.card_congr E
  rw [Fintype.card_subtype,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_pi] at H
  have F (i : I) : Fintype.card (S i)=
      (qK K^(P i).natDegree - if primePowerReduce (P i) (m i) (e h i)=0 then 1 else 2) *
        qK K^(m i*(P i).natDegree) := by
    change Fintype.card {x : AdjoinRoot ((P i)^(m i+1)) // IsUnit x ∧ IsUnit (x+e h i)}=_
    rw [Fintype.card_subtype,primePower_pair_count (pm i) (m i)]
  simp_rw [F] at H
  exact H
end
end SuperPolyChar2.Part53PrimePowerBox
#print axioms SuperPolyChar2.Part53PrimePowerBox.primePower_lift_count
#print axioms SuperPolyChar2.Part53PrimePowerBox.primePower_pair_count


#print axioms SuperPolyChar2.Part53PrimePowerBox.primePower_absolute_pair_count

