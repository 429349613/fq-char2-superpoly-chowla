import SuperPolyChar2.Part53GaussShell
import SuperPolyChar2.Part53BinaryTotientTail
import SuperPolyChar2.Part52ConductorCRT

/-! # Conductor support for a nonzero finite additive Gauss coefficient -/
namespace SuperPolyChar2.Part53ConductorSupport
open Polynomial Finset Part47c Part53GaussShell Part53FiniteGaussSupport
open scoped Classical
noncomputable section

/-- If the unit character descends to A, nonzero primitive additive
coefficients force its cofactor to be squarefree and coprime to A. -/
theorem shell_support {A B : F[X]} [Fintype (AdjoinRoot (A*B))]
    (hm : (A*B).Monic) (chi : PolynomialCharacter (A*B))
    (per : ∀ x y : F[X], IsCoprime x (A*B) → IsCoprime y (A*B) →
      A ∣ x-y → chi.value x=chi.value y)
    {a : AdjoinRoot (A*B)} (au : IsUnit a)
    (nz : normalized (residueCharacter chi) a ≠ 0) :
    IsCoprime A B ∧ Squarefree B := by
  have no (p v : F[X]) (hp : Irreducible p) (hv : A*B=p^2*v)
      (hd : A ∣ p*v) : False := by
    apply nz
    rw [normalized_residue,Part53PrincipalGauss.vanished_lift hm hp hv chi
      (fun x y hx hy d => per x y hx hy (hd.trans d)) au,zero_div]
  constructor
  · apply isCoprime_of_irreducible_dvd (fun ⟨ha,_⟩ => hm.ne_zero (by rw [ha,zero_mul]))
    intro p hp hA hB
    obtain ⟨x,eA⟩ := hA
    obtain ⟨y,eB⟩ := hB
    exact no p (x*y) hp (by rw [eA,eB]; ring) ⟨y, by rw [eA]; ring⟩
  · intro x hx
    by_contra hu
    have xn : x ≠ 0 := fun z => hm.ne_zero
      (mul_eq_zero_of_right A (zero_dvd_iff.mp (by simpa only [z,zero_mul] using hx)))
    obtain ⟨p,hp,hpx⟩ := WfDvdMonoid.exists_irreducible_factor hu xn
    obtain ⟨u,eu⟩ := hpx
    obtain ⟨y,eB⟩ := hx
    exact no p (A*u*u*y) hp (by rw [eB,eu]; ring)
      ⟨p*u*u*y, by ring⟩

/-- The unit count in the Fourier normalization is the same totient
as in the geometric shell bound. -/
theorem normalized_unit_count {m : F[X]} [Fintype (AdjoinRoot m)] (hm : m.Monic) :
    nUnits (AdjoinRoot m) = Part47e.residueUnitCount m := by
  let e : (AdjoinRoot m)ˣ ≃ {x : AdjoinRoot m // IsUnit x} :=
    ⟨fun u => ⟨u,u.isUnit⟩, fun x => x.2.unit,
      fun u => Units.ext u.isUnit.unit_spec, fun x => Subtype.ext x.2.unit_spec⟩
  rw [Part46l5.residue_unit_count_eq_card_units hm, Nat.card_congr e,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- A unit-kernel condition supplies period on all unit representatives. -/
theorem periodic_on_units {m d : F[X]} (chi : PolynomialCharacter m) (dm : d ∣ m)
    (triv : ∀ x : F[X], IsCoprime x m → d ∣ x-1 → chi.value x=1)
    (x y : F[X]) (hx : IsCoprime x m) (hy : IsCoprime y m) (dxy : d ∣ x-y) :
    chi.value x=chi.value y := by
  obtain ⟨r,t,hyb⟩ := hy
  have hr : IsCoprime r m := ⟨y,t,by simpa only [mul_comm y r] using hyb⟩
  have Y : m ∣ y*r-1 := ⟨-t, by linear_combination hyb⟩
  have D : d ∣ (x*r)-1 := by
    have H := dvd_add (dvd_mul_of_dvd_left dxy r) (dm.trans Y)
    convert H using 1
    ring
  have X := triv (x*r) (IsCoprime.mul_left hx hr) D
  have I := chi.periodic (y*r) 1 Y
  rw [map_mul] at X
  rw [map_mul,map_one] at I
  have hnr : chi.value r ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [chi.norm_eq,ite_eq_left hr]
    exact one_ne_zero
  exact mul_right_cancel₀ hnr (X.trans I.symm)

/-- Pass the polynomial character to the residue ring with exactly
the same zero extension. -/
def onResidue {m : F[X]} (chi : PolynomialCharacter m) : MulChar (AdjoinRoot m) ℂ where
  toFun := residueCharacter chi
  map_one' := map_one (residueCharacter chi)
  map_mul' := map_mul (residueCharacter chi)
  map_nonunit' x h := by
    obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
    change val chi (AdjoinRoot.mk m P)=0
    rw [val_mk,←norm_eq_zero,chi.norm_eq,ite_eq_right]
    exact fun p => h ((Part46l4.unit_mk_iff m P).mpr p)

@[simp] theorem onResidue_mk {m : F[X]} (chi : PolynomialCharacter m) (P : F[X]) :
    onResidue chi (AdjoinRoot.mk m P) = chi.value P := val_mk chi P

/-- Extract the actual primitive finite conductor from a character of
arbitrary monic modulus contributing to a primitive additive coefficient.
Only the complementary shell is forced squarefree. -/
theorem extract_conductor {m : F[X]} [Fintype (AdjoinRoot m)]
    (hm : m.Monic) (chi : PolynomialCharacter m)
    {a : AdjoinRoot m} (au : IsUnit a)
    (nz : normalized (residueCharacter chi) a ≠ 0) :
    ∃ A B : F[X], m=A*B ∧ A.Monic ∧ B.Monic ∧ IsCoprime A B ∧ Squarefree B ∧
      ∃ psi : PolynomialCharacter A, Part48b.Primitive psi ∧
        ∀ P : F[X], IsCoprime P m → chi.value P=psi.value P := by
  let good (d : F[X]) : Prop := d.Monic ∧ d ∣ m ∧
    ∀ x y : F[X], IsCoprime x m → IsCoprime y m → d ∣ x-y → chi.value x=chi.value y
  let elig (n : ℕ) := ∃ d : F[X], d.natDegree=n ∧ good d
  have H : ∃ n, elig n := ⟨m.natDegree,m,rfl,hm,dvd_rfl,fun x y _ _ => chi.periodic x y⟩
  obtain ⟨A,hAn,Am,Ad,per⟩ := Nat.find_spec H
  have minA (d : F[X]) (h : good d) : A.natDegree≤d.natDegree :=
    hAn.symm ▸ Nat.find_min' H ⟨d,rfl,h⟩
  obtain ⟨B,e⟩ := Ad
  subst m
  have Bm := Am.of_mul_monic_left hm
  obtain ⟨cop,S⟩ := shell_support hm chi per au nz
  let : Fintype (AdjoinRoot A) := Part46l4.residueFintype Am
  let x := onResidue chi
  obtain ⟨v,hv⟩ := Part52ConductorCRT.induced_left_on_units cop x (fun P Pu D => by
    rw [show x (AdjoinRoot.mk (A*B) P)=chi.value P from onResidue_mk chi P]
    exact (per _ 1 Pu isCoprime_one_left D).trans (map_one _))
  let psi := Part46l4.liftCharacter A v
  have Eq (P : F[X]) (Pu : IsCoprime P (A*B)) : chi.value P=psi.value P :=
    (onResidue_mk chi P).symm.trans (hv P Pu)
  refine ⟨A,B,rfl,Am,Bm,cop,S,psi,?_ ,Eq⟩
  intro d da nd
  by_contra! ht
  have d0 : d≠0 := fun z => Am.ne_zero (zero_dvd_iff.mp (z ▸ da))
  let c := normalize d
  have cm : c.Monic := monic_normalize d0
  have ca : c ∣ A := normalize_dvd_iff.mpr da
  have nc : ¬ A ∣ c := fun h => nd (dvd_normalize_iff.mp h)
  have cp : ∀ x y : F[X], IsCoprime x A → IsCoprime y A → c ∣ x-y → psi.value x=psi.value y :=
    periodic_on_units psi ca (fun P Pu D => ht P Pu (normalize_dvd_iff.mp D))
  have mn := minA c ⟨cm,ca.trans (dvd_mul_right A B),fun P Q Pu Qu D =>
    (Eq P Pu).trans ((cp P Q Pu.of_mul_right_left Qu.of_mul_right_left D).trans (Eq Q Qu).symm)⟩
  have E := eq_of_monic_of_dvd_of_natDegree_le cm Am ca mn
  apply nc
  rw [E]

/-- On the supported shell, the Fourier fourth mass of the original
character is the primitive-core mass times the cube inverse of the
actual polynomial Euler totient. -/
theorem actual_shell_fourth {A B : F[X]} [Fintype (AdjoinRoot A)] [Fintype (AdjoinRoot B)]
    [Fintype (AdjoinRoot (A*B))] (ha : A.Monic) (hb : B.Monic) (pos : 0<A.natDegree)
    (cop : IsCoprime A B) (sf : Squarefree B)
    (chi : PolynomialCharacter (A*B)) (psi : PolynomialCharacter A)
    (prim : Part48b.Primitive psi)
    (inducing : ∀ P : F[X], IsCoprime P (A*B) → chi.value P=psi.value P) :
    (∑ a,if IsUnit a then ‖normalized (residueCharacter chi) a‖^4 else 0) =
      (Fintype.card (AdjoinRoot A):ℝ)^2/(nUnits (AdjoinRoot A):ℝ)^3 *
        (Part47e.residueUnitCount B:ℝ)⁻¹^3 := by
  have I (a : AdjoinRoot (A*B)) :
      normalized (residueCharacter chi) a =
        normalized (fun u => residueCharacter psi (crt cop u).1) a := by
    unfold normalized
    congr 1
    apply sum_congr rfl
    intro u _
    by_cases hu : IsUnit u
    · obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective u
      simp only [ite_eq_left hu,crt_mk]
      congr 1
      change val chi (AdjoinRoot.mk (A*B) P)=val psi (AdjoinRoot.mk A P)
      rw [val_mk,val_mk]
      exact inducing P ((Part46l4.unit_mk_iff _ _).mp hu)
    · simp only [ite_eq_right hu]
  simp_rw [I]
  rw [induced_shell_fourth ha hb pos cop sf psi prim,normalized_unit_count hb]

/-- The mass of the primitive core decays uniformly, including
arbitrarily ramified monic finite conductors. -/
theorem finite_core_decay {A : F[X]} [Fintype (AdjoinRoot A)] (ha : A.Monic) :
    (Fintype.card (AdjoinRoot A):ℝ)^2/(nUnits (AdjoinRoot A):ℝ)^3 ≤
      144*(63/64:ℝ)^A.natDegree := by
  have cardA : Fintype.card (AdjoinRoot A) = 2^A.natDegree := by
    rw [Fintype.card_congr (AdjoinRoot.powerBasisAux' ha).equivFun.toEquiv]
    simp
  rw [cardA,Nat.cast_pow,Nat.cast_ofNat,normalized_unit_count ha,div_eq_mul_inv,←inv_pow]
  calc
    _ ≤ ((2:ℝ)^A.natDegree)^2 * (144*(63/256:ℝ)^A.natDegree) :=
      mul_le_mul_of_nonneg_left (Part53BinaryTotientTail.reciprocal_cube ha) (by positivity)
    _ = _ := by
      rw [pow_right_comm,show (2:ℝ)^2=4 by norm_num,
        show (63/64:ℝ)=4*(63/256) by norm_num,mul_pow]
      ring

/-- A principal finite character on a squarefree modulus has the
same shell formula with primitive-core mass one. -/
theorem principal_actual_fourth {m : F[X]} [Fintype (AdjoinRoot m)]
    (hm : m.Monic) (sf : Squarefree m) (chi : PolynomialCharacter m)
    (principal : ∀ P : F[X], IsCoprime P m → chi.value P=1) :
    (∑ a,if IsUnit a then ‖normalized (residueCharacter chi) a‖^4 else 0) =
      (Part47e.residueUnitCount m:ℝ)⁻¹^3 := by
  have I (a : AdjoinRoot m) :
      normalized (residueCharacter chi) a = normalized (fun _ => 1) a := by
    unfold normalized
    congr 1
    apply sum_congr rfl
    intro u _
    by_cases hu : IsUnit u
    · obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective u
      simp only [ite_eq_left hu]
      congr 1
      change val chi (AdjoinRoot.mk m P)=1
      rw [val_mk]
      exact principal P ((Part46l4.unit_mk_iff _ _).mp hu)
    · simp only [ite_eq_right hu]
  let q : ℝ := nUnits (AdjoinRoot m)
  have p : 0<q := by
    have P : 0<nUnits (AdjoinRoot m) :=
      card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,isUnit_one⟩⟩
    dsimp [q]
    exact_mod_cast P
  simp_rw [I]
  rw [←normalized_unit_count hm]
  have V (a : AdjoinRoot m) :
      (if IsUnit a then ‖normalized (fun _=>1) a‖^4 else 0) =
        (if IsUnit a then q⁻¹^4 else 0) := by
    by_cases au : IsUnit a
    · simp only [ite_eq_left au,squarefree_shell_norm hm sf a au,q]
    · simp only [ite_eq_right au]
  simp_rw [V]
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  change q*q⁻¹^4=q⁻¹^3
  field_simp

/-- A fully covered finite vanishing/energy dichotomy over any
binary monic modulus, including the primitive conductor one. -/
theorem actual_finite_dichotomy {m : F[X]} [Fintype (AdjoinRoot m)]
    (hm : m.Monic) (chi : PolynomialCharacter m) :
    (∀ a, IsUnit a → normalized (residueCharacter chi) a=0) ∨
    ∃ A B : F[X], m=A*B ∧ A.Monic ∧ B.Monic ∧ IsCoprime A B ∧ Squarefree B ∧
      (∃ psi : PolynomialCharacter A, Part48b.Primitive psi ∧
        ∀ P : F[X], IsCoprime P m → chi.value P=psi.value P) ∧
      (∑ a,if IsUnit a then ‖normalized (residueCharacter chi) a‖^4 else 0) ≤
        (144*(63/64:ℝ)^A.natDegree)*(Part47e.residueUnitCount B:ℝ)⁻¹^3 := by
  by_cases h : ∀ a, IsUnit a → normalized (residueCharacter chi) a=0
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨a,au,nz⟩ := h
    obtain ⟨A,B,e,ha,hb,cop,sf,psi,prim,inducing⟩ := extract_conductor hm chi au nz
    refine ⟨A,B,e,ha,hb,cop,sf,⟨psi,prim,inducing⟩,?_⟩
    by_cases pos : 0 < A.natDegree
    · subst m
      let : Fintype (AdjoinRoot A) := Part46l4.residueFintype ha
      let : Fintype (AdjoinRoot B) := Part46l4.residueFintype hb
      rw [actual_shell_fourth ha hb pos cop sf chi psi prim inducing]
      exact mul_le_mul_of_nonneg_right (finite_core_decay ha) (by positivity)
    · have one : A=1 := eq_one_of_monic_natDegree_zero ha (by omega)
      have eqmb : m=B := e.trans (by rw [one,one_mul])
      subst A
      have pr (P : F[X]) (Pu : IsCoprime P m) : chi.value P=1 :=
        (inducing P Pu).trans ((psi.periodic P 1 (one_dvd _)).trans (map_one _))
      rw [←eqmb] at sf ⊢
      rw [principal_actual_fourth hm sf chi pr]
      simpa only [natDegree_one,pow_zero,mul_one,one_mul] using
        (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ)≤144)
          (by positivity : 0≤(Part47e.residueUnitCount m:ℝ)⁻¹^3))

end
end SuperPolyChar2.Part53ConductorSupport

#print axioms SuperPolyChar2.Part53ConductorSupport.shell_support
#print axioms SuperPolyChar2.Part53ConductorSupport.extract_conductor
#print axioms SuperPolyChar2.Part53ConductorSupport.actual_shell_fourth
#print axioms SuperPolyChar2.Part53ConductorSupport.finite_core_decay
#print axioms SuperPolyChar2.Part53ConductorSupport.actual_finite_dichotomy

