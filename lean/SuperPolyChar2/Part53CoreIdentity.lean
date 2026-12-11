import SuperPolyChar2.Part53RayTransport
import SuperPolyChar2.Part48bPrimitiveOrthogonality
import SuperPolyChar2.Part53HayesActualMass

/-! # Uniqueness of primitive finite and infinity ray data on common pullback -/
namespace SuperPolyChar2.Part53CoreIdentity
open Polynomial Part53RayTransport Part53HayesUnits Part53RaySeries Part47c
open scoped Classical
set_option maxHeartbeats 500000

variable {K : Type*} [Field K]

private theorem coprime_lift {A M P : K[X]} (hm : M.Monic) (d : A ∣ M)
    (hP : IsCoprime P A) : ∃ H : K[X], IsCoprime H M ∧ A ∣ H - P := by
  have U := (Part46l4.unit_mk_iff A P).mpr hP
  obtain ⟨v,ev⟩ := finiteUnits_surjective hm d U.unit
  obtain ⟨H,hH⟩ := AdjoinRoot.mk_surjective (v : AdjoinRoot M)
  refine ⟨H, (Part46l4.unit_mk_iff M H).mp (hH ▸ v.isUnit), ?_⟩
  apply AdjoinRoot.mk_eq_mk.mp
  calc
    AdjoinRoot.mk A H = reduce d (AdjoinRoot.mk M H) := rfl
    _ = reduce d (v : AdjoinRoot M) := congrArg (reduce d) hH
    _ = (U.unit : AdjoinRoot A) := congrArg Units.val ev
    _ = _ := U.unit_spec

/-- Primitive polynomial characters agreeing on the units of any common
multiple have equal monic conductors. Ramification and unequal degrees are allowed. -/
theorem finite_core_eq {A B M : K[X]} (ha : A.Monic) (hb : B.Monic) (hm : M.Monic)
    (c : PolynomialCharacter A) (e : PolynomialCharacter B)
    (pc : Part48b.Primitive c) (pe : Part48b.Primitive e)
    (agree : ∀ P : K[X], IsCoprime P M → c.value P = e.value P) : A = B := by
  have divides {a b : K[X]} (am : a.Monic) (bm : b.Monic)
      (f : PolynomialCharacter a) (g : PolynomialCharacter b)
      (prim : Part48b.Primitive f)
      (h : ∀ P : K[X], IsCoprime P M → f.value P = g.value P) : a ∣ b := by
    by_contra nd
    obtain ⟨P,Pu,Pd,Pn⟩ := prim (gcd a b) (gcd_dvd_left ..)
      (fun D => nd (D.trans (gcd_dvd_right ..)))
    obtain ⟨s,v,bez⟩ := (gcd_dvd_iff_exists a b).mp Pd
    let W := 1+b*v
    have Wa : a ∣ W-P := ⟨-s, by dsimp [W]; linear_combination -bez⟩
    have Wb : b ∣ W-1 := ⟨v,by dsimp [W]; ring⟩
    have fa := f.periodic W P Wa
    have gb : g.value W = 1 := (g.periodic W 1 Wb).trans (map_one _)
    have Wa' : IsCoprime W a := by
      by_contra hu
      have V := f.norm_eq W
      rw [ite_eq_right hu,fa, f.norm_eq P,ite_eq_left Pu] at V
      exact one_ne_zero V
    have Wb' : IsCoprime W b := by
      by_contra hu
      have V := g.norm_eq W
      rw [ite_eq_right hu,gb,norm_one] at V
      exact one_ne_zero V
    obtain ⟨H,Hu,Hd⟩ := coprime_lift (hm.mul (am.mul bm))
      (dvd_mul_left (a*b) M) (IsCoprime.mul_right Wa' Wb')
    have Ha : a ∣ H-W := (dvd_mul_right a b).trans Hd
    have Hb : b ∣ H-W := (dvd_mul_left b a).trans Hd
    apply Pn
    calc
      f.value P = f.value W := fa.symm
      _ = f.value H := (f.periodic H W Ha).symm
      _ = g.value H := h H Hu.of_mul_right_left
      _ = g.value W := g.periodic H W Hb
      _ = 1 := gb
  have hAB := divides ha hb c e pc agree
  have hBA := divides hb ha e c pe (fun P u => (agree P u).symm)
  exact eq_of_monic_of_dvd_of_natDegree_le hb ha hBA (natDegree_le_of_dvd hAB hb.ne_zero)

/-- Once the finite moduli are equal, equality on common units identifies
the entire polynomial character, including zero extensions. -/
theorem finite_character_eq {A M : K[X]} (hm : M.Monic) (d : A ∣ M)
    (c e : PolynomialCharacter A)
    (agree : ∀ P : K[X], IsCoprime P M → c.value P = e.value P) : c = e := by
  have eqv : ∀ P, c.value P = e.value P := by
    intro P
    by_cases Pu : IsCoprime P A
    · obtain ⟨H,Hu,Hd⟩ := coprime_lift hm d Pu
      exact (c.periodic H P Hd).symm.trans ((agree H Hu).trans (e.periodic H P Hd))
    · have hc := c.norm_eq P
      have he := e.norm_eq P
      simp only [ite_eq_right Pu,norm_eq_zero] at hc he
      exact hc.trans he.symm
  cases c; cases e; congr 1; exact MonoidHom.ext eqv


/-- The finite component of a ray character on polynomial unit representatives. -/
def FiniteRealizes {A : K[X]} {k : ℕ}
    (c : Ray A k →* ℂ) (f : PolynomialCharacter A) : Prop :=
  ∀ (P : K[X]) (u : (AdjoinRoot A)ˣ),
    (u : AdjoinRoot A) = AdjoinRoot.mk A P → c (u,1) = f.value P

/-- Kernel characterization of exact infinity height, including height zero. -/
def PrimitiveHeight {A : K[X]} {k : ℕ} (c : Ray A k →* ℂ) : Prop :=
  ∀ j (h : j < k), ∃ u : oneUnits (K:=K) k,
    infinityUnits (Nat.le_of_lt h) u = 1 ∧ c (1,u) ≠ 1

private theorem infinityUnits_trans {j k l : ℕ} (jk : j ≤ k) (kl : k ≤ l)
    (u : oneUnits (K:=K) l) :
    infinityUnits jk (infinityUnits kl u) = infinityUnits (jk.trans kl) u := by
  apply Subtype.ext
  apply Units.ext
  change infinityReduce jk (infinityReduce kl (u.val : Trunc K l)) =
    infinityReduce (jk.trans kl) (u.val : Trunc K l)
  obtain ⟨p,hp⟩ := AdjoinRoot.mk_surjective (u.val : Trunc K l)
  rw [←hp, infinityReduce_mk, infinityReduce_mk, infinityReduce_mk]

theorem primitive_height_eq {A B M : K[X]} {k j l : ℕ}
    (da : A ∣ M) (db : B ∣ M) (kl : k ≤ l) (jl : j ≤ l)
    (c : Ray A k →* ℂ) (e : Ray B j →* ℂ)
    (pc : PrimitiveHeight c) (pe : PrimitiveHeight e)
    (agree : pull da kl c = pull db jl e) : k = j := by
  have E (u : oneUnits (K:=K) l) :
      c (1,infinityUnits kl u) = e (1,infinityUnits jl u) := by
    have V := congrArg (fun f : Ray M l →* ℂ => f (1,u)) agree
    simpa [pull, rayReduce] using V
  rcases lt_trichotomy k j with h | h | h
  · obtain ⟨u,hu,ne⟩ := pe k h
    obtain ⟨U,hU⟩ := infinityUnits_surjective jl u
    have Z := E U
    rw [hU, ←infinityUnits_trans (Nat.le_of_lt h) jl U, hU,hu] at Z
    exact (ne (Z.symm.trans (map_one c))).elim
  · exact h
  · obtain ⟨u,hu,ne⟩ := pc j h
    obtain ⟨U,hU⟩ := infinityUnits_surjective kl u
    have Z := E U
    rw [hU, ←infinityUnits_trans (Nat.le_of_lt h) kl U, hU,hu] at Z
    exact (ne (Z.trans (map_one e))).elim

/-- The binary coefficient theorem's last-digit test supplies exact height. -/
theorem primitiveHeight_of_lastDigit {A : (ZMod 2)[X]} {k : ℕ} (hk : 0 < k)
    (c : Ray A k →* ℂ)
    (ne : c (1,Part53HayesActualMass.lastDigit k hk) ≠ 1) :
    PrimitiveHeight c := by
  intro j hj
  refine ⟨Part53HayesActualMass.lastDigit k hk, ?_, ne⟩
  apply Subtype.ext
  apply Units.ext
  change infinityReduce (Nat.le_of_lt hj)
    (((Part53HayesActualMass.lastDigit k hk).val : Trunc (ZMod 2) k)) = 1
  rw [Part53HayesActualMass.lastDigit, Part53HayesCoset.ofPoly_coe, infinityReduce_mk, map_add, map_one]
  have hzero : AdjoinRoot.mk (powerMod (K:=ZMod 2) j) (X^k) = 0 :=
    AdjoinRoot.mk_eq_zero.mpr (pow_dvd_pow X (Nat.succ_le_of_lt hj))
  rw [hzero,add_zero]
theorem finite_agreement_of_pull_eq {A B M : K[X]} {k j l : ℕ}
    (da : A ∣ M) (db : B ∣ M) (kl : k ≤ l) (jl : j ≤ l)
    (c : Ray A k →* ℂ) (e : Ray B j →* ℂ)
    (f : PolynomialCharacter A) (g : PolynomialCharacter B)
    (rf : FiniteRealizes c f) (rg : FiniteRealizes e g)
    (agree : pull da kl c = pull db jl e) :
    ∀ P : K[X], IsCoprime P M → f.value P = g.value P := by
  intro P Pu
  have U := (Part46l4.unit_mk_iff _ _).mpr Pu
  have E := congrArg (fun t : Ray M l →* ℂ => t (U.unit,1)) agree
  change c (Units.map (reduce da).toMonoidHom U.unit, infinityUnits kl 1) =
    e (Units.map (reduce db).toMonoidHom U.unit, infinityUnits jl 1) at E
  rw [map_one,map_one,rf,rg] at E
  · exact E
  all_goals
    change reduce _ (U.unit : AdjoinRoot M) = _
    rw [U.unit_spec,reduce_mk]


/-- Common-ray equality identifies both primitive conductors and the actual
primitive ray character, not merely one choice of transported values. -/
theorem primitive_core_identity {A B M : K[X]} {k j l : ℕ}
    (ha : A.Monic) (hb : B.Monic) (hm : M.Monic)
    (da : A ∣ M) (db : B ∣ M) (kl : k ≤ l) (jl : j ≤ l)
    (c : Ray A k →* ℂ) (e : Ray B j →* ℂ)
    (f : PolynomialCharacter A) (g : PolynomialCharacter B)
    (rf : FiniteRealizes c f) (rg : FiniteRealizes e g)
    (pf : Part48b.Primitive f) (pg : Part48b.Primitive g)
    (pc : PrimitiveHeight c) (pe : PrimitiveHeight e)
    (agree : pull da kl c = pull db jl e) :
    A = B ∧ k = j ∧ HEq f g ∧ HEq c e := by
  have vf := finite_agreement_of_pull_eq da db kl jl c e f g rf rg agree
  have hAB := finite_core_eq ha hb hm f g pf pg vf
  have hkj := primitive_height_eq da db kl jl c e pc pe agree
  refine ⟨hAB,hkj,?_,?_⟩
  · subst B
    exact heq_of_eq (finite_character_eq hm da f g vf)
  · subst B
    subst j
    exact heq_of_eq (pull_injective hm da kl agree)

end SuperPolyChar2.Part53CoreIdentity

#print axioms SuperPolyChar2.Part53CoreIdentity.finite_core_eq
#print axioms SuperPolyChar2.Part53CoreIdentity.primitive_height_eq
#print axioms SuperPolyChar2.Part53CoreIdentity.primitive_core_identity


