import SuperPolyChar2.Part48b3SquarefreeConductors

/-! # Coprime character factors at polynomial quotient rings -/

namespace SuperPolyChar2.Part52ConductorCRT

open Polynomial
open scoped Classical

variable {K : Type*} [Field K] {a b : K[X]}

/-- The canonical coprime quotient product, with no choices of CRT
representatives in its statement. -/
noncomputable def splitResidue (cop : IsCoprime a b) :
    AdjoinRoot (a*b) ≃+* AdjoinRoot a × AdjoinRoot b := by
  let I : Ideal K[X] := Ideal.span {a}
  let J : Ideal K[X] := Ideal.span {b}
  have eq : Ideal.span {a*b} = I*J := by
    dsimp only [I,J]
    rw [Ideal.span_singleton_mul_span_singleton]
  have cop' : IsCoprime I J := (Ideal.isCoprime_span_singleton_iff _ _).mpr cop
  exact (Ideal.quotEquivOfEq eq).trans (Ideal.quotientMulEquivQuotientProd I J cop')

@[simp] theorem splitResidue_mk (cop : IsCoprime a b) (F : K[X]) :
    splitResidue cop (AdjoinRoot.mk (a*b) F) = (AdjoinRoot.mk a F, AdjoinRoot.mk b F) := by
  apply Prod.ext <;> rfl

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Restriction to one factor of a product ring, keeping zero extension
on that factor's nonunits. -/
noncomputable def onLeft (χ : MulChar (R×S) ℂ) : MulChar R ℂ where
  toFun x := χ (x,1)
  map_one' := map_one χ
  map_mul' x y := by simpa using map_mul χ (x,1) (y,1)
  map_nonunit' x h := χ.map_nonunit (fun h' => h (h'.map (MonoidHom.fst R S)))

/-- Restriction to the other factor. -/
noncomputable def onRight (χ : MulChar (R×S) ℂ) : MulChar S ℂ where
  toFun y := χ (1,y)
  map_one' := map_one χ
  map_mul' x y := by simpa using map_mul χ (1,x) (1,y)
  map_nonunit' y h := χ.map_nonunit (fun h' => h (h'.map (MonoidHom.snd R S)))

theorem product_value (χ : MulChar (R×S) ℂ) (x : R) (y : S) :
    χ (x,y) = onLeft χ x * onRight χ y := by
  change χ (x,y) = χ (x,1) * χ (1,y)
  rw [←map_mul]
  simp

/-- Transfer a multiplicative character through a ring equivalence. -/
noncomputable def through {R₀ S₀ : Type*} [CommRing R₀] [CommRing S₀]
    (e : R₀ ≃+* S₀) (χ : MulChar R₀ ℂ) : MulChar S₀ ℂ where
  toFun z := χ (e.symm z)
  map_one' := by simp
  map_mul' x y := by simp
  map_nonunit' x hx := χ.map_nonunit fun h => hx (by simpa using h.map e.toRingHom)

open Part46l4

/-- If a character is trivial on the unit kernel of the left CRT
projection, it is induced by the left quotient on all units. -/
theorem induced_left_on_units (cop : IsCoprime a b)
    (χ : MulChar (AdjoinRoot (a*b)) ℂ)
    (trivial : ∀ F : K[X], IsCoprime F (a*b) → a ∣ F-1 →
      χ (AdjoinRoot.mk (a*b) F) = 1) :
    ∃ ψ : MulChar (AdjoinRoot a) ℂ, ∀ F : K[X], IsCoprime F (a*b) →
      χ (AdjoinRoot.mk (a*b) F) = ψ (AdjoinRoot.mk a F) := by
  let e := splitResidue cop
  let θ := through e χ
  refine ⟨onLeft θ, ?_⟩
  have R (y : (AdjoinRoot b)ˣ) : onRight θ y = 1 := by
    let t : AdjoinRoot a × AdjoinRoot b := (1,(y:AdjoinRoot b))
    have ht : IsUnit t := by
      change IsUnit ((1 : AdjoinRoot a), (y:AdjoinRoot b))
      exact ⟨⟨(1,↑y),(1,↑y⁻¹),by simp,by simp⟩,rfl⟩
    obtain ⟨F, hF⟩ := AdjoinRoot.mk_surjective (e.symm t)
    have unitF : IsCoprime F (a*b) := (unit_mk_iff _ _).mp (hF ▸ ht.map e.symm.toRingHom)
    have hFa : a ∣ F-1 := by
      apply AdjoinRoot.mk_eq_mk.mp
      have he : e (AdjoinRoot.mk (a*b) F) = t := by rw [hF,e.apply_symm_apply]
      have hh := congrArg Prod.fst he
      simpa only [e, splitResidue_mk, t, map_one] using hh
    change χ (e.symm t) = 1
    rw [←hF]
    exact trivial F unitF hFa
  intro F hF
  have unitF : IsUnit (AdjoinRoot.mk (a*b) F) := (unit_mk_iff _ _).mpr hF
  have he := unitF.map e.toRingHom
  have heb : IsUnit (AdjoinRoot.mk b F) := by
    have h := he.map (MonoidHom.snd (AdjoinRoot a) (AdjoinRoot b))
    change IsUnit ((e (AdjoinRoot.mk (a*b) F)).2) at h
    dsimp only [e] at h
    rw [splitResidue_mk] at h
    exact h
  obtain ⟨y,hy⟩ := heb
  have eq : χ (AdjoinRoot.mk (a*b) F) = θ (AdjoinRoot.mk a F,AdjoinRoot.mk b F) := by
    change _ = χ (e.symm _)
    rw [←splitResidue_mk cop F]
    exact congrArg χ (e.symm_apply_apply _).symm
  rw [eq, product_value, ←hy, R y, mul_one]

/-- The polynomial kernel formulation of primitivity, before
lifting the quotient character to the polynomial monoid. -/
def PrimitiveAt (m : K[X]) (χ : MulChar (AdjoinRoot m) ℂ) : Prop :=
  ∀ d : K[X], d ∣ m → ¬ m ∣ d →
    ∃ F : K[X], IsCoprime F m ∧ d ∣ F-1 ∧ χ (AdjoinRoot.mk m F) ≠ 1

/-- Every character on a squarefree modulus descends, on units, to
a primitive character on a monic squarefree divisor. -/
theorem exists_primitive_divisor {m : K[X]} (hm : m.Monic) (hs : Squarefree m)
    (χ : MulChar (AdjoinRoot m) ℂ) :
    ∃ d : K[X], d.Monic ∧ Squarefree d ∧ d ∣ m ∧
      ∃ ψ : MulChar (AdjoinRoot d) ℂ,
        PrimitiveAt d ψ ∧ ∀ F : K[X], IsCoprime F m →
          χ (AdjoinRoot.mk m F) = ψ (AdjoinRoot.mk d F) := by
  classical
  generalize hn : m.natDegree = n
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    by_cases hp : PrimitiveAt m χ
    · exact ⟨m,hm,hs,dvd_refl _,χ,hp,fun _ _ => rfl⟩
    unfold PrimitiveAt at hp
    push Not at hp
    obtain ⟨d,hd,hproper,htr⟩ := hp
    have d0 : d ≠ 0 := by intro h; rw [h,zero_dvd_iff] at hd; exact hm.ne_zero hd
    let a := normalize d
    have am : a.Monic := Polynomial.monic_normalize d0
    have ad : a ∣ m := normalize_dvd_iff.mpr hd
    have pa : ¬m ∣ a := fun h => hproper (dvd_normalize_iff.mp h)
    have deglt : a.natDegree < n := by
      have le := natDegree_le_of_dvd ad hm.ne_zero
      by_contra! h
      have ae := eq_of_monic_of_dvd_of_natDegree_le am hm ad (by omega)
      exact pa (ae ▸ dvd_refl a)
    obtain ⟨b,rfl⟩ := ad
    have cop : IsCoprime a b := isRelPrime_iff_isCoprime.mp (squarefree_mul_iff.mp hs).1
    obtain ⟨θ, hθ⟩ := induced_left_on_units cop χ (fun F hf hfa => htr F hf (normalize_dvd_iff.mp hfa))
    obtain ⟨c,cm,cs,ca,ψ,P,eq⟩ := ih a.natDegree deglt am
      (hs.squarefree_of_dvd (dvd_mul_right a b)) θ rfl
    refine ⟨c,cm,cs,ca.trans (dvd_mul_right a b),ψ,P,fun F hf => ?_⟩
    exact (hθ F hf).trans (eq F hf.of_mul_right_left)

/-- Identification with the primitive rows of the multiplicative large
sieve. -/
theorem primitiveAt_iff {m : K[X]} [Fintype (AdjoinRoot m)]
    (χ : MulChar (AdjoinRoot m) ℂ) :
    PrimitiveAt m χ ↔ Part48b.Primitive (liftCharacter m χ) := Iff.rfl

open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Finset

/-- At degrees exceeding the modulus, no prime meets a nonunit residue,
so its character value is exactly the inducing primitive one. -/
theorem prime_values_from_primitive_divisor [Fintype K] {m : K[X]}
    (hm : m.Monic) (hs : Squarefree m) (χ : MulChar (AdjoinRoot m) ℂ) {n : ℕ}
    (hn : m.natDegree<n) :
    ∃ d : K[X], d.Monic ∧ Squarefree d ∧ d ∣ m ∧
      ∃ ψ : MulChar (AdjoinRoot d) ℂ, PrimitiveAt d ψ ∧
        ∀ P ∈ monicIrredFinsetK K n, χ (AdjoinRoot.mk m P) = ψ (AdjoinRoot.mk d P) := by
  obtain ⟨d,dm,ds,hd,ψ,hp,he⟩ := exists_primitive_divisor hm hs χ
  refine ⟨d,dm,ds,hd,ψ,hp,?_⟩
  intro P hP
  obtain ⟨_,hi,pd⟩ := mem_monicIrredFinsetK_iff.mp hP
  exact he P (hi.coprime_iff_not_dvd.mpr fun h => by
    have bad := natDegree_le_of_dvd h hm.ne_zero
    omega)

/-- Choosing an inducing character for each character of one modulus
does not identify two distinct characters. No uniqueness theorem for
the minimal conductor is needed for this injection. -/
theorem eq_of_shared_inducing_character {m d : K[X]}
    {χ₁ χ₂ : MulChar (AdjoinRoot m) ℂ} (ψ : MulChar (AdjoinRoot d) ℂ)
    (h₁ : ∀ F : K[X], IsCoprime F m → χ₁ (AdjoinRoot.mk m F) = ψ (AdjoinRoot.mk d F))
    (h₂ : ∀ F : K[X], IsCoprime F m → χ₂ (AdjoinRoot.mk m F) = ψ (AdjoinRoot.mk d F)) :
    χ₁ = χ₂ := by
  apply MulChar.ext
  intro u
  obtain ⟨F, hF⟩ := AdjoinRoot.mk_surjective (u:AdjoinRoot m)
  have cop : IsCoprime F m := (unit_mk_iff _ _).mp (hF ▸ u.isUnit)
  rw [←hF, h₁ F cop, h₂ F cop]

end SuperPolyChar2.Part52ConductorCRT

#print axioms SuperPolyChar2.Part52ConductorCRT.splitResidue_mk
#print axioms SuperPolyChar2.Part52ConductorCRT.product_value
#print axioms SuperPolyChar2.Part52ConductorCRT.induced_left_on_units
#print axioms SuperPolyChar2.Part52ConductorCRT.exists_primitive_divisor
#print axioms SuperPolyChar2.Part52ConductorCRT.prime_values_from_primitive_divisor
#print axioms SuperPolyChar2.Part52ConductorCRT.eq_of_shared_inducing_character
