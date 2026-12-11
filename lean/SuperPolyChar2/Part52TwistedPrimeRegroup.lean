import SuperPolyChar2.Part52PrimeRegroup

/-! # Squarefree conductor regrouping with a common prime weight -/
namespace SuperPolyChar2.Part52TwistedPrimeRegroup
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46l4 Part47e Part48b Part52ConductorCRT Part52PrimeRegroup
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

noncomputable def twistedNorm {k : ℕ} (n : ℕ) (w : K[X]→ℂ)
    (i : ConductorRows K k) : ℝ :=
  ‖∑ P∈monicIrredFinsetK K n, inducingValue i P*w P‖

omit [Fintype K] in
private theorem positive_inducing_degree {m d : K[X]} (dm : d.Monic)
    {χ : MulChar (AdjoinRoot m) ℂ} (hχ : χ ≠ 1)
    (ψ : MulChar (AdjoinRoot d) ℂ)
    (eq : ∀ F : K[X], IsCoprime F m → χ (AdjoinRoot.mk m F) = ψ (AdjoinRoot.mk d F)) :
    0 < d.natDegree := by
  by_contra! h
  have one : d=1 := eq_one_of_monic_natDegree_zero dm (by omega)
  subst d
  apply hχ
  apply MulChar.ext
  intro u
  obtain ⟨F,hF⟩ := AdjoinRoot.mk_surjective (u:AdjoinRoot m)
  have hu := (unit_mk_iff m F).mp (hF ▸ u.isUnit)
  rw [←hF, eq F hu]
  have he : AdjoinRoot.mk (1:K[X]) F = AdjoinRoot.mk 1 1 :=
    AdjoinRoot.mk_eq_mk.mpr (one_dvd _)
  rw [he,map_one,map_one]
  have h1 : (1 : MulChar (AdjoinRoot m) ℂ) (u:AdjoinRoot m) = 1 := MulChar.one_apply u.isUnit
  rw [hF,h1]

/-- For each squarefree modulus, replace every nonprincipal character
by its chosen primitive inducing pair without multiplicity. -/
theorem twisted_modulus_regroup {k n : ℕ} (m : SquarefreeModuli K k) (hn : k<n)
    (w : K[X]→ℂ) (adm : K[X]→Prop)
    (inherit : ∀ d, d∣m.1.1 → adm d) :
    (∑ χ : {χ : MulChar (AdjoinRoot m.1.1) ℂ // χ ≠ 1},
      ‖∑ P ∈ monicIrredFinsetK K n, χ.1 (AdjoinRoot.mk m.1.1 P)*w P‖) ≤
    ∑ i ∈ (univ : Finset (ConductorRows K k)).filter
        (fun i => 0 < (i.1 : ℕ) ∧ conductor i ∣ m.1.1 ∧ adm (conductor i)), twistedNorm n w i := by
  classical
  let M := m.1.1
  let C := {χ : MulChar (AdjoinRoot M) ℂ // χ ≠ 1}
  have create (χ : C) : ∃ i : ConductorRows K k,
      (0 < (i.1 : ℕ) ∧ conductor i ∣ M) ∧
      ∀ F : K[X], IsCoprime F M → χ.1 (AdjoinRoot.mk M F) = inducingValue i F := by
    obtain ⟨d,dm,ds,hd,ψ,hp,eq⟩ := exists_primitive_divisor m.1.2.1 m.2 χ.1
    have deg : d.natDegree≤k := (natDegree_le_of_dvd hd m.1.2.1.ne_zero).trans_eq m.1.2.2
    let j : Fin (k+1) := ⟨d.natDegree,by omega⟩
    let dd : SquarefreeModuli K j.val := ⟨⟨d,dm,rfl⟩,ds⟩
    let i : ConductorRows K k := ⟨j,⟨dd,⟨ψ,(@primitiveAt_iff K _ d (residueFintype dm) ψ).mp hp⟩⟩⟩
    exact ⟨i,⟨positive_inducing_degree dm χ.2 ψ eq,hd⟩,eq⟩
  choose e he eq using create
  have inj : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    have hy := eq y
    rw [←h] at hy
    exact eq_of_shared_inducing_character (e x).2.2.1 (eq x) hy
  have val (χ : C) :
      ‖∑ P ∈ monicIrredFinsetK K n, χ.1 (AdjoinRoot.mk M P)*w P‖ = twistedNorm n w (e χ) := by
    unfold twistedNorm
    congr 1
    apply sum_congr rfl
    intro P hP
    obtain ⟨_,hp,pd⟩ := mem_monicIrredFinsetK_iff.mp hP
    apply congrArg (fun z : ℂ => z*w P)
    exact eq χ P (hp.coprime_iff_not_dvd.mpr fun d => by
      have bad := natDegree_le_of_dvd d m.1.2.1.ne_zero
      have mk : M.natDegree=k := m.1.2.2
      omega)
  calc
    _ = ∑ i ∈ (univ : Finset C).image e, twistedNorm n w i := by
      rw [sum_image inj.injOn]
      exact sum_congr rfl (fun χ _ => val χ)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨χ,_,rfl⟩ := mem_image.mp hi
        exact mem_filter.mpr ⟨mem_univ _, (he χ).1,(he χ).2,inherit _ (he χ).2⟩
      · intro i _ _
        exact norm_nonneg _

variable [CharP K 2]

/-- Uniform conductor regrouping on the moduli coprime to a fixed
auxiliary polynomial. The same reciprocal-totient cap suffices. -/
theorem twisted_degree_regroup {k n : ℕ} (hn : k<n) (g : K[X]) (w : K[X]→ℂ) :
    (∑ m∈(univ : Finset (SquarefreeModuli K k)).filter (fun m => IsCoprime g m.1.1),
      (residueUnitCount m.1.1:ℝ)⁻¹ *
      ∑ χ : {χ : MulChar (AdjoinRoot m.1.1) ℂ // χ ≠ 1},
        ‖∑ P∈monicIrredFinsetK K n, χ.1 (AdjoinRoot.mk m.1.1 P)*w P‖) ≤
    Real.exp 3 * ∑ i∈(univ : Finset (ConductorRows K k)).filter
      (fun i => 0<(i.1:ℕ) ∧ IsCoprime g (conductor i)),
      (residueUnitCount (conductor i):ℝ)⁻¹ * twistedNorm n w i := by
  let A := (univ : Finset (ConductorRows K k)).filter
    (fun i => 0<(i.1:ℕ) ∧ IsCoprime g (conductor i))
  let B := (univ : Finset (SquarefreeModuli K k)).filter (fun m => IsCoprime g m.1.1)
  let W (m : SquarefreeModuli K k) := (residueUnitCount m.1.1:ℝ)⁻¹
  have H (m : SquarefreeModuli K k) (hm : m∈B) :
      (∑ χ : {χ : MulChar (AdjoinRoot m.1.1) ℂ // χ ≠ 1},
       ‖∑ P∈monicIrredFinsetK K n, χ.1 (AdjoinRoot.mk m.1.1 P)*w P‖) ≤
        ∑ i∈A.filter (fun i => conductor i∣m.1.1), twistedNorm n w i := by
    have cop := (mem_filter.mp hm).2
    have H := twisted_modulus_regroup m hn w (fun d => IsCoprime g d)
      (fun d hd => by
        obtain ⟨b,hb⟩ := hd
        rw [hb] at cop
        exact (IsCoprime.mul_right_iff.mp cop).1)
    simpa only [A,filter_filter,and_assoc,and_left_comm,and_comm] using H
  calc
    _ ≤ ∑ m∈B, W m * ∑ i∈A.filter (fun i => conductor i∣m.1.1), twistedNorm n w i :=
      sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (H m hm) (by positivity)
    _ = ∑ i∈A, (∑ m∈B.filter (fun m => conductor i∣m.1.1), W m)*twistedNorm n w i := by
      simp only [sum_filter, mul_sum, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro m _
      split_ifs <;> simp
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply le_trans _ (cofactor_mass i)
      apply sum_le_sum_of_subset_of_nonneg
      · exact filter_subset_filter _ (subset_univ B)
      · intro m _ _
        positivity

end SuperPolyChar2.Part52TwistedPrimeRegroup
#print axioms SuperPolyChar2.Part52TwistedPrimeRegroup.twisted_modulus_regroup

#print axioms SuperPolyChar2.Part52TwistedPrimeRegroup.twisted_degree_regroup
