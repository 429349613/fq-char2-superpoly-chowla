import SuperPolyChar2.Part52ConductorCRT
import SuperPolyChar2.Part52PrimeConductorLayers

/-! # Regrouping squarefree character sums by inducing conductor -/

namespace SuperPolyChar2.Part52PrimeRegroup

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46l4 Part47e Part48b Part52ConductorCRT
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

abbrev ConductorRows (K : Type*) [Field K] [Fintype K] (k : ℕ) :=
  Σ r : Fin (k+1), SquarefreeRows K r.val

def conductor {k : ℕ} (i : ConductorRows K k) : K[X] := i.2.1.1.1

noncomputable def inducingValue {k : ℕ} (i : ConductorRows K k) (F : K[X]) : ℂ :=
  i.2.2.1 (AdjoinRoot.mk (conductor i) F)

noncomputable def primeNorm {k : ℕ} (n : ℕ) (i : ConductorRows K k) : ℝ :=
  ‖∑ P ∈ monicIrredFinsetK K n, inducingValue i P‖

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
theorem fixed_modulus_regroup {k n : ℕ} (m : SquarefreeModuli K k) (hn : k<n) :
    (∑ χ : {χ : MulChar (AdjoinRoot m.1.1) ℂ // χ ≠ 1},
      ‖∑ P ∈ monicIrredFinsetK K n, χ.1 (AdjoinRoot.mk m.1.1 P)‖) ≤
    ∑ i ∈ (univ : Finset (ConductorRows K k)).filter
        (fun i => 0 < (i.1 : ℕ) ∧ conductor i ∣ m.1.1), primeNorm n i := by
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
      ‖∑ P ∈ monicIrredFinsetK K n, χ.1 (AdjoinRoot.mk M P)‖ = primeNorm n (e χ) := by
    unfold primeNorm
    congr 1
    apply sum_congr rfl
    intro P hP
    obtain ⟨_,hp,pd⟩ := mem_monicIrredFinsetK_iff.mp hP
    exact eq χ P (hp.coprime_iff_not_dvd.mpr fun d => by
      have bad := natDegree_le_of_dvd d m.1.2.1.ne_zero
      have mk : M.natDegree=k := m.1.2.2
      omega)
  calc
    _ = ∑ i ∈ (univ : Finset C).image e, primeNorm n i := by
      rw [sum_image inj.injOn]
      exact sum_congr rfl (fun χ _ => val χ)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨χ,_,rfl⟩ := mem_image.mp hi
        exact mem_filter.mpr ⟨mem_univ _,he χ⟩
      · intro i _ _
        exact norm_nonneg _

variable [CharP K 2]

/-- Fixing an inducing conductor leaves at most one modulus for each
monic cofactor, whose total reciprocal totient is bounded. -/
theorem cofactor_mass {k : ℕ} (i : ConductorRows K k) :
    (∑ m ∈ (univ : Finset (SquarefreeModuli K k)).filter
         (fun m => conductor i ∣ m.1.1), (residueUnitCount m.1.1:ℝ)⁻¹) ≤
      Real.exp 3 * (residueUnitCount (conductor i):ℝ)⁻¹ := by
  classical
  let d := conductor i
  let L := k-i.1.1
  let S := (univ : Finset (SquarefreeModuli K k)).filter (fun m => d ∣ m.1.1)
  have dm : d.Monic := i.2.1.1.2.1
  have dd : d.natDegree=i.1.1 := i.2.1.1.2.2
  have create (m : S) : ∃ b : MonicDegK K L,
      m.1.1.1=d*b.1 ∧ IsCoprime d b.1 := by
    obtain ⟨b,eq⟩ := (mem_filter.mp m.2).2
    have bm : b.Monic := dm.of_mul_monic_left (eq ▸ m.1.1.2.1)
    have bd : b.natDegree=L := by
      have h := m.1.1.2.2
      rw [eq,dm.natDegree_mul bm,dd] at h
      dsimp [L]; omega
    have sf : Squarefree (d*b) := eq ▸ m.1.2
    exact ⟨⟨b,bm,bd⟩,eq,isRelPrime_iff_isCoprime.mp (squarefree_mul_iff.mp sf).1⟩
  choose b hb hc using create
  have inj : Function.Injective b := by
    intro m m' e
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rw [hb m,hb m',e]
  let T := S.attach.image b
  have cop (c : MonicDegK K L) (h : c∈T) : IsCoprime d c.1 := by
    obtain ⟨m,_,rfl⟩ := mem_image.mp h
    exact hc m
  have cap := Part48e.conductor_weight_layer dm L T cop
  have φ := Part48e.totient_pos dm
  have hs : (∑ m ∈ S, (residueUnitCount m.1.1:ℝ)⁻¹) =
      ∑ c ∈ T, (residueUnitCount (d*c.1):ℝ)⁻¹ := by
    unfold T
    rw [sum_image inj.injOn, ←sum_attach S]
    exact sum_congr rfl (fun m _ => by rw [hb m])
  change (∑ m ∈ S, (residueUnitCount m.1.1:ℝ)⁻¹) ≤ _
  rw [hs, ←div_eq_mul_inv]
  apply (le_div_iff₀ φ).mpr
  rw [sum_mul]
  simpa only [div_eq_mul_inv,mul_comm] using cap

/-- The fixed-modulus reduction can be summed over every squarefree
modulus of the given degree; the factor on the right is independent of
the inducing character. -/
theorem fixed_degree_regroup {k n : ℕ} (hn : k<n) :
    (∑ m : SquarefreeModuli K k, (residueUnitCount m.1.1:ℝ)⁻¹ *
      ∑ χ : {χ : MulChar (AdjoinRoot m.1.1) ℂ // χ ≠ 1},
        ‖∑ P ∈ monicIrredFinsetK K n, χ.1 (AdjoinRoot.mk m.1.1 P)‖) ≤
    Real.exp 3 * ∑ i ∈ (univ : Finset (ConductorRows K k)).filter (fun i => 0 < (i.1 : ℕ)),
      (residueUnitCount (conductor i):ℝ)⁻¹ * primeNorm n i := by
  classical
  let A := (univ : Finset (ConductorRows K k)).filter (fun i => 0 < (i.1 : ℕ))
  let B (i : ConductorRows K k) := (univ : Finset (SquarefreeModuli K k)).filter
    (fun m => conductor i ∣ m.1.1)
  let w (m : SquarefreeModuli K k) := (residueUnitCount m.1.1:ℝ)⁻¹
  have reindex :
      (∑ m : SquarefreeModuli K k, w m *
        ∑ i ∈ univ.filter (fun i : ConductorRows K k => 0 < (i.1 : ℕ) ∧ conductor i ∣ m.1.1),
          primeNorm n i) =
        ∑ i ∈ A, (∑ m ∈ B i, w m)*primeNorm n i := by
    simp only [A,B,sum_filter,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    by_cases hp : 0 < (i.1 : ℕ)
    · rw [ite_eq_left hp]
      apply sum_congr rfl
      intro m _
      by_cases hd : conductor i ∣ m.1.1 <;> simp [hp,hd]
    · simp [hp]
  calc
    _ ≤ ∑ m : SquarefreeModuli K k, w m *
        ∑ i ∈ univ.filter (fun i : ConductorRows K k => 0 < (i.1 : ℕ) ∧ conductor i ∣ m.1.1),
          primeNorm n i :=
      sum_le_sum (fun m _ => mul_le_mul_of_nonneg_left (fixed_modulus_regroup m hn) (by positivity))
    _ = _ := reindex
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (cofactor_mass i) (norm_nonneg _)

end SuperPolyChar2.Part52PrimeRegroup

#print axioms SuperPolyChar2.Part52PrimeRegroup.fixed_modulus_regroup
#print axioms SuperPolyChar2.Part52PrimeRegroup.cofactor_mass
#print axioms SuperPolyChar2.Part52PrimeRegroup.fixed_degree_regroup
