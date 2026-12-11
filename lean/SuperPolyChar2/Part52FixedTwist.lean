import SuperPolyChar2.Part52ConductorCRT
import SuperPolyChar2.Part52RootGapArithmetic
import SuperPolyChar2.Part47kCharacterTypeI

/-! # A fixed polynomial character twist of a squarefree conductor -/
namespace SuperPolyChar2.Part52FixedTwist
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part46l4 Part47c Part47k Part52ConductorCRT Part52RootGapArithmetic
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
/-- Choose a unit representative in the product that is one on the
fixed factor and prescribed on the variable factor. -/
theorem lift_unit {g f F : K[X]} (cop : IsCoprime g f) (hF : IsCoprime F f) :
    ∃ H : K[X], IsCoprime H (g*f) ∧ g∣H-1 ∧ f∣H-F := by
  let e := splitResidue cop
  let t : AdjoinRoot g × AdjoinRoot f := (1,AdjoinRoot.mk f F)
  have ht : IsUnit t := by
    obtain ⟨y,hy⟩ := (unit_mk_iff f F).mpr hF
    change IsUnit ((1 : AdjoinRoot g), AdjoinRoot.mk f F)
    rw [←hy]
    exact ⟨⟨(1,↑y),(1,↑y⁻¹),by simp,by simp⟩,rfl⟩
  obtain ⟨H,hH⟩ := AdjoinRoot.mk_surjective (e.symm t)
  have hu : IsCoprime H (g*f) := (unit_mk_iff _ _).mp (hH ▸ ht.map e.symm.toRingHom)
  have he : e (AdjoinRoot.mk (g*f) H)=t := by rw [hH,e.apply_symm_apply]
  refine ⟨H,hu,AdjoinRoot.mk_eq_mk.mp ?_,AdjoinRoot.mk_eq_mk.mp ?_⟩
  · simpa only [e,splitResidue_mk,t,map_one] using congrArg Prod.fst he
  · simpa only [e,splitResidue_mk,t] using congrArg Prod.snd he

omit [Fintype K] [CharP K 2] in
/-- A fixed character cannot make a nonprincipal square on a coprime
variable factor principal. -/
theorem product_square_nonprincipal {g f : K[X]} (cop : IsCoprime g f)
    (χ : PolynomialCharacter f) (ψ : PolynomialCharacter g)
    (hχ2 : ¬ (Part46l.sqChar χ).IsPrincipal) :
    ¬(Part46l.sqChar (productCharacter χ ψ)).IsPrincipal := by
  intro H
  apply hχ2
  intro F hF
  obtain ⟨P,hp,hg,hf⟩ := lift_unit cop hF
  have h := H P hp
  change (χ.value P*ψ.value P)^2=1 at h
  rw [ψ.periodic P 1 hg,map_one,mul_one,χ.periodic P F hf] at h
  exact h

omit [Fintype K] [CharP K 2] in
theorem product_nonprincipal {g f : K[X]} (cop : IsCoprime g f)
    (χ : PolynomialCharacter f) (ψ : PolynomialCharacter g)
    (hχ : ¬χ.IsPrincipal) :
    ¬(productCharacter χ ψ).IsPrincipal := by
  intro H
  apply hχ
  intro F hF
  obtain ⟨P,hp,hg,hf⟩ := lift_unit cop hF
  have h := H P hp
  change χ.value P*ψ.value P=1 at h
  rw [ψ.periodic P 1 hg,map_one,mul_one,χ.periodic P F hf] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- The low-conductor root gap with an arbitrary coprime fixed
twist. Only the variable conductor must be squarefree. -/
theorem low_conductor_prime_bound {g f : K[X]}
    (gm : g.Monic) (fm : f.Monic) (fs : Squarefree f) (cop : IsCoprime g f)
    (mpos : 0<(g*f).natDegree)
    (χ : PolynomialCharacter f) (ψ : PolynomialCharacter g)
    (hχ : ¬χ.IsPrincipal) {n : ℕ} (hn : 0<n) :
    (n:ℝ)*‖∑ P∈monicIrredFinsetK K n,
      (productCharacter χ ψ).value P‖ ≤
      ((g*f).natDegree:ℝ) * ((qK K:ℝ)*
        (1-1/(112*((g*f).natDegree:ℝ))))^n +
        (n:ℝ)*(Real.sqrt (qK K))^n :=
  prime_trace_bound_of_square_nonprincipal (gm.mul fm) mpos (productCharacter χ ψ)
    (product_nonprincipal cop χ ψ hχ)
    (product_square_nonprincipal cop χ ψ (square_nonprincipal fm fs χ hχ)) hn

end SuperPolyChar2.Part52FixedTwist
#print axioms SuperPolyChar2.Part52FixedTwist.low_conductor_prime_bound
