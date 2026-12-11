import SuperPolyChar2.Part56NativeInfinity
import SuperPolyChar2.Part56KloostermanCurve

/-! # Concrete projective degree equals the Kloosterman cubic point count -/
namespace SuperPolyChar2.Part56NativeDegreePointCount

open Finset Char2Chowla.Part27a1 Part56KloostermanCurve
open Part56NativeDegreeAggregate Part56NativeInfinity
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def fibre (a c : K) : ℕ :=
  (univ.filter (fun y : K => y^2+a*y=a^3+c)).card

theorem zero_fibre (c : K) : fibre 0 c = 1 := by
  let b := (frobEquivK (K:=K)).symm c
  have b2 : b^2 = c := (frobEquivK (K:=K)).apply_symm_apply c
  have E : (univ.filter (fun y : K=>y^2+(0:K)*y=(0:K)^3+c))={b} := by
    ext y
    simp only [mem_filter,mem_univ,true_and,zero_mul,add_zero,zero_pow (by decide:(3:ℕ)≠0),
      zero_add,mem_singleton,←b2]
    exact ⟨fun h => (frobEquivK (K:=K)).injective (show frobEquivK y=frobEquivK b from h), fun h => h ▸ rfl⟩
  rw [fibre,E,card_singleton]

theorem nonzero_fibre (a c : K) (ha : a ≠ 0) :
    fibre a c = if trK (a+c/a^2)=0 then 2 else 0 := by
  let t := a+c/a^2
  have eq (z : K) : (a*z)^2+a*(a*z)=a^3+c ↔ z^2+z=t := by
    have f : a^2*t = a^3+c := by dsimp [t]; field_simp
    have g : (a*z)^2+a*(a*z)=a^2*(z^2+z) := by ring
    rw [g,←f,mul_right_inj' (pow_ne_zero 2 ha)]
  have E : {z : K // z^2+z=t} ≃ {y : K // y^2+a*y=a^3+c} :=
    { toFun := fun z => ⟨a*z.val,(eq _).mpr z.property⟩
      invFun := fun y => ⟨y.val/a,(eq _).mp (by
        have H : a*(y.val/a)=y.val := by field_simp
        rw [H]
        exact y.property)⟩
      left_inv := fun z => Subtype.ext (by field_simp)
      right_inv := fun y => Subtype.ext (by field_simp) }
  have h := Fintype.card_congr E
  simp only [Fintype.card_subtype] at h
  rw [fibre,←h,as_fibre_card]

theorem trace_test (r : ℕ) (hq : Fintype.card K=2^(r+1)) (x : K) :
    (∑ i ∈ range (r+1), x^(2^i))=1 ↔ trK x=1 := by
  have Q : Fintype.card K=2^rankK K := qK_eq_two_pow_rankK
  have R : rankK K=r+1 := (pow_right_injective₀ (by decide : (0:ℕ) < 2)
    (by decide : (2:ℕ) ≠ 1)) (Q.symm.trans hq)
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  rw [←R,←algebraMap_trK_eq_sum_pow,←map_one (algebraMap (ZMod 2) K)]
  exact (FaithfulSMul.algebraMap_injective (ZMod 2) K).eq_iff

/-- Nonzero abscissae either contribute a two-point fibre or cancel
a double denominator factor. Zero contributes one to each. -/
theorem cancellation_plus_fibre (c : K) (r : ℕ)
    (hq : Fintype.card K=2^(r+1)) (a : K) :
    cancelMass c r a + fibre a c = 2 := by
  by_cases a0 : a=0
  · subst a
    simp [cancelMass,zero_fibre]
  · rw [cancelMass,ite_eq_right a0,trace_test r hq,nonzero_fibre a c a0]
    rcases (by decide : ∀ t : ZMod 2,t=0 ∨ t=1) (trK (a+c/a^2)) with h|h <;> simp [h]

/-- The actual concrete RatFunc quotient has projective degree equal
to the cardinality of the Kloosterman cubic over the base field. -/
theorem projective_degree_eq_ellipticCount (c : K) (hc : c ≠ 0) (r : ℕ)
    (hq : Fintype.card K=2^(r+1)) :
    max (frobRational c r).num.natDegree (frobRational c r).denom.natDegree =
      ellipticCount c := by
  have H : (∑ a : K, cancelMass c r a)+(∑ a : K, fibre a c)=2*Fintype.card K := by
    rw [←sum_add_distrib]
    simp only [cancellation_plus_fibre c r hq,sum_const,card_univ,nsmul_eq_mul,Nat.mul_comm]
    rfl
  rw [projective_degree_formula c hc r hq]
  change 2*Fintype.card K - (∑ a : K, cancelMass c r a) + 1 = 1+∑ a : K, fibre a c
  omega

end SuperPolyChar2.Part56NativeDegreePointCount
#print axioms SuperPolyChar2.Part56NativeDegreePointCount.projective_degree_eq_ellipticCount