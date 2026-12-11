import SuperPolyChar2.Part53RayNonrealBoundary
import SuperPolyChar2.Part53RayPrime

/-! # Fixed-character prime estimates from the strict Hayes ray radius -/
namespace SuperPolyChar2.Part53FixedRayPrime
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part53RaySeries Part53RayPolynomial Part53RayEuler Part53RayPrime
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Every fixed nonprincipal actual Hayes ray has a strict spectral
gap, with no assertion of uniformity over a growing conductor. -/
theorem strict_radius {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k→*ℂ) (non : ∃ g,chi g≠1)
    {d : ℕ} (a : Fin d→ℂ) (ha : rayPolynomial M k chi=∏ i,(1-C (a i)*X))
    (ta : ∀ n : ℕ, 1≤n → (rayWeight M k chi).trace n=-(∑ i,(a i)^n))
    (i : Fin d) : ‖a i‖ < (qK K:ℝ) := by
  by_cases h : chi^2=1
  · have real (g : Ray M k) : chi g=1 ∨ chi g= -1 := by
      have S : (chi g)^2=1 := by
        have E := congrArg (fun c : Ray M k→*ℂ => c g) h
        simpa only [MonoidHom.pow_apply,MonoidHom.one_apply] using E
      have P : (chi g-1)*(chi g+1)=0 := by linear_combination S
      rcases mul_eq_zero.mp P with h₁|h₂
      · exact Or.inl (sub_eq_zero.mp h₁)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h₂)
    exact Part53RayNonrealBoundary.actual_real_ray_strict_radius hm chi non real a ha i
  · have nc : ∃ g,(chi^2 : Ray M k→*ℂ) g≠1 := by
      by_contra! nope
      apply h
      ext g
      exact nope g
    obtain ⟨b,_,tb⟩ := ray_reciprocal_traces hm (chi^2) nc
    let D : ℝ := 1+(d:ℝ)+((rayPolynomial M k (chi^2)).natDegree:ℝ)
    have D1 : 1≤D := by dsimp [D]; linarith [Nat.cast_nonneg (α:=ℝ) d, Nat.cast_nonneg (α:=ℝ) (rayPolynomial M k (chi^2)).natDegree]
    have hd : (d:ℝ)≤D := by dsimp [D]; linarith [Nat.cast_nonneg (α:=ℝ) d, Nat.cast_nonneg (α:=ℝ) (rayPolynomial M k (chi^2)).natDegree]
    have he : ((rayPolynomial M k (chi^2)).natDegree:ℝ)≤D := by dsimp [D]; linarith [Nat.cast_nonneg (α:=ℝ) d, Nat.cast_nonneg (α:=ℝ) (rayPolynomial M k (chi^2)).natDegree]
    have B := Part53RayGap.no_exception_of_square_nonprincipal hm chi a b ta tb D1 hd he i
    apply B.trans_lt
    have q0 : 0<(qK K:ℝ) := qK_cast_pos
    have hD : 0<D := zero_lt_one.trans_le D1
    apply mul_lt_of_lt_one_right q0
    exact sub_lt_self _ (by positivity)

/-- The strict radius yields an actual fixed-ray prime counting error:
a geometric term and the elementary proper prime powers. -/
theorem fixed_nonprincipal_prime_bound {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k→*ℂ) (non : ∃ g,chi g≠1) :
    ∃ R : ℝ, 0 ≤ R ∧ R<(qK K:ℝ) ∧ ∀ n : ℕ, 0<n →
      ‖(n:ℂ)*(∑ P∈monicIrredFinsetK K n,valueOnMonics (rayWeight M k chi) P)‖ ≤
        ((rayPolynomial M k chi).natDegree:ℝ)*R^n+(n:ℝ)*(Real.sqrt (qK K))^n := by
  obtain ⟨a,ha,ta⟩ := ray_reciprocal_traces hm chi non
  let S : Finset ℝ := insert 0 (univ.image (fun i=>‖a i‖))
  have hS : S.Nonempty := ⟨0,mem_insert_self _ _⟩
  let R := S.max' hS
  have spec : ∀ r∈S, r<(qK K:ℝ) := by
    intro r hr
    rcases mem_insert.mp hr with z|z
    · rw [z]; exact qK_cast_pos
    · obtain ⟨i,_,eq⟩ := mem_image.mp z
      rw [←eq]
      exact strict_radius hm chi non a ha ta i
  have R0 : 0≤R := le_max' S _ (mem_insert_self _ _)
  have Rt : R<(qK K:ℝ) := spec _ (max'_mem S hS)
  refine ⟨R,R0,Rt,fun n hn=>?_⟩
  have b : ∀ i ∉ (∅ : Finset (Fin (rayPolynomial M k chi).natDegree)), ‖a i‖≤R :=
    fun i _ => le_max' S _ (mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  simpa only [sum_empty,add_zero,sdiff_empty,card_univ,Fintype.card_fin] using
    ray_prime_exceptional_error hm chi a ∅ ta b hn

end
end SuperPolyChar2.Part53FixedRayPrime
#print axioms SuperPolyChar2.Part53FixedRayPrime.strict_radius
#print axioms SuperPolyChar2.Part53FixedRayPrime.fixed_nonprincipal_prime_bound

