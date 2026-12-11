import SuperPolyChar2.Part53RayExceptionTransport
import SuperPolyChar2.Part53RayNonrealGap

/-! # The actual near-edge exception has one cross-modulus ray class -/
namespace SuperPolyChar2.Part53RayExceptionActual
open Polynomial Char2Chowla.Part27a1
open Part53RayEuler Part53RaySeries Part53RayPolynomial Part53RayTransport
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
private theorem degree_bound {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k→*ℂ) (non : ∃ g,chi g≠1) :
    (rayPolynomial M k chi).natDegree ≤ M.natDegree+k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_rayPolynomial hm chi non]
  exact coefficient_zero hm (by omega) chi non

/-- An actual near-edge reciprocal root forces both the nonprincipal
character and the target root to be real. -/
theorem exception_forces_real {M : K[X]} (hm : M.Monic) {k D : ℕ}
    (D1 : 1≤D) (budget : M.natDegree+k≤D)
    (chi : Ray M k→*ℂ) (non : ∃ g,chi g≠1)
    (a : Fin (rayPolynomial M k chi).natDegree→ℂ)
    (ta : ∀ n : ℕ, 1≤n → (rayWeight M k chi).trace n=-(∑ i,(a i)^n))
    (i : Fin (rayPolynomial M k chi).natDegree)
    (hit : (qK K:ℝ)*(1-1/(100000*(D:ℝ)))<‖a i‖) :
    (∀ g,chi g=1 ∨ chi g= -1) ∧
      ∃ s : ℂ, (s=1 ∨ s= -1) ∧ s*a i=(‖a i‖:ℂ) := by
  have Dreal : (1:ℝ)≤D := by exact_mod_cast D1
  have A : ((rayPolynomial M k chi).natDegree:ℝ)≤D :=
    by exact_mod_cast (degree_bound hm chi non).trans budget
  have sq : chi^2=1 := by
    by_contra ne
    have nc : ∃ g,(chi^2 : Ray M k→*ℂ) g≠1 := by
      by_contra! all
      apply ne
      ext g
      exact all g
    obtain ⟨b,_,tb⟩ := ray_reciprocal_traces hm (chi^2) nc
    have B : ((rayPolynomial M k (chi^2)).natDegree:ℝ)≤D :=
      by exact_mod_cast (degree_bound hm (chi^2) nc).trans budget
    exact (not_lt_of_ge
      (Part53RayGap.no_exception_of_square_nonprincipal hm chi a b ta tb Dreal A B i)) hit
  have real (g : Ray M k) : chi g=1 ∨ chi g= -1 := by
    have E := congrArg (fun c : Ray M k→*ℂ => c g) sq
    have P : (chi g)^2=1 := by simpa only [MonoidHom.pow_apply,MonoidHom.one_apply] using E
    have z : (chi g-1)*(chi g+1)=0 := by linear_combination P
    exact (mul_eq_zero.mp z).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  refine ⟨real,?_⟩
  have im := Part53RayNonrealGap.near_boundary_root_real hm chi real a ta Dreal A i hit
  have re : ((a i).re:ℂ)=a i := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using im.symm
  by_cases pos : 0≤(a i).re
  · exact ⟨1,Or.inl rfl,by rw [←re,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos]⟩
  · exact ⟨-1,Or.inr rfl,by rw [←re,neg_one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (lt_of_not_ge pos),Complex.ofReal_neg]⟩

/-- No reality conditions are required of the two input rays. Both
are supplied by the actual quantitative near-edge theorem. -/
theorem actual_cross_modulus_exception_unique {m₁ m₂ : K[X]} (hm₁ : m₁.Monic) (hm₂ : m₂.Monic)
    {k₁ k₂ D : ℕ} (D1 : 1≤D)
    (w₁ : m₁.natDegree+k₁≤D) (w₂ : m₂.natDegree+k₂≤D)
    (chi : Ray m₁ k₁→*ℂ) (eta : Ray m₂ k₂→*ℂ)
    (nc : ∃ g,chi g≠1) (ne : ∃ g,eta g≠1)
    (a : Fin (rayPolynomial m₁ k₁ chi).natDegree→ℂ)
    (b : Fin (rayPolynomial m₂ k₂ eta).natDegree→ℂ)
    (ta : ∀ n : ℕ, 1≤n → (rayWeight m₁ k₁ chi).trace n=-(∑ i,(a i)^n))
    (tb : ∀ n : ℕ, 1≤n → (rayWeight m₂ k₂ eta).trace n=-(∑ j,(b j)^n))
    (i : Fin (rayPolynomial m₁ k₁ chi).natDegree) (j : Fin (rayPolynomial m₂ k₂ eta).natDegree)
    (an : (qK K:ℝ)*(1-1/(100000*(D:ℝ)))<‖a i‖)
    (bn : (qK K:ℝ)*(1-1/(100000*(D:ℝ)))<‖b j‖) :
    pull (dvd_mul_right m₁ m₂) (Nat.le_max_left k₁ k₂) chi =
      pull (dvd_mul_left m₂ m₁) (Nat.le_max_right k₁ k₂) eta := by
  obtain ⟨rc,s,hs,ar⟩ := exception_forces_real hm₁ D1 w₁ chi nc a ta i an
  obtain ⟨re,t,ht,br⟩ := exception_forces_real hm₂ D1 w₂ eta ne b tb j bn
  exact Part53RayExceptionTransport.cross_modulus_exception_unique hm₁ hm₂
    D1 w₁ w₂ chi eta nc ne rc re a b ta tb s t hs ht i j ar br an bn

end
end SuperPolyChar2.Part53RayExceptionActual
#print axioms SuperPolyChar2.Part53RayExceptionActual.exception_forces_real
#print axioms SuperPolyChar2.Part53RayExceptionActual.actual_cross_modulus_exception_unique

