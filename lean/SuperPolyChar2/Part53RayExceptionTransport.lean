import SuperPolyChar2.Part53RayRootTransport
import SuperPolyChar2.Part53RayPairLog

/-! # Cross-modulus uniqueness of an exceptional real Hayes character -/
namespace SuperPolyChar2.Part53RayExceptionTransport
open Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part53RaySeries Part53RayPolynomial Part53RayEuler Part53RayTransport
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
private theorem ray_degree_bound {m : K[X]} (hm : m.Monic) {k : ℕ}
    (chi : Ray m k→*ℂ) (non : ∃ g,chi g≠1) :
    (rayPolynomial m k chi).natDegree ≤ m.natDegree+k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_rayPolynomial hm chi non]
  exact coefficient_zero hm (by omega) chi non

/-- Two real nonprincipal rays in the same conductor window with
real near-edge reciprocal roots must have the same pullback to the
product finite modulus and the maximum infinity depth. -/
theorem cross_modulus_exception_unique {m₁ m₂ : K[X]} (hm₁ : m₁.Monic) (hm₂ : m₂.Monic)
    {k₁ k₂ D : ℕ} (D1 : 1≤D)
    (w₁ : m₁.natDegree+k₁≤D) (w₂ : m₂.natDegree+k₂≤D)
    (chi : Ray m₁ k₁→*ℂ) (eta : Ray m₂ k₂→*ℂ)
    (nc : ∃ g,chi g≠1) (ne : ∃ g,eta g≠1)
    (rc : ∀ g,chi g=1 ∨ chi g= -1) (re : ∀ g,eta g=1 ∨ eta g= -1)
    {d e : ℕ} (a : Fin d→ℂ) (b : Fin e→ℂ)
    (ta : ∀ n : ℕ, 1≤n → (rayWeight m₁ k₁ chi).trace n=-(∑ i,(a i)^n))
    (tb : ∀ n : ℕ, 1≤n → (rayWeight m₂ k₂ eta).trace n=-(∑ j,(b j)^n))
    (s t : ℂ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1)
    (i : Fin d) (j : Fin e)
    (ar : s*a i=(‖a i‖:ℂ)) (br : t*b j=(‖b j‖:ℂ))
    (an : (qK K:ℝ)*(1-1/(100000*(D:ℝ)))<‖a i‖)
    (bn : (qK K:ℝ)*(1-1/(100000*(D:ℝ)))<‖b j‖) :
    pull (dvd_mul_right m₁ m₂) (Nat.le_max_left k₁ k₂) chi =
      pull (dvd_mul_left m₂ m₁) (Nat.le_max_right k₁ k₂) eta := by
  let M := m₁*m₂
  let l := max k₁ k₂
  have hM : M.Monic := hm₁.mul hm₂
  let c := pull (dvd_mul_right m₁ m₂) (Nat.le_max_left k₁ k₂) chi
  let f := pull (dvd_mul_left m₂ m₁) (Nat.le_max_right k₁ k₂) eta
  change c=f
  by_contra distinct
  have ec : ∃ g,c g≠1 := by
    obtain ⟨g,hg⟩ := nc
    obtain ⟨G,hG⟩ := rayReduce_surjective hM (dvd_mul_right m₁ m₂) (Nat.le_max_left k₁ k₂) g
    exact ⟨G,by dsimp [c,pull]; rwa [hG]⟩
  have ef : ∃ g,f g≠1 := by
    obtain ⟨g,hg⟩ := ne
    obtain ⟨G,hG⟩ := rayReduce_surjective hM (dvd_mul_left m₂ m₁) (Nat.le_max_right k₁ k₂) g
    exact ⟨G,by dsimp [f,pull]; rwa [hG]⟩
  have rC (g : Ray M l) : c g=1 ∨ c g= -1 := rc _
  have rF (g : Ray M l) : f g=1 ∨ f g= -1 := re _
  have ep : ∃ g,(c*f) g≠1 := by
    by_contra! hh
    apply distinct
    ext g
    have h := hh g
    change c g*f g=1 at h
    rcases rC g with hc|hc <;> rcases rF g with hf|hf <;> simp_all
  obtain ⟨aa,_,taa⟩ := ray_reciprocal_traces hM c ec
  obtain ⟨bb,_,tbb⟩ := ray_reciprocal_traces hM f ef
  obtain ⟨cc,_,tcc⟩ := ray_reciprocal_traces hM (c*f) ep
  have Dreal : (1:ℝ)≤(D:ℝ) := by exact_mod_cast D1
  have q2 : (2:ℝ)≤(qK K:ℝ) := by exact_mod_cast two_le_qK (K:=K)
  have small : 1/(100000*(D:ℝ)) ≤ (1:ℝ)/100000 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have R : 1<(qK K:ℝ)*(1-1/(100000*(D:ℝ))) := by
    calc 1 < (2:ℝ)*(1-(1:ℝ)/100000) := by norm_num
      _ ≤ _ := mul_le_mul q2 (by linarith) (by norm_num) (by linarith)
  obtain ⟨ic,hi⟩ := Part53RayRootTransport.root_survives_pull hm₁ hM
    (dvd_mul_right m₁ m₂) (Nat.le_max_left k₁ k₂) chi a aa ta taa i (R.trans an)
  obtain ⟨jf,hj⟩ := Part53RayRootTransport.root_survives_pull hm₂ hM
    (dvd_mul_left m₂ m₁) (Nat.le_max_right k₁ k₂) eta b bb tb tbb j (R.trans bn)
  have size : M.natDegree+l≤2*D := by
    dsimp [M,l]
    rw [hm₁.natDegree_mul hm₂]
    omega
  have A : (rayPolynomial M l c).natDegree≤M.natDegree+l := ray_degree_bound hM c ec
  have B : (rayPolynomial M l f).natDegree≤M.natDegree+l := ray_degree_bound hM f ef
  have C : (rayPolynomial M l (c*f)).natDegree≤M.natDegree+l := ray_degree_bound hM (c*f) ep
  have budgetN : (rayPolynomial M l c).natDegree+(rayPolynomial M l f).natDegree+
      (rayPolynomial M l (c*f)).natDegree≤8*D := by omega
  have budget : ((rayPolynomial M l c).natDegree:ℝ)+((rayPolynomial M l f).natDegree:ℝ)+
      ((rayPolynomial M l (c*f)).natDegree:ℝ)≤8*(D:ℝ) := by exact_mod_cast budgetN
  exact Part53RayPairLog.real_pair_cannot_both_be_exceptional hM c f rC rF aa bb cc
    taa tbb tcc s t hs ht Dreal budget ic jf
    (by rwa [hi]) (by rwa [hj]) (by rwa [hi]) (by rwa [hj])

end
end SuperPolyChar2.Part53RayExceptionTransport
#print axioms SuperPolyChar2.Part53RayExceptionTransport.cross_modulus_exception_unique

