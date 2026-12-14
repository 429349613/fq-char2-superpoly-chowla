import SuperPolyChar2.Part63S86CaseOneTagged
import SuperPolyChar2.Part63S86CaseTwoMertens
import SuperPolyChar2.Part63S86CaseTwoPhaseBudget
namespace SuperPolyChar2.Part63.S86.CaseOne
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part52BinMoments SuperPolyChar2.Part52JointBinBound
open SuperPolyChar2.Part52BinnedEventPolynomial SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52InputBins SuperPolyChar2.Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]


open SuperPolyChar2.Part33a SuperPolyChar2.Part36b1a SuperPolyChar2.Part36b1b
open SuperPolyChar2.Part46l5 SuperPolyChar2.Part47e
open SuperPolyChar2.Part63.EulerRelative

def ν (P : K[X]) : ℝ := (size P - 1)⁻¹
def charge (P : K[X]) : ℝ := size P / (size P - 1)
def lowProb (D : K[X]) (u : K[X] → ℝ) (P : K[X]) : ℝ :=
  (1-retained D u P) * ν P
def binModel (D : K[X]) (z : ℕ) (u : K[X] → ℝ) : ℝ :=
  modelPoly (primeBand K 1 z) (binCoeff (range (z+1)) (inputBin K z) (depth 1))
    (lowProb D u)

variable [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

theorem size_two {P : K[X]} (hi : Irreducible P) : 2 ≤ size P := by
  have hq : 2 ≤ (qK K:ℝ) := qK_cast_ge_two
  exact hq.trans ((le_of_eq (pow_one _).symm).trans (pow_le_pow_right₀
    (show 1 ≤ (qK K:ℝ) by linarith) hi.natDegree_pos))

theorem size_four {P : K[X]} (hd : 2 ≤ P.natDegree) : 4 ≤ size P := by
  have hq : 2 ≤ (qK K:ℝ) := qK_cast_ge_two
  calc
    4 = (2:ℝ)^2 := by norm_num
    _ ≤ (qK K:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hq _
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hd

theorem unit_ratio_prime {P : K[X]} (hm : P.Monic) (hi : Irreducible P)
    {e : ℕ} (he : 0 < e) :
    size (P^e) / (residueUnitCount (P^e) : ℝ) = charge P := by
  have hq := qK_cast_pos (K := K)
  have he' : P.natDegree ≤ e * P.natDegree := Nat.le_mul_of_pos_left _ he
  have monot := Nat.pow_le_pow_right (n:=qK K) Fintype.card_pos
    (show e * P.natDegree - P.natDegree ≤ e * P.natDegree by omega)
  have ha : (qK K:ℝ)^(e*P.natDegree) =
      (qK K:ℝ)^(e*P.natDegree-P.natDegree) * size P := by
    rw [size,←pow_add,Nat.sub_add_cancel he']
  have hb := pow_pos hq (e*P.natDegree-P.natDegree)
  rw [Part48e.totient_prime_power hm hi he, Nat.cast_sub monot, Nat.cast_pow,
    Nat.cast_pow,show size (P^e) = (qK K:ℝ)^(e*P.natDegree) by rw [size,hm.natDegree_pow],
    ha,charge]
  rw [show ∀ a b : ℝ, a*b-a=a*(b-1) by intros;ring,mul_div_mul_left _ _ hb.ne']

theorem unit_ratio_prod (D : Finset K[X]) (e : K[X] → ℕ)
    (h : ∀ P ∈ D, P.Monic ∧ Irreducible P ∧ 0 < e P) :
    size (∏ P ∈ D,P^e P) / (residueUnitCount (∏ P ∈ D,P^e P) : ℝ) =
      ∏ P ∈ D, charge P := by
  induction D using Finset.induction_on with
  | empty =>
    simp only [prod_empty, size, natDegree_one, pow_zero]
    rw [residueUnitCount, filter_true_of_mem (fun _ _ => isCoprime_one_right), card_univ,
      card_degreeLTK, natDegree_one, pow_zero]
    norm_num
  | @insert P D hP ih =>
    obtain ⟨pm, pi, pe⟩ := h P (mem_insert_self ..)
    have old Q (hQ : Q ∈ D) := h Q (mem_insert_of_mem hQ)
    have cop : IsCoprime (P ^ e P) (∏ Q ∈ D, Q ^ e Q) :=
      IsCoprime.prod_right (fun Q hQ => IsCoprime.pow_right
        (IsCoprime.pow_left (pi.coprime_iff_not_dvd.mpr (by
          intro dv
          exact hP ((monic_prime_dvd_prime_eq pm (old Q hQ).1 pi.prime
            (old Q hQ).2.1.prime dv) ▸ hQ)))))
    have hm := monic_prod_of_monic D (fun Q => Q ^ e Q)
      (fun Q hQ => (old Q hQ).1.pow _)
    rw [prod_insert hP, prod_insert hP, residue_unit_mul (pm.pow _) hm cop,Nat.cast_mul,
      size,(pm.pow _).natDegree_mul hm,pow_add,mul_div_mul_comm]
    exact congrArg₂ (· * ·) (unit_ratio_prime pm pi pe) (ih old)

theorem unit_ratio {U : K[X]} (hum : U.Monic) :
    size U / (residueUnitCount U : ℝ) = ∏ P ∈ irredSuppK U, charge P := by
  have h := unit_ratio_prod (irredSuppK U) (multK U) (fun _ hp =>
    ⟨monic_of_mem_irredSuppK hp, irreducible_of_mem_irredSuppK hp,
      multK_pos_of_mem_irredSuppK hp⟩)
  rwa [← monic_eq_prod_irredSuppK hum] at h

theorem residue_squarefree (S : Finset K[X]) (hs : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    (residueUnitCount (tagPoly S) : ℝ)⁻¹ = ∏ P ∈ S, ν P := by
  have hm : ∀ P∈S, P.Monic := fun P hp => (hs P hp).1
  have e := unit_ratio_prod S (fun _ => 1) (fun P hp => ⟨hm P hp,(hs P hp).2,Nat.one_pos⟩)
  simp only [pow_one] at e
  have ee : size (tagPoly S) = ∏ P∈S, size P := by
    simp only [size, tagPoly,natDegree_prod_of_monic S (fun P => P) hm,prod_pow_eq_pow_sum]
  have pos : 0 < size (tagPoly S) := pow_pos qK_cast_pos _
  apply mul_left_cancel₀ pos.ne'
  rw [← div_eq_mul_inv]
  exact e.trans (by rw [ee,←prod_mul_distrib]; simp only [charge,ν,div_eq_mul_inv])

theorem principal_exact (h U : K[X]) (n z : ℕ) (u : K[X] → ℝ) :
    (∑ M ∈ moduli (h*U) n z u, upperCoeff (h*U) z u M * density U M) =
      (∑ T ∈ highSets (h*U) n z, tagWeight T * ∏ P ∈ T, ν P) * binModel (h*U) z u := by
  have low : binModel (h*U) z u =
      ∑ S∈lowSets (h*U) z u, lowCoeff (h*U) z u S * ∏ P∈S, ν P :=
    (lowModel (h*U) z u ν).symm
  rw [moduli,sum_image (pair_inj (h*U) n z u),pairs,sum_product,low,sum_mul]
  apply sum_congr rfl
  intro T ht
  rw [mul_sum]
  apply sum_congr rfl
  intro S hs
  have hp : (T,S) ∈ pairs (h*U) n z u := mem_product.mpr ⟨ht,hs⟩
  have hc : IsCoprime U (tagged (T,S)) :=
    (modulus_spec (mem_image_of_mem tagged hp)).2.1.of_isCoprime_of_dvd_left (dvd_mul_left ..)
  have et : (residueUnitCount (tagged (T,S)) : ℝ)⁻¹ =
      (∏ P∈T,ν P) * ∏ P∈S,ν P := by
    rw [← prod_union (pair_spec hp).2.2.2]
    exact residue_squarefree _ (pair_spec hp).1
  rw [density,ite_eq_left hc,coeff_tag hp,et,mul_mul_mul_comm]

end
end SuperPolyChar2.Part63.S86.CaseOne

#print axioms SuperPolyChar2.Part63.S86.CaseOne.size_two
#print axioms SuperPolyChar2.Part63.S86.CaseOne.size_four
#print axioms SuperPolyChar2.Part63.S86.CaseOne.unit_ratio_prime
#print axioms SuperPolyChar2.Part63.S86.CaseOne.unit_ratio_prod
#print axioms SuperPolyChar2.Part63.S86.CaseOne.unit_ratio
#print axioms SuperPolyChar2.Part63.S86.CaseOne.residue_squarefree
#print axioms SuperPolyChar2.Part63.S86.CaseOne.principal_exact