import SuperPolyChar2.Part51VdC
import Char2Chowla.Part27a3ALocalPhaseAnd3StepFq

/-! # The simple-prime cubic row of a linearized fibre -/

namespace SuperPolyChar2.Part51Pivot

open Polynomial
open scoped Classical
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B Char2Chowla.Part27a3A
open SuperPolyChar2.Part50FiniteBridge SuperPolyChar2.Part51VdC
open SuperPolyChar2.Part51

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
variable {P : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]

/-- A congruence modulo the square of the pivot fixes its pole and
controls the odd component by the first derivative. -/
theorem pivot_coordinates {E E' H : K[X]} (h : P^2 ∣ E' - E - P*H) :
    etaLocalK P E' = etaLocalK P E ∧
      AdjoinRoot.mk P (split1K E') =
        AdjoinRoot.mk P (split1K E) +
          sqrtK (AdjoinRoot.mk P P.derivative) * sqrtK (AdjoinRoot.mk P H) := by
  obtain ⟨L,hL⟩ := h
  have hex : E' = E + P*H + P^2*L := by linear_combination hL
  have heta : AdjoinRoot.mk P E' = AdjoinRoot.mk P E := by
    rw [hex, map_add, map_add, map_mul, map_mul, map_pow, AdjoinRoot.mk_self,
      zero_mul, zero_pow (by decide), zero_mul, add_zero, add_zero]
  have hb := congrArg Polynomial.derivative hex
  change E'.derivative = (E+P*H+P^2*L).derivative at hb
  have hP2 : (P^2).derivative = 0 := by
    rw [derivative_eq_split1K_sq, split1_sq, zero_pow (by decide)]
  simp only [derivative_add, derivative_mul, hP2, zero_mul, zero_add] at hb
  have hbm : AdjoinRoot.mk P E'.derivative =
      AdjoinRoot.mk P E.derivative + AdjoinRoot.mk P P.derivative * AdjoinRoot.mk P H := by
    rw [hb]
    simp
  constructor
  · have he : (etaLocalK P E')^2 = (etaLocalK P E)^2 :=
      (etaLocalK_sq P E').trans (heta.trans (etaLocalK_sq P E).symm)
    simpa using congrArg (sqrtK (K := AdjoinRoot P)) he
  · rw [derivative_eq_split1K_sq, derivative_eq_split1K_sq, map_pow, map_pow] at hbm
    simpa using congrArg (sqrtK (K := AdjoinRoot P)) hbm

noncomputable def pivotSlope (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (C : K[X]) : AdjoinRoot P :=
  sqrtK (AdjoinRoot.mk P P.derivative * AdjoinRoot.mk P C)

omit [Fintype K] [CharP K 2] in
theorem pivotSlope_ne_zero {C : K[X]} (hd : ¬ P ∣ P.derivative) (hc : ¬ P ∣ C) :
    pivotSlope P C ≠ 0 := by
  rw [pivotSlope, ne_eq, sqrtK_eq_zero_iff, mul_eq_zero]
  simpa only [AdjoinRoot.mk_eq_zero, not_or] using And.intro hd hc

/-- The actual finite CRT pivot phase on a row parametrized by the square
root of its residue direction. Its numerator is an affine cube. -/
theorem pivot_phase_cube {D E E' W C H : K[X]} {u : AdjoinRoot P}
    (hDm : D.Monic) (hPsq : P ∈ irredSuppK (sqfreePartK D)) (hPm : P.Monic)
    (hW : D^2 ∣ E'*W-1) (hshift : P^2 ∣ E' - E - P*(C*H))
    (hu : AdjoinRoot.mk P H = u^2) :
    trK (phiPK D E' W P) =
      trEF2 P (((AdjoinRoot.mk P (split1K E) + sigmaRootK P*dLocalK P D) +
        pivotSlope P C*u)^3 / (dLocalK P D ^ 2 * etaLocalK P E)) := by
  have hh := pivot_coordinates hshift
  rw [trK_phiPK_eq_localPhiSimpleK hDm hPsq hPm hW]
  unfold localPhiSimpleK
  change trEF2 P ((AdjoinRoot.mk P (split1K E')+sigmaRootK P*dLocalK P D)^3 /
    (dLocalK P D ^ 2 * etaLocalK P E')) = _
  rw [hh.1,hh.2,map_mul,hu,map_mul,sqrtK_sq,pivotSlope,map_mul]
  congr 1
  ring

/-- Arithmetic specialization to the actual linearized fibre from Part51. -/
theorem even_fiber_phase_cube {j : ℕ}
    (S Q B F U R D W H : K[X]) (c : Fin j → K[X]) {u : AdjoinRoot P}
    (hDm : D.Monic) (hPsq : P ∈ irredSuppK (sqfreePartK D)) (hPm : P.Monic)
    (hu : AdjoinRoot.mk P H = u^2) :
    let E := split0K (linearized 1 (S^2*Q) B c (F+Q*U^2))
    let E' := split0K (linearized 1 (S^2*Q) B c (F+Q*(U+R*P*H)^2))
    D^2 ∣ E'*W-1 →
    trK (phiPK D E' W P) =
      trEF2 P (((AdjoinRoot.mk P (split1K E) + sigmaRootK P*dLocalK P D) +
        pivotSlope P (S*Q*R)*u)^3 / (dLocalK P D ^ 2 * etaLocalK P E)) := by
  intro E E' hW
  exact pivot_phase_cube hDm hPsq hPm hW (even_fiber_pivot_shift S Q B F U R P H c) hu


omit [Fintype K] [CharP K 2] in
private theorem edited_product {m x y a b : K[X]} (hx : m ∣ x-a) (hy : m ∣ y-b)
    (hab : m ∣ a*b-1) : m ∣ x*y-1 := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  obtain ⟨w,hw⟩ := hab
  refine ⟨u*y + a*v + w, ?_⟩
  linear_combination y*hu + a*hv + hw

set_option maxHeartbeats 1400000 in
/-- The upstream pure cube is valid for the canonical local phase even if
there are poles at every other factor of the odd driver. CRT alters those
other classes to 1 without changing the entire pivot-square class. -/
theorem simple_local_phase_pure_cube {D E : K[X]} (hDm : D.Monic)
    (hPsq : P ∈ irredSuppK (sqfreePartK D)) (hPm : P.Monic) (hE : ¬ P ∣ E) :
    simpleLocalPhase P (∏ Q ∈ (irredSuppK D).erase P, crtFactor2K D Q) E =
      trEF2 P ((AdjoinRoot.mk P (split1K E) + sigmaRootK P*dLocalK P D)^3 /
        (dLocalK P D ^ 2 * etaLocalK P E)) := by
  classical
  let Q := ∏ Q' ∈ (irredSuppK D).erase P, crtFactor2K D Q'
  have hp := (mem_irredSuppK_sqfreePartK.mp hPsq).1
  have hm := (mem_irredSuppK_sqfreePartK.mp hPsq).2
  have hr : crtFactor2K D P = P := by rw [crtFactor2K,hm,pow_one]
  have hDfac : P*Q = D := by
    rw [← hr, mul_comm]
    unfold Q
    rw [Finset.prod_erase_mul _ _ hp]
    exact (monic_eq_prod_irredSuppK hDm).symm
  have hPQ : IsCoprime P Q := by
    apply IsCoprime.prod_right
    intro Q' hQ'
    have hQD : Q' ∈ irredSuppK D := (Finset.mem_erase.mp hQ').2
    have hne : Q' ≠ P := (Finset.mem_erase.mp hQ').1
    have hn : ¬ P ∣ Q' := fun h =>
      hne (monic_prime_dvd_prime_eq hPm (monic_of_mem_irredSuppK hQD)
        (prime_of_mem_irredSuppK hp) (prime_of_mem_irredSuppK hQD) h).symm
    exact ((Fact.out : Irreducible P).coprime_iff_not_dvd.mpr hn).pow_right
  have hPQ2 : IsCoprime (P^2) (Q^2) := hPQ.pow_left.pow_right
  have hPQ2' := hPQ2
  obtain ⟨U,V,hUV⟩ := hPQ2'
  let a := bezoutCofK E (P^2)
  have ha : P^2 ∣ E*a-1 := bezoutCofK_spec
    (((Fact.out : Irreducible P).coprime_iff_not_dvd.mpr hE).symm.pow_right)
  let T (Z : K[X]) := U*P^2 + Z*(V*Q^2)
  have hTP (Z : K[X]) : P^2 ∣ T Z-Z := by
    refine ⟨U-Z*U, ?_⟩
    dsimp [T]
    linear_combination Z*hUV
  have hTQ (Z : K[X]) : Q^2 ∣ T Z-1 := by
    refine ⟨Z*V-V, ?_⟩
    dsimp [T]
    linear_combination hUV
  have hW : D^2 ∣ T E * T a - 1 := by
    rw [←hDfac,mul_pow]
    exact hPQ2.mul_dvd (edited_product (hTP E) (hTP a) ha)
      (edited_product (hTQ E) (hTQ a) (by simp))
  have hwP : P^2 ∣ T E * T a - 1 := edited_product (hTP E) (hTP a) ha
  have htrans :
      simpleLocalPhase P Q E = finitePrimePowerCRTBit D (T E) (T a) P := by
    rw [simpleLocalPhase, ite_eq_right hE, finitePrimePowerCRTBit, hr]
    apply congrArg (trK (K := K))
    apply finite_residue_congr hPm _ (by simpa only [neg_sub] using (dvd_neg.mpr (hTP E))) ha hwP
    rw [natDegree_pow]
    have h := (Fact.out : Irreducible P).natDegree_pos
    omega
  have hcoords := pivot_coordinates (H := 0)
    (by simpa only [mul_zero, sub_zero] using hTP E)
  rw [htrans, finitePrimePowerCRTBit_eq_phiPK hDm hp,
    trK_phiPK_eq_localPhiSimpleK hDm hPsq hPm hW]
  unfold localPhiSimpleK
  change trEF2 P ((AdjoinRoot.mk P (split1K (T E)) + sigmaRootK P*dLocalK P D)^3 /
    (dLocalK P D ^ 2 * etaLocalK P (T E))) = _
  simp only [hcoords.1,hcoords.2,map_zero,sqrtK.map_zero,mul_zero,add_zero]

/-- The actual local pivot row; unlike the global CRT presentation,
the shift is allowed to introduce a pole at any non-pivot prime. -/
theorem simple_local_phase_cube {D E E' C H : K[X]} {u : AdjoinRoot P}
    (hDm : D.Monic) (hPsq : P ∈ irredSuppK (sqfreePartK D)) (hPm : P.Monic)
    (hE' : ¬P ∣ E') (hshift : P^2 ∣ E' - E - P*(C*H))
    (hu : AdjoinRoot.mk P H = u^2) :
    simpleLocalPhase P (∏ Q ∈ (irredSuppK D).erase P, crtFactor2K D Q) E' =
      trEF2 P (((AdjoinRoot.mk P (split1K E) + sigmaRootK P*dLocalK P D) +
        pivotSlope P C*u)^3 / (dLocalK P D ^ 2 * etaLocalK P E)) := by
  rw [simple_local_phase_pure_cube hDm hPsq hPm hE']
  have hh := pivot_coordinates hshift
  rw [hh.1,hh.2,map_mul,hu,map_mul,sqrtK_sq,pivotSlope,map_mul]
  congr 1
  ring


/-- The exact pivot row in a real Part51 fibre, including fibres for which
a different simple factor is at a zero pole. -/
theorem even_fiber_local_phase_cube {j : ℕ}
    (S Q B F U R D H : K[X]) (c : Fin j → K[X]) {u : AdjoinRoot P}
    (hDm : D.Monic) (hPsq : P ∈ irredSuppK (sqfreePartK D)) (hPm : P.Monic)
    (hu : AdjoinRoot.mk P H = u^2) :
    let E := split0K (linearized 1 (S^2*Q) B c (F+Q*U^2))
    let E' := split0K (linearized 1 (S^2*Q) B c (F+Q*(U+R*P*H)^2))
    ¬P ∣ E' →
    simpleLocalPhase P (∏ Q ∈ (irredSuppK D).erase P, crtFactor2K D Q) E' =
      trEF2 P (((AdjoinRoot.mk P (split1K E) + sigmaRootK P*dLocalK P D) +
        pivotSlope P (S*Q*R)*u)^3 / (dLocalK P D ^ 2 * etaLocalK P E)) := by
  intro E E' hE'
  exact simple_local_phase_cube hDm hPsq hPm hE'
    (even_fiber_pivot_shift S Q B F U R P H c) hu

/-- After adding vertices in a differencing cube, the exact leading
coefficient is the common slope cubed times the reciprocal-pole sum. -/
theorem pivot_cube_sum {L ι : Type*} [Field L] [CharP L 2]
    (s : Finset ι) (b eta : ι → L) (d a u : L) :
    (∑ i ∈ s, (b i+a*u)^3/(d^2*eta i)) =
      (a^3/d^2*(∑ i ∈ s, (eta i)⁻¹))*u^3 +
      (∑ i ∈ s, b i * a^2/(d^2*eta i))*u^2 +
      (∑ i ∈ s, b i ^ 2 * a/(d^2*eta i))*u +
      (∑ i ∈ s, b i ^ 3/(d^2*eta i)) := by
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [div_eq_mul_inv, mul_inv_rev]
  have h2 : (2 : L) = 0 := by simpa only [one_add_one_eq_two] using (CharTwo.add_self_eq_zero (1 : L))
  linear_combination h2 *
    ((b i)^2*a*u + b i*(a*u)^2) * ((eta i)⁻¹*(d^2)⁻¹)


omit [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] in
/-- Irreducibility over a finite field makes the pivot derivative a unit
in its residue field. No extra separability premise is needed. -/
theorem pivot_not_dvd_derivative : ¬ P ∣ P.derivative := by
  have hIrr : Irreducible P := Fact.out
  intro hPd
  have hne : P.derivative ≠ 0 := by
    intro h0
    have hB0 : split1K P = 0 := by
      apply sq_eq_zero_iff.mp
      rw [← derivative_eq_split1K_sq,h0]
    have hPsq : P = split0K P * split0K P := by
      have h := frobenius_split_exists_K P
      rw [hB0, zero_pow (by decide), mul_zero, add_zero, sq] at h
      exact h
    have hunit := (hIrr.isUnit_or_isUnit hPsq).elim id id
    exact hIrr.not_isUnit (hPsq ▸ hunit.mul hunit)
  have hlt := Polynomial.natDegree_derivative_lt (Irreducible.natDegree_pos hIrr).ne'
  have hle := Polynomial.natDegree_le_of_dvd hPd hne
  omega

/-- The sum of actual pivot bits in any finite family of cube vertices
is a single trace cubic, with the exact reciprocal-pole coefficient.
The row representative chooses a Frobenius-square lift of its residue;
no hypothesis on coprimality away from the pivot is needed. -/
theorem even_fiber_pivot_trace_polynomial {j : ℕ} {ι : Type*}
    (s : Finset ι) (S Q B F R D : K[X]) (U : ι → K[X])
    (c : Fin j → K[X]) (H : AdjoinRoot P → K[X])
    (hDm : D.Monic) (hPsq : P ∈ irredSuppK (sqfreePartK D)) (hPm : P.Monic)
    (hH : ∀ u, AdjoinRoot.mk P (H u) = u^2) :
    let E : ι → K[X] := fun i => split0K (linearized 1 (S^2*Q) B c (F+Q*(U i)^2))
    let E' : ι → AdjoinRoot P → K[X] := fun i u =>
      split0K (linearized 1 (S^2*Q) B c (F+Q*(U i+R*P*H u)^2))
    (∀ i ∈ s, ¬P ∣ E i) →
    ∃ b₂ b₁ b₀ : AdjoinRoot P, ∀ u,
      (∑ i ∈ s, simpleLocalPhase P (∏ Q ∈ (irredSuppK D).erase P, crtFactor2K D Q) (E' i u)) =
        trEF2 P (((pivotSlope P (S*Q*R))^3 / (dLocalK P D)^2 *
          (∑ i ∈ s, (etaLocalK P (E i))⁻¹))*u^3 + b₂*u^2 + b₁*u + b₀) := by
  intro E E' hE
  let a := pivotSlope P (S*Q*R)
  let d := dLocalK P D
  let eta := fun i => etaLocalK P (E i)
  let b := fun i => AdjoinRoot.mk P (split1K (E i)) + sigmaRootK P*d
  refine ⟨∑ i ∈ s, b i*a^2/(d^2*eta i), ∑ i ∈ s, b i^2*a/(d^2*eta i),
    ∑ i ∈ s, b i^3/(d^2*eta i), ?_⟩
  intro u
  calc
    _ = ∑ i ∈ s, trEF2 P ((b i+a*u)^3/(d^2*eta i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply even_fiber_local_phase_cube S Q B F (U i) R D (H u) c hDm hPsq hPm (hH u)
      intro hbad
      have hshift := even_fiber_pivot_shift S Q B F (U i) R P (H u) c
      change P^2 ∣ E' i u - E i - P*(S*Q*R*H u) at hshift
      have hdiv : P ∣ E' i u - E i - P*(S*Q*R*H u) :=
        dvd_trans (dvd_pow_self P (by decide : 2 ≠ 0)) hshift
      have hd := dvd_sub hbad (dvd_add hdiv (dvd_mul_right P (S*Q*R*H u)))
      exact hE i hi (by convert hd using 1; ring)
    _ = trEF2 P (∑ i ∈ s, (b i+a*u)^3/(d^2*eta i)) := (map_sum (trEF2 P) _ _).symm
    _ = _ := congrArg (trEF2 P) (pivot_cube_sum s b eta d a u)

end SuperPolyChar2.Part51Pivot
