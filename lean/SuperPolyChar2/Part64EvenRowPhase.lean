import SuperPolyChar2.Part50SwanBridge
import SuperPolyChar2.Part41eFrozenRows
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-!
# Opposite-parity strong Goldbach: the even row with drop zero

The already proved global characteristic-two Swan identity handles the
unnormalized odd coordinate. We normalize both coordinates by the same
unit for the finite CRT, and retain the actual leading coefficient in
the infinity factor. Local cubic phases are unchanged by this *joint*
scaling, not by scaling the conductor alone.
-/
namespace SuperPolyChar2.Part64

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A Char2Chowla.Part27b2A Char2Chowla.Part27b2C
open SuperPolyChar2.Part50InfinityBridge SuperPolyChar2.Part50SwanBridge SuperPolyChar2.Part34
open scoped Classical

noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
theorem goldbachEvenRow_monic {E D : K[X]} {m : ℕ} (hE : E.IsMonicOfDegree m)
    (hD : D ≠ 0) (hd : D.natDegree+1=m) :
    (E^2+X*D^2).IsMonicOfDegree (2*m) := by
  have h0 : (X*D^2).degree < (E^2).degree := by
    rw [degree_eq_natDegree (mul_ne_zero X_ne_zero (pow_ne_zero 2 hD)),
      degree_eq_natDegree (pow_ne_zero 2 hE.monic.ne_zero),
      natDegree_mul X_ne_zero (pow_ne_zero 2 hD),natDegree_X,
      natDegree_pow,natDegree_pow,hE.natDegree_eq]
    exact_mod_cast (show 1+2*D.natDegree<2*m by omega)
  exact ⟨by rw [natDegree_add_eq_left_of_degree_lt h0,natDegree_pow,hE.natDegree_eq],
    (hE.monic.pow 2).add_of_left h0⟩

omit [Fintype K] [CharP K 2] in
theorem goldbachEvenRow_oddInfinityZero (R Q : K[X]) :
    oddInfinityResidue 0 R Q = R.coeff 0*R.coeff 1*(Q.coeff 0)⁻¹^2 := by
  change PowerSeries.coeff 0
    ((R : PowerSeries K)*(R.derivative : PowerSeries K)*((Q : PowerSeries K)⁻¹)^2) = _
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,map_pow,
    PowerSeries.constantCoeff_inv,Polynomial.constantCoeff_coe,coeff_derivative,
    zero_add,Nat.cast_zero,mul_one]

/-- The genuine infinity sign at drop zero only depends on the top
non-leading coefficient of the even coordinate. The denominator is
the square of the *actual* conductor leading coefficient. -/
theorem goldbachEvenRow_infty {E D : K[X]} {m : ℕ} (hE : E.IsMonicOfDegree m)
    (hD : D ≠ 0) (hd : D.natDegree+1=m) :
    infSignK E D = Char2Chowla.Part1.signZ2
      (((2*m:ℕ):ZMod 2) +
        trK ((m:K)*(E.coeff (m-1)*D.leadingCoeff⁻¹^2) + (m:K)*(1+((m-1:ℕ):K))) +
        (if cnConst (2*m)=1 then trK (1:K) else 0)) := by
  have hdp : D.natDegree = m-1 := by omega
  have hF := goldbachEvenRow_monic hE hD hd
  have h1 : 1 ≤ E.natDegree := by rw [hE.natDegree_eq]; omega
  have hR : E.reverse.coeff 1 = E.coeff (m-1) := by
    rw [coeff_reverse,revAt_le h1,hE.natDegree_eq]
  have hs := infSignK_eq_explicit E D m (m-1) 0 hE.monic.ne_zero hD hE.natDegree_eq hdp
    (by omega : m=m-1+0+1)
  dsimp only at hs
  rw [hs, hF.natDegree_eq, goldbachEvenRow_oddInfinityZero, evenInfinityResidue, ite_eq_left rfl,
    zero_add, coeff_zero_reverse, coeff_zero_reverse, hE.monic.leadingCoeff, one_mul,hR]

omit [Fintype K] [CharP K 2] in
theorem goldbachEvenRow_top_freeze {E S : K[X]} {m : ℕ} (hE : E.IsMonicOfDegree m)
    (_hm : 0 < m) (hS : S.degree < ((m-1:ℕ):WithBot ℕ)) :
    (E+S).IsMonicOfDegree m ∧ (E+S).coeff (m-1)=E.coeff (m-1) := by
  have hlt : S.degree < E.degree := by
    rw [degree_eq_natDegree hE.monic.ne_zero,hE.natDegree_eq]
    exact hS.trans_le (by exact_mod_cast Nat.sub_le m 1)
  refine ⟨⟨by rw [natDegree_add_eq_left_of_degree_lt hlt,hE.natDegree_eq],hE.monic.add_of_left hlt⟩,?_⟩
  rw [coeff_add,coeff_eq_zero_of_degree_lt hS,add_zero]

/-- The actual Möbius phase in the monic finite-place dictionary.
The non-monic row is never treated as monic on its own. The same
inverse leading unit is applied to the two coordinates. -/
theorem goldbachEvenRow_finite_CRT {E D : K[X]} (hD : D ≠ 0)
    (hF : (E^2+X*D^2).Monic) :
    let M := oddModulus D
    let G := C D.leadingCoeff⁻¹*E
    muK (E^2+X*D^2) =
      infSignK E D * chiSingleHcanK M 0 (splitPairK G) *
        ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK M {0} P (splitPairK G) := by
  intro M G
  let c := D.leadingCoeff
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hD
  have hM : M.Monic := oddModulus_monic hD
  have hCM : D = C c*M := by
    change D=C c*(C c⁻¹*D)
    rw [←mul_assoc,←map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
  have hm : muK (G^2+X*M^2) = muK (E^2+X*D^2) := by
    change muK ((C c⁻¹*E)^2+X*(C c⁻¹*D)^2) = _
    rw [scaled_frobCoordinates,muK_C_mul (pow_ne_zero 2 (inv_ne_zero hc))]
  have hLocal :
      ∀ W : K[X], IsCoprime G M → M^2 ∣ G*W-1 →
        muK (G^2+X*M^2) = infSignK E D * Char2Chowla.Part1.signZ2 (trK (phiDFK M G W)) := by
    intro W hcop hW
    rw [hm]
    exact muK_eq_infSignK_mul_phiDFK hc hM hCM hF
      (hcop.of_isCoprime_of_dvd_left (show E ∣ C c⁻¹*E from dvd_mul_left ..)) hW
  have h := single_crt_split_of_sign_K (u := (0:K[X])) hM (splitPairK G) (infSignK E D)
  simp only [frobNormMapK_splitPairK,add_zero] at h
  rw [←hm]
  exact h hLocal

/-- Repeated-prime arithmetic stays frozen on a residue class and the
actual infinite-place sign stays frozen after one top coefficient.
This is the specialization of the already proved normalized
finite-prime CRT and residue identities to S104 P1/P2. -/
theorem goldbachEvenRow_on_class {E D S : K[X]} {m : ℕ}
    (hE : E.IsMonicOfDegree m) (hm : 0 < m) (hD : D ≠ 0) (hd : D.natDegree+1=m)
    (hSmall : S.degree < ((m-1:ℕ):WithBot ℕ))
    (hPeriod : (sqfullPartK (oddModulus D))^2 ∣ S) :
    let M := oddModulus D
    muK ((E+S)^2+X*D^2) =
      (infSignK E D * chiSingleHcanK M 0 (splitPairK (C D.leadingCoeff⁻¹*E))) *
      ∏ P ∈ irredSuppK (sqfreePartK M),
        chiMultiPK M {0} P (splitPairK (C D.leadingCoeff⁻¹*(E+S))) := by
  intro M
  obtain ⟨hES,hcoeff⟩ := goldbachEvenRow_top_freeze hE hm hSmall
  have hInf : infSignK (E+S) D = infSignK E D := by
    rw [goldbachEvenRow_infty hES hD hd,goldbachEvenRow_infty hE hD hd,hcoeff]
  have hCRT := goldbachEvenRow_finite_CRT (E:=E+S) hD (goldbachEvenRow_monic hES hD hd).monic
  dsimp only at hCRT
  rw [hCRT,hInf]
  have hRep : chiSingleHcanK M 0 (splitPairK (C D.leadingCoeff⁻¹*(E+S))) =
      chiSingleHcanK M 0 (splitPairK (C D.leadingCoeff⁻¹*E)) := by
    rw [mul_add,splitPairK_add]
    have hDiv : (sqfullPartK M)^2 ∣ C D.leadingCoeff⁻¹*S := dvd_mul_of_dvd_right hPeriod _
    obtain ⟨v,hv⟩ := hDiv
    exact chiSingleHcanK_periodic (dvd_refl _) _ _
      (by change sqfullPartK M ∣ split0K (C D.leadingCoeff⁻¹*S)
          rw [hv,split0K_mul_sq]; exact dvd_mul_right ..)
      (by change sqfullPartK M ∣ split1K (C D.leadingCoeff⁻¹*S)
          rw [hv,split1K_mul_sq]; exact dvd_mul_right ..)
  rw [hRep]

end
end SuperPolyChar2.Part64
