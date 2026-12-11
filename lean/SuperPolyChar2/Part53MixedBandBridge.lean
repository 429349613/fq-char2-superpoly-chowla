import SuperPolyChar2.Part53RayInversion
import SuperPolyChar2.Part53MixedExceptionMass

/-! # Selected actual binary ray coefficients and the exceptional outer shell -/
namespace SuperPolyChar2.Part53MixedBandBridge
open Polynomial Finset
open Part47c Part53RaySeries Part53RayPolynomial Part53RayInversion Part53GaussShell
open Part53FiniteGaussSupport Part53MixedExceptionMass
open scoped Classical
noncomputable section

abbrev F := ZMod 2

private theorem character_eq_of_units {M : F[X]} (x y : PolynomialCharacter M)
    (h : ∀ P : F[X], IsCoprime P M → x.value P = y.value P) : x = y := by
  have ev : x.value = y.value := by
    apply MonoidHom.ext
    intro P
    by_cases pu : IsCoprime P M
    · exact h P pu
    · have hx := x.norm_eq P
      have hy := y.norm_eq P
      simp only [pu, ↓reduceIte, norm_eq_zero] at hx hy
      rw [hx, hy]
  cases x
  cases y
  cases ev
  rfl

/-- The lift used in the actual cofactor bound is precisely the finite
    inverse of every selected ray character inducing the fixed core. -/
theorem chosenLift_eq_finiteInverse {A B : F[X]} [Fintype (AdjoinRoot (A*B))]
    {k : ℕ} (psi : PolynomialCharacter A) (chi : MulChar (Ray (A*B) k) ℂ)
    (ind : ∀ P : F[X], IsCoprime P (A*B) → (finiteInverse chi).value P = psi.value P) :
    chosenLift psi B = some (finiteInverse chi) := by
  cases h : chosenLift psi B with
  | none => exact ((chosenLift_none_iff psi).mp h ⟨finiteInverse chi,ind⟩).elim
  | some pc =>
    congr 1
    exact character_eq_of_units pc (finiteInverse chi) fun P hu =>
      (chosenLift_valid psi pc h P hu).trans (ind P hu).symm

/-- The actual coefficient of a chosen rational residue and digit
    phase; the canonical quotient-ring instance is fixed by monicity. -/
def selectedCoefficient {M : F[X]} (hm : M.Monic) {k : ℕ}
    (chi : MulChar (Ray M k) ℂ) (a : AdjoinRoot M) (b : Part53HayesBinary.Digits k) : ℂ :=
  letI := Part46l4.residueFintype hm
  letI : Fintype (Part53HayesActualMass.U k) := Fintype.ofEquiv (Part53HayesBinary.Digits k)
      (Part53HayesCoordinates.fullBinaryDigits k).symm
  rayCoefficient (fun g : Ray M k =>
    (Part53FiniteGaussBinary.phase (a*(g.1 : AdjoinRoot M)):ℂ) *
      Part53HayesExpansion.phase Part53HayesActualMass.sign
        (Part53HayesActualMass.digitWeight b) g.2) chi

def shellCell {A B : F[X]} (hm : (A*B).Monic) (psi : PolynomialCharacter A)
    {k : ℕ} (xi : Part53HayesActualMass.U k →* ℂ)
    (a : AdjoinRoot (A*B)) (b : Part53HayesBinary.Digits k) : ℝ :=
  letI := Part46l4.residueFintype hm
  match chosenLift psi B with
  | none => 0
  | some chi => if IsUnit a then
      ‖normalized (residueCharacter chi) a *
         Part53HayesActualMass.coeff xi (Part53HayesActualMass.digitWeight b)‖^4 else 0

theorem selected_fourth_eq_cell {A B : F[X]} (hm : (A*B).Monic)
    {k : ℕ} (psi : PolynomialCharacter A) (xi : Part53HayesActualMass.U k →* ℂ)
    (chi : MulChar (Ray (A*B) k) ℂ) (a : AdjoinRoot (A*B)) (au : IsUnit a)
    (b : Part53HayesBinary.Digits k)
    (ind : letI := Part46l4.residueFintype hm
      ∀ P : F[X], IsCoprime P (A*B) → (finiteInverse chi).value P = psi.value P)
    (inf : infinityInverse chi = xi) :
    ‖selectedCoefficient hm chi a b‖^4 = shellCell hm psi xi a b := by
  let := Part46l4.residueFintype hm
  have h := chosenLift_eq_finiteInverse psi chi ind
  unfold selectedCoefficient shellCell
  rw [mixed_binary_coefficient, h, inf]
  simp [au]

open Char2Chowla.Part27a1
attribute [local instance] fintypeMonicDegK

/-- The full ambient representative space by actual cofactor layer,
    residue numerator and binary infinity digits. -/
abbrev Representative (A : F[X]) (k w L : ℕ) :=
  Σ j : Fin L, Σ B : MonicDegK F ((w-(A.natDegree+k))+j.val),
    AdjoinRoot (A*B.val) × Part53HayesBinary.Digits k

@[instance_reducible] def representativeFintype {A : F[X]} (ha : A.Monic) (k w L : ℕ) :
    Fintype (Representative A k w L) := by
  letI f (j : Fin L) (B : MonicDegK F ((w-(A.natDegree+k))+j.val)) :
      Fintype (AdjoinRoot (A*B.val)) := Part46l4.residueFintype (ha.mul B.property.1)
  unfold Representative
  infer_instance

def repCell {A : F[X]} (ha : A.Monic) (psi : PolynomialCharacter A)
    {k w L : ℕ} (xi : Part53HayesActualMass.U k →* ℂ) (x : Representative A k w L) : ℝ :=
  shellCell (ha.mul x.2.1.property.1) psi xi x.2.2.1 x.2.2.2

private theorem repCell_nonneg {A : F[X]} (ha : A.Monic) (psi : PolynomialCharacter A)
    {k w L : ℕ} (xi : Part53HayesActualMass.U k →* ℂ) (x : Representative A k w L) :
    0 ≤ repCell ha psi xi x := by
  unfold repCell shellCell
  split
  · rfl
  · split <;> positivity

private theorem shellCell_sum {A B : F[X]} (hm : (A*B).Monic)
    (psi : PolynomialCharacter A) {k : ℕ} (xi : Part53HayesActualMass.U k →* ℂ) :
    letI := Part46l4.residueFintype hm
    (∑ a : AdjoinRoot (A*B), ∑ b : Part53HayesBinary.Digits k,
      shellCell hm psi xi a b) =
    match chosenLift psi B with
    | none => 0
    | some chi => mass hm chi xi := by
  cases h : chosenLift psi B with
  | none => simp [shellCell,h]
  | some chi => simp [shellCell,mass,h]

private theorem repCell_sum {A : F[X]} (ha : A.Monic) (psi : PolynomialCharacter A)
    {k : ℕ} (xi : Part53HayesActualMass.U k →* ℂ) (w L : ℕ) :
    letI := representativeFintype ha k w L
    (∑ x : Representative A k w L, repCell ha psi xi x) =
    cofactorMass ha xi (w-(A.natDegree+k)) L (fun _ B => chosenLift psi B.val) := by
  let f (j : Fin L) (B : MonicDegK F ((w-(A.natDegree+k))+j.val)) :
      Fintype (AdjoinRoot (A*B.val)) := Part46l4.residueFintype (ha.mul B.property.1)
  change (∑ x : Σ j : Fin L, Σ B : MonicDegK F ((w-(A.natDegree+k))+j.val),
    AdjoinRoot (A*B.val) × Part53HayesBinary.Digits k, repCell ha psi xi x) = _
  rw [Fintype.sum_sigma]
  unfold cofactorMass
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro B _
  rw [Fintype.sum_prod_type]
  simp only [repCell]
  cases h : chosenLift psi B.val with
  | none => simp [shellCell,h]
  | some chi =>
    simp only [shellCell,h,mass]

/-- An injective choice of actual mixed representatives (with fixed
    inducing core and height) has exceptional fourth mass bounded by the
    full shell. Frequencies need not exhaust that shell. -/
theorem selected_mixed_fourth {A : F[X]} (ha : A.Monic)
    (psi : PolynomialCharacter A) (prim : Part48b.Primitive psi)
    {k : ℕ} (xi : Part53HayesActualMass.U k →* ℂ)
    (hxi : ∀ hk : 0<k, xi (Part53HayesActualMass.lastDigit k hk) ≠ 1)
    (w L : ℕ) {I : Type*} [Fintype I]
    (rep : I → Representative A k w L) (inj : Function.Injective rep)
    (chi : ∀ i, MulChar (Ray (A*(rep i).2.1.val) k) ℂ)
    (num : ∀ i, IsUnit (rep i).2.2.1)
    (ind : ∀ i, letI := Part46l4.residueFintype (ha.mul (rep i).2.1.property.1)
      ∀ P : F[X], IsCoprime P (A*(rep i).2.1.val) →
        (finiteInverse (chi i)).value P = psi.value P)
    (inf : ∀ i, infinityInverse (chi i) = xi) :
    (∑ i, ‖selectedCoefficient (ha.mul (rep i).2.1.property.1) (chi i)
      (rep i).2.2.1 (rep i).2.2.2‖^4) ≤
      (4*144*144/(1-63/128):ℝ)*(63/64:ℝ)^w := by
  let := representativeFintype ha k w L
  have eq (i : I) :
      ‖selectedCoefficient (ha.mul (rep i).2.1.property.1) (chi i)
        (rep i).2.2.1 (rep i).2.2.2‖^4 = repCell ha psi xi (rep i) :=
    selected_fourth_eq_cell _ psi xi (chi i) _ (num i) _ (ind i) (inf i)
  simp_rw [eq]
  calc
    _ = ∑ x ∈ (univ : Finset I).image rep, repCell ha psi xi x := by
        rw [sum_image (fun i _ j _ h => inj h)]
    _ ≤ ∑ x : Representative A k w L, repCell ha psi xi x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => repCell_nonneg ha psi xi x)
    _ = _ := repCell_sum ha psi xi w L
    _ ≤ _ := actual_mixed_band ha psi prim xi hxi w L

end
end SuperPolyChar2.Part53MixedBandBridge
#print axioms SuperPolyChar2.Part53MixedBandBridge.chosenLift_eq_finiteInverse
#print axioms SuperPolyChar2.Part53MixedBandBridge.selected_fourth_eq_cell
#print axioms SuperPolyChar2.Part53MixedBandBridge.selected_mixed_fourth








