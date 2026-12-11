import SuperPolyChar2.Part53U3MovingMain
import SuperPolyChar2.Part53U3CorrelationNormalization
import SuperPolyChar2.Part53MovingSingularBridge

/-! # Matching actual normalized box means to their finite singular factor -/
namespace SuperPolyChar2.Part53U3PrincipalGlue
open Polynomial Finset Filter
open Part53HayesBinary Part53RaySeries Part53ArithmeticBoxes Part53BoxParseval
open Part53U3BinMain Part53FixedRoughBinPrime Part53U3MovingMain Part53RoughU3Constants
open Part53U3CorrelationNormalization Part53MixedActualAssembly Part53ArithmeticBoxDensity
open scoped Classical Topology
noncomputable section

abbrev F := ZMod 2

variable {M : F[X]} {k : ℕ} [Fintype (AdjoinRoot M)] [Fintype (Ray M k)]

theorem card_ray_eq_goodBox :
    Fintype.card (Ray M k) = goodBoxCard k (0 : AdjoinRoot M) := by
  let E : Ray M k ≃ {c : AdjoinRoot M × Digits k // IsUnit c.1} := {
    toFun := fun r => ⟨(r.1,Part53HayesCoordinates.fullBinaryDigits k r.2),r.1.isUnit⟩
    invFun := fun b => (b.2.unit,(Part53HayesCoordinates.fullBinaryDigits k).symm b.1.2)
    left_inv := by
      intro r
      apply Prod.ext
      · apply Units.ext
        exact r.1.isUnit.unit_spec
      · exact (Part53HayesCoordinates.fullBinaryDigits k).symm_apply_apply r.2
    right_inv := by
      intro b
      apply Subtype.ext
      exact Prod.ext b.2.unit_spec
        ((Part53HayesCoordinates.fullBinaryDigits k).apply_symm_apply b.1.2) }
  rw [Fintype.card_congr E,Fintype.card_subtype]
  simp [goodBoxCard]

omit [Fintype (Ray M k)] in
theorem card_box (hm : M.Monic) :
    Fintype.card (AdjoinRoot M × Digits k) = 2^(M.natDegree+k) := by
  rw [Fintype.card_prod,Fintype.card_congr (AdjoinRoot.powerBasisAux' hm).equivFun.toEquiv]
  simp [Digits,ZMod.card,pow_add]

theorem multiplier_eq_count_mul (hm : M.Monic) (c : AdjoinRoot M × Digits k) :
    multiplier k c.1 = (2:ℝ)^(M.natDegree+k)*localFactor c := by
  unfold multiplier localFactor
  rw [card_box hm,card_ray_eq_goodBox]
  push_cast
  unfold goodBoxCard
  ring

/-- Exact calibration of the actual projected correlation on the
two-prime scale. The factor multiplying the fixed-box error is
exactly the number of possible residue/top labels. -/
theorem scaled_box_error_eq {n : ℕ} (hm : M.Monic)
    (size : M.natDegree+k≤n) (kn : k≤n) (x : Digits n) (s : Population) :
    (n:ℝ)^2*average (boxMap M kn).ker
        (correlation (primeProfile n) (roughProfile s n)) x -
      multiplier k (AdjoinRoot.mk M (tail x))*(psgn s+Real.log 2) =
    (2:ℝ)^(M.natDegree+k)*error (boxMap M kn x) s n := by
  let c := boxMap M kn x
  have pt := congrArg Prod.fst (arithmeticPoint_tail M kn x)
  change AdjoinRoot.mk M (tail x) = c.1 at pt
  rw [pt,average_correlation_eq_pairBin hm size kn,multiplier_eq_count_mul hm c]
  unfold error
  let d := M.natDegree+k
  have de : d+(n-k-M.natDegree)=n := by dsimp [d]; omega
  have hp : (2:ℝ)^n=(2:ℝ)^d*(2:ℝ)^(n-k-M.natDegree) := by
    rw [←pow_add,de]
  change (n:ℝ)^2*(actualPairBin c s n/((2:ℝ)^n*(2:ℝ)^(n-k-M.natDegree))) -
    (2:ℝ)^d*localFactor c*(psgn s+Real.log 2) =
      (2:ℝ)^d*(((n:ℝ)/(2:ℝ)^n)^2*actualPairBin c s n-localFactor c*(psgn s+Real.log 2))
  rw [hp]
  have H1 : (2:ℝ)^d ≠ 0 := by positivity
  have H2 : (2:ℝ)^(n-k-M.natDegree) ≠ 0 := by positivity
  field_simp [H1,H2]

end
end SuperPolyChar2.Part53U3PrincipalGlue
#print axioms SuperPolyChar2.Part53U3PrincipalGlue.card_ray_eq_goodBox
#print axioms SuperPolyChar2.Part53U3PrincipalGlue.scaled_box_error_eq
