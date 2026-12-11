import SuperPolyChar2.Part55OrdinaryCalibrationTables
import SuperPolyChar2.Part55OrdinaryCalibrationSqueeze
import SuperPolyChar2.Part55OrdinaryRINormalized

/-! # From actual unshifted parity rows and a finite RI envelope to f/F calibration -/
namespace SuperPolyChar2.Part55OrdinaryCalibrationConnection
open Filter Finset Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part55SwitchProfile Part55UniversalMertens
open Part55OrdinaryRosser Part55OrdinaryRosserMass Part55OrdinaryCalibrationTables
open Part55OrdinaryRosserTable Part55OrdinaryCalibrationRate
open Part53GeneralPooledLimit Part53RoughRayProducts
open Part53FixedRoughBinPrime hiding monics
open scoped Topology Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def parityWeight (c : ℝ) (F : K[X]) : ℝ := 1+c*(lambdaK F:ℝ)

omit [Fintype K] [CharP K 2] in
theorem parityWeight_nonneg {c : ℝ} (hc : |c|≤1) (F : K[X]) :
    0≤parityWeight c F := by
  have h : |(lambdaK F:ℝ)|≤1 := by
    simpa [Part53FixedRoughBinPrime.signWeight] using sign_abs_le_one K .liouville F
  have z : |c*(lambdaK F:ℝ)|≤1 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hc h (abs_nonneg _) (by norm_num)
  linarith only [(abs_le.mp z).1, show parityWeight c F=1+c*(lambdaK F:ℝ) from rfl]

def sieved (n z D : ℕ) (b : Bool) (c : ℝ) : ℝ :=
  ∑ F∈monics K n, weight z D b F*parityWeight c F

def rawParity (K : Type*) [Field K] [Fintype K] [CharP K 2] (n z : ℕ) (c : ℝ) : ℝ :=
  total K .rough n z+c*total K .liouville n z

private theorem monics_eq (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    Part46f.monics K n = Part53FixedRoughBinPrime.monics n := by
  let := fintypeMonicDegK K n
  rfl

theorem rawParity_eq (n z : ℕ) (c : ℝ) :
    rawParity K n z c =
      ∑ F∈monics K n, (if Rough z F then 1 else 0)*parityWeight c F := by
  rw [show (∑ F∈monics K n, (if Rough z F then (1:ℝ) else 0)*parityWeight c F) =
       ∑ F∈monics K n, if Rough z F then parityWeight c F else 0 by
    apply sum_congr rfl; intro F _; split <;> simp_all]
  rw [←sum_filter,monics_eq K]
  unfold rawParity total parityWeight Part53FixedRoughBinPrime.roughMonics
  rw [sum_add_distrib,mul_sum]
  simp [Part53FixedRoughBinPrime.signWeight]

theorem sieved_brackets {c : ℝ} (hc : |c|≤1) (n z D : ℕ) :
    sieved (K:=K) n z D false c ≤ rawParity K n z c ∧
      rawParity K n z c ≤ sieved (K:=K) n z D true c := by
  rw [rawParity_eq]
  constructor <;> apply sum_le_sum <;> intro F hF
  · exact mul_le_mul_of_nonneg_right (rough_bracket (Part46h1.mem_monic_layer.mp hF).1.ne_zero z D).1
      (parityWeight_nonneg hc F)
  · exact mul_le_mul_of_nonneg_right (rough_bracket (Part46h1.mem_monic_layer.mp hF).1.ne_zero z D).2
      (parityWeight_nonneg hc F)

omit [CharP K 2] in
/-- The finite Liouville weighting has exactly the intended real value,
without approximating the parity or excluding repeated factors. -/
theorem weighted_real (n z D : ℕ) (b : Bool) (c : ℝ) :
    (∑ F ∈ monics K n,
      Part55OrdinaryCalibrationSieve.weightedDivisor
        (support (places K z) D b) (fun m => (coefficient (places K z) D b m : ℂ)) F *
          (1+(c:ℂ)*(lambdaK F:ℂ))) = (sieved (K:=K) n z D b c:ℂ) := by
  unfold sieved weight parityWeight Part55OrdinaryCalibrationSieve.weightedDivisor
  push_cast
  rfl

theorem model_real (n z D : ℕ) (b : Bool)
    (h : ∀ m∈support (places K z) D b, m.natDegree≤n) :
    (∑ m∈support (places K z) D b, (coefficient (places K z) D b m:ℂ)*
      (qK K:ℂ)^(n-m.natDegree)) =
      (((qK K:ℝ)^n*localMass natDegree residueRecip D 0 b (places K z)):ℂ) := by
  rw [←model_identity]
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  rw [show (qK K:ℂ)^n=(qK K:ℂ)^(n-m.natDegree)*(qK K:ℂ)^m.natDegree by
    rw [←pow_add,Nat.sub_add_cancel (h m hm)]]
  have q0 : (qK K:ℂ)≠0 := by exact_mod_cast (Fintype.card_ne_zero (α:=K))
  field_simp

end
end SuperPolyChar2.Part55OrdinaryCalibrationConnection
#print axioms SuperPolyChar2.Part55OrdinaryCalibrationConnection.sieved_brackets




