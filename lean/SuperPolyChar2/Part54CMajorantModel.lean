import SuperPolyChar2.Part54CMajorantRows
import SuperPolyChar2.Part54CRIFullModel

/-! # Exact reduced-class model for the nonnegative pointwise majorant H -/
namespace SuperPolyChar2.Part54CMajorantModel

open Filter Finset Polynomial Part47e Part48e Part46l5 Char2Chowla.Part27a1
open Part54CMajorantRows Part54CRIUpperMass Part54CRIActualMass Part54CRIFullModel
open Part55ChenThreshold Part55OrdinaryActualTables Part55OrdinaryProfile
open Part55ChenDivisorBudgets
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The divisor-coefficient sum for the pointwise majorant H=2U−W.
The individual coefficients in this model are signed. -/
noncomputable def majorantMass (h : K[X]) (n : ℕ) : ℝ :=
  localMass (majorSupport h n) (majorCoeff h n)

omit [CharP K 2] in
private theorem lift_sum {S T : Finset K[X]} (hST : S ⊆ T) (a : K[X] → ℝ) :
    (∑ m∈T, (if m∈S then a m else 0)/(residueUnitCount m:ℝ)) =
      ∑ m∈S, a m/(residueUnitCount m:ℝ) := by
  simp_rw [ite_div, zero_div, ←sum_filter]
  have h : T.filter (·∈S) = S := by
    ext m
    exact ⟨fun H => (mem_filter.mp H).2,fun H => mem_filter.mpr ⟨hST H,H⟩⟩
  rw [h]

private theorem signed_mass_eq (h : K[X]) {n : ℕ} (nn : 100≤n) :
    localMass (actualTables h n).support (actualTables h n).coeff = fullMass h n := by
  let T := actualTables h n
  have H := actual_good h nn
  have A := collected_model_split T (fun m => (residueUnitCount m:ℝ)⁻¹)
  unfold localMass fullMass mass
  change (∑ m∈T.support, T.coeff m/(residueUnitCount m:ℝ)) =
    (∑ m∈T.lowerSupport, T.lowerCoeff m/(residueUnitCount m:ℝ)) -
    (1/2:ℝ)*∑ p∈T.band, (∑ m∈T.upperSupport p, T.upperCoeff p m/(residueUnitCount m:ℝ)) /
      (residueUnitCount p:ℝ)
  simp only [div_eq_mul_inv, one_mul]
  rw [show (1/2:ℝ)=2⁻¹ by ring] at A
  rw [A]
  congr 1
  congr 1
  apply sum_congr rfl
  intro p hp
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro d hd
  obtain ⟨mp,ip,zp,_⟩ := (H.bandSpec p).mp hp
  have small := H.smallUpper p hp d hd
  have cop := ip.coprime_iff_not_dvd.mpr (not_dvd_small mp ip zp small)
  rw [residue_unit_mul mp small.1 cop, Nat.cast_mul, mul_inv]
  ring

theorem majorant_mass_eq (h : K[X]) {n : ℕ} (nn : 100≤n) :
    majorantMass h n =
      2*mass h (zDegree n) (ordinaryLevelDegree n) true - fullMass h n := by
  have eq :
      majorantMass h n = 2*mass h (zDegree n) (ordinaryLevelDegree n) true -
        localMass (actualTables h n).support (actualTables h n).coeff := by
    unfold majorantMass mass localMass majorCoeff
    simp_rw [sub_div, mul_div_assoc]
    rw [sum_sub_distrib,←mul_sum,
      lift_sum (show upperSupport h n ⊆ majorSupport h n from subset_union_left),
      lift_sum (show (actualTables h n).support ⊆ majorSupport h n from subset_union_right)]
    rfl
  rw [eq,signed_mass_eq h nn]

theorem majorant_mass_bound (h : K[X]) (hh : h ≠ 0) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ n in atTop, |majorantMass h n| ≤ C/n := by
  obtain ⟨A,A0,HA⟩ := actual_mass_bound h hh
  obtain ⟨B,B0,HB⟩ := full_mass_bound h hh
  refine ⟨2*A+B,by positivity,?_⟩
  filter_upwards [HA,HB,eventually_ge_atTop (100:ℕ)] with n ha hb hn
  rw [majorant_mass_eq h hn]
  calc
    _ ≤ 2*|mass h (zDegree n) (ordinaryLevelDegree n) true|+|fullMass h n| := by
      simpa only [abs_mul, show |(2:ℝ)|=2 by norm_num] using
        abs_sub (2*mass h (zDegree n) (ordinaryLevelDegree n) true) (fullMass h n)
    _ ≤ 2*(A/n)+B/n := add_le_add (mul_le_mul_of_nonneg_left (ha true) (by norm_num)) hb
    _ = _ := by ring

end SuperPolyChar2.Part54CMajorantModel

#print axioms SuperPolyChar2.Part54CMajorantModel.majorant_mass_eq
#print axioms SuperPolyChar2.Part54CMajorantModel.majorant_mass_bound
