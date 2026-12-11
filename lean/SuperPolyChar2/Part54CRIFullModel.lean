import SuperPolyChar2.Part54CRIActualMass

/-! # Absolute full collected H model bound at the actual ordinary cutoffs -/
namespace SuperPolyChar2.Part54CRIFullModel

open Filter Finset Polynomial
open Part54CRIUpperMass Part54CRIActualMass Part55ChenThreshold
open Part55OrdinaryActualTables Part55OrdinaryProfile Part47e Char2Chowla.Part27a1
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def fullMass (h : K[X]) (n : ℕ) : ℝ :=
  mass h (zDegree n) (ordinaryLevelDegree n) false -
    (1/2:ℝ)*∑ p∈band (K:=K) n,
      mass h (zDegree n) (ordinaryLevelDegree n-p.natDegree) true / residueUnitCount p

theorem full_mass_bound (h : K[X]) (hh : h ≠ 0) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ n in atTop, |fullMass h n| ≤ C/n := by
  obtain ⟨A,A0,HA⟩ := actual_mass_bound h hh
  obtain ⟨B,B0,HB⟩ := actual_marked_mass_bound h hh
  obtain ⟨D,D0,HD⟩ := actual_marked_recip_bound (K:=K)
  refine ⟨A+(1/2:ℝ)*(B*D),by positivity,?_⟩
  filter_upwards [HA,HB,HD] with n ha hb hd
  let M (p : K[X]) := mass h (zDegree n) (ordinaryLevelDegree n-p.natDegree) true
  have sb : |∑ p∈band (K:=K) n, M p / (residueUnitCount p:ℝ)| ≤ (B/n)*D := by
    calc
      _ ≤ ∑ p∈band (K:=K) n, |M p / (residueUnitCount p:ℝ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ p∈band (K:=K) n, (B/n)*(residueUnitCount p:ℝ)⁻¹ := by
        apply sum_le_sum
        intro p hp
        rw [abs_div,abs_of_nonneg (by positivity : 0≤(residueUnitCount p:ℝ)),div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hb p hp) (by positivity)
      _ ≤ _ := by
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left hd (by positivity)
  unfold fullMass
  calc
    _ ≤ |mass h (zDegree n) (ordinaryLevelDegree n) false| +
        (1/2:ℝ)*|∑ p∈band (K:=K) n, M p/(residueUnitCount p:ℝ)| := by
      simpa only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)] using
        abs_sub (mass h (zDegree n) (ordinaryLevelDegree n) false)
          ((1/2:ℝ)*∑ p∈band (K:=K) n, M p/(residueUnitCount p:ℝ))
    _ ≤ A/n+(1/2:ℝ)*((B/n)*D) :=
      add_le_add (ha false) (mul_le_mul_of_nonneg_left sb (by norm_num))
    _ = _ := by ring

theorem full_prime_model_bound (h : K[X]) (hh : h ≠ 0) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ n in atTop,
      |∑ m∈(actualTables h n).support, (actualTables h n).coeff m*primeModel n m| ≤
        (Iq K n:ℝ)*(C/n) := by
  obtain ⟨C,C0,H⟩ := full_mass_bound h hh
  refine ⟨C,C0,?_⟩
  filter_upwards [H,eventually_ge_atTop (100:ℕ)] with n hn nn
  have split := prime_model_split (actualTables h n) (actual_good h nn)
  change _ = (Iq K n:ℝ)*fullMass h n at split
  rw [split,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Iq K n:ℝ))]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

end SuperPolyChar2.Part54CRIFullModel

#print axioms SuperPolyChar2.Part54CRIFullModel.full_mass_bound
#print axioms SuperPolyChar2.Part54CRIFullModel.full_prime_model_bound
