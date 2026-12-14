import SuperPolyChar2.Part64PrimeReduction

/-! Unequal scales do not cost an extra square-root estimate: the reflected
short layer is an exact subset of the long layer. -/
namespace SuperPolyChar2.Part64

open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part46h1 Part63.MovingPrimePower Part53AdditiveVaughanArithmetic
open scoped Classical Topology

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem weighted_power_row {r : ℕ} (hr : 0 < r) {C : ℝ} (hC : 0 < C)
    (w : K[X] → ℝ) (hw : ∀ F, |w F| ≤ C) :
    |(∑ F ∈ monics K r, Lambda F * w F) -
      ∑ F ∈ monics K r, primeMass r F * w F| ≤
      C * ((r : ℝ) * (Real.sqrt (qK K)) ^ r) := by
  let phase : K[X] → ℝ := fun F => w F / C
  have hp (F : K[X]) : |phase F| ≤ 1 := by
    dsimp only [phase]
    rw [abs_div, abs_of_pos hC, div_le_iff₀ hC, one_mul]
    exact hw F
  have h := Part63.GenericPowerTail.additive_proper_prime_power_error phase hp hr
  have e₁ : C * (∑ F ∈ monics K r, (mangoldt F : ℝ) * phase F) =
      ∑ F ∈ monics K r, Lambda F * w F := by
    rw [mul_sum]
    apply sum_congr rfl
    intro F _
    simp only [phase, Lambda]
    field_simp
  have e₂ : C * ((r : ℝ) * ∑ P ∈ monicIrredFinsetK K r, phase P) =
      ∑ F ∈ monics K r, primeMass r F * w F := by
    have e : (monics K r).filter Irreducible = monicIrredFinsetK K r := rfl
    rw [← e, sum_filter, mul_sum, mul_sum]
    apply sum_congr rfl
    intro F _
    by_cases hi : Irreducible F
    · simp only [primeMass, ite_eq_left hi, phase]
      field_simp
    · simp [primeMass, hi]
  rw [← e₁, ← e₂, ← mul_sub, abs_mul, abs_of_pos hC]
  exact mul_le_mul_of_nonneg_left h hC.le

def mixedMangoldt (n : ℕ) (H : K[X]) : ℝ :=
  ∑ Q ∈ monics K (n - 1), if IsCoprime H Q then Lambda Q * Lambda (Q + H) else 0

theorem forward_gap {n : ℕ} (hn : 1 < n) {H : K[X]} (ha : Part64.Admissible n H) :
    |mixedMangoldt n H -
      ∑ Q ∈ monics K (n-1), if IsCoprime H Q then
        primeMass (n-1) Q * Lambda (Q+H) else 0| ≤
      (n:ℝ) * (((n-1:ℕ):ℝ) * (Real.sqrt (qK K)) ^ (n-1)) := by
  let w : K[X] → ℝ := fun Q =>
    if Q ∈ monics K (n-1) ∧ IsCoprime H Q then Lambda (Q+H) else 0
  have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hw (Q : K[X]) : |w Q| ≤ n := by
    unfold w
    split
    · rename_i h
      exact Lambda_bound (by omega) (short_add_mem (by omega) ha.1 ha.2.1 h.1)
    · simp [hnp.le]
  have eq (A : K[X] → ℝ) :
      (∑ Q ∈ monics K (n-1), A Q * w Q) =
        ∑ Q ∈ monics K (n-1), if IsCoprime H Q then A Q * Lambda (Q+H) else 0 := by
    apply sum_congr rfl
    intro Q hQ
    by_cases hJ : IsCoprime H Q <;> simp [w, hJ, hQ]
  have h := weighted_power_row (r := n-1) (by omega) hnp w hw
  rw [eq, eq] at h
  exact h

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.weighted_power_row
#print axioms SuperPolyChar2.Part64.forward_gap

