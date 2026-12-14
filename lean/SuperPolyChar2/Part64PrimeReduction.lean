import SuperPolyChar2.Part64Definitions

/-! Removing prime powers in an unequal-degree Goldbach correlation.
The gate retains every pair of actual primes because their degrees differ. -/
namespace SuperPolyChar2.Part64

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part46h1 Part63.MovingPrimePower
open scoped Classical

noncomputable section

variable {K : Type*} [Field K] [Fintype K]

theorem short_add_mem {n : ℕ} (hn : 0 < n) {H Q : K[X]}
    (hm : H.Monic) (hd : H.natDegree = n)
    (hQ : Q ∈ monics K (n - 1)) : Q + H ∈ monics K n := by
  obtain ⟨hq, hqd⟩ := mem_monic_layer.mp hQ
  have hlt : Q.degree < H.degree := by
    rw [degree_eq_natDegree hq.ne_zero, degree_eq_natDegree hm.ne_zero, hqd, hd]
    exact_mod_cast (Nat.sub_lt hn (by decide : 0 < (1 : ℕ)))
  rw [add_comm]
  exact mem_monic_layer.mpr
    ⟨hm.add_of_left hlt, (natDegree_add_eq_left_of_degree_lt hlt).trans hd⟩

omit [Fintype K] in
theorem gate_of_unequal_primes {n : ℕ} (hn : 0 < n) {Q H : K[X]}
    (qm : Q.Monic) (qd : Q.natDegree = n - 1) (qi : Irreducible Q)
    (pm : (Q + H).Monic) (pd : (Q + H).natDegree = n)
    (pi : Irreducible (Q + H)) : IsCoprime H Q := by
  apply IsCoprime.symm
  apply qi.coprime_iff_not_dvd.mpr
  intro hdiv
  have e := eq_of_monic_of_associated qm pm (qi.associated_of_dvd pi (dvd_add dvd_rfl hdiv))
  have hne : n - 1 ≠ n := by omega
  exact hne (qd.symm.trans ((congrArg natDegree e).trans pd))

theorem primeMass_sum_eq_count {n : ℕ} (hn : 0 < n) {H : K[X]}
    (hm : H.Monic) (hd : H.natDegree = n) :
    (∑ Q ∈ monics K (n - 1),
        if IsCoprime H Q then primeMass (n - 1) Q * primeMass n (Q + H) else 0) =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * SuperPolyChar2.Part64.count n H := by
  calc
    _ = ∑ _Q ∈ shortPrimePairs n H, (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      rw [shortPrimePairs, sum_filter]
      apply sum_congr rfl
      intro Q hQ
      have hP := short_add_mem hn hm hd hQ
      by_cases hq : Irreducible Q <;> by_cases hp : Irreducible (Q + H)
      · obtain ⟨qm, qd⟩ := mem_monic_layer.mp hQ
        obtain ⟨pm, pd⟩ := mem_monic_layer.mp hP
        simp [primeMass, gate_of_unequal_primes hn qm qd hq pm pd hp, hq, hp, hP, mul_comm]
      · simp [primeMass, hq, hp]
      · simp [primeMass, hq, hp]
      · simp [primeMass, hq, hp]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, SuperPolyChar2.Part64.count, mul_comm]

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.short_add_mem
#print axioms SuperPolyChar2.Part64.gate_of_unequal_primes
#print axioms SuperPolyChar2.Part64.primeMass_sum_eq_count

