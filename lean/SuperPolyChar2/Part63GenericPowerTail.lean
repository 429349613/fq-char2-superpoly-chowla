import SuperPolyChar2.Part53AdditiveVaughanArithmetic

/-! Finite, generic prime-power tail. Extracted from the project's
Part53AdditiveMinorArc to avoid depending on binary minor arcs for the
moving-target prime-count comparison. -/
namespace SuperPolyChar2.Part63.GenericPowerTail
open Polynomial Finset SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open SuperPolyChar2.Part52PrimeVaughan SuperPolyChar2.Part53AdditiveVaughanArithmetic
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
noncomputable section

/-- Reindex the additive Mangoldt sum as prime powers without assuming the
phase is multiplicative. The phase is applied at the actual polynomial P^e. -/
theorem mangoldt_phase_prime_powers {K : Type*} [Field K] [Fintype K]
    (phase : K[X] → ℝ) (n : ℕ) :
    (∑ G ∈ monics K n, (mangoldt G : ℝ)*phase G) =
    ∑ d ∈ n.divisors, ∑ P ∈ monicIrredFinsetK K d, (d:ℝ)*phase (P^(n/d)) := by
  have he (G) (hg : G∈monics K n) : G.natDegree=n := (mem_monic_layer.mp hg).2
  rw [sum_congr rfl (fun G hg => by rw [mangoldt,he G hg])]
  simp only [primePowerWeight,Int.cast_sum,sum_mul,Int.cast_ite,Int.cast_natCast,Int.cast_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_comm]
  apply sum_congr rfl
  intro P hp
  obtain ⟨pm,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hp
  let Q := P^(n/d)
  have qm : Q.Monic := pm.pow _
  have qd : Q.natDegree=n := by
    dsimp [Q]
    rw [pm.natDegree_pow,pd,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
  change (∑ G ∈ monics K n, (if Q ∣ G then (d:ℝ) else 0)*phase G) = (d:ℝ)*phase Q
  rw [sum_eq_single Q]
  · simp
  · intro G hg hne
    have nd : ¬ Q ∣ G := by
      intro h
      exact hne (eq_of_monic_of_dvd_of_natDegree_le qm (mem_monic_layer.mp hg).1 h
        (by rw [he G hg,qd]))
    simp [nd]
  · intro h
    exact (h (mem_monic_layer.mpr ⟨qm,qd⟩)).elim

/-- Proper-prime-power error valid for an arbitrary bounded additive phase,
not a multiplicative character. -/
theorem additive_proper_prime_power_error {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (phase : K[X] → ℝ) (hp : ∀ G, |phase G|≤1) {n : ℕ} (hn : 0<n) :
    |(∑ G ∈ monics K n, (mangoldt G : ℝ)*phase G) -
        (n:ℝ)*∑ P ∈ monicIrredFinsetK K n, phase P| ≤
        (n:ℝ)*(Real.sqrt (qK K))^n := by
  rw [mangoldt_phase_prime_powers]
  let row (d : ℕ) := ∑ P ∈ monicIrredFinsetK K d,(d:ℝ)*phase (P^(n/d))
  have er : (∑ d ∈ n.divisors,row d) - (n:ℝ)*∑ P ∈ monicIrredFinsetK K n, phase P =
      ∑ d ∈ n.properDivisors, row d := by
    rw [← Nat.insert_self_properDivisors hn.ne',sum_insert Nat.self_notMem_properDivisors]
    simp only [row,Nat.div_self hn,pow_one,←mul_sum]
    ring
  change |(∑ d ∈ n.divisors,row d) - (n:ℝ)*∑ P ∈ monicIrredFinsetK K n, phase P| ≤ _
  rw [er]
  have q0 := (qK_cast_pos (K:=K)).le
  have q1 : (1:ℝ)≤qK K := by linarith [qK_cast_ge_two (K:=K)]
  have root1 := Real.one_le_sqrt.mpr q1
  have bound (d : ℕ) (hd : d∈n.properDivisors) : |row d|≤(Real.sqrt (qK K))^n := by
    obtain ⟨hdn,lt⟩ := Nat.mem_properDivisors.mp hd
    have dp := Nat.pos_of_mem_properDivisors hd
    have twice : 2*d≤n := by
      obtain ⟨k,rfl⟩ := hdn
      by_cases hk : 2≤k
      · simpa [mul_comm] using Nat.mul_le_mul_left d hk
      · interval_cases k <;> simp_all
    have rowbd : |row d| ≤ d * (Iq K d : ℝ) := by
      apply (abs_sum_le_sum_abs ..).trans
      calc
        _ ≤ ∑ _P ∈ monicIrredFinsetK K d,(d:ℝ) := sum_le_sum fun P _ => by
          rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ))]
          exact mul_le_of_le_one_right (by positivity) (hp _)
        _ = _ := by simp only [sum_const,nsmul_eq_mul,Iq];ring
    calc |row d| ≤ d*(Iq K d:ℝ) := rowbd
         _ ≤ (qK K:ℝ)^d := by exact_mod_cast Iq_upper_bound (K:=K) dp
         _ = (Real.sqrt (qK K))^(2*d) := by rw [pow_mul,Real.sq_sqrt q0]
         _ ≤ _ := pow_le_pow_right₀ root1 twice
  apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum bound).trans ?_)
  have count : n.properDivisors.card ≤ n := by
    simpa using (card_le_card (show n.properDivisors ⊆ range n from
      fun d hd => mem_range.mpr (Nat.mem_properDivisors.mp hd).2))
  simp only [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)

end
end SuperPolyChar2.Part63.GenericPowerTail
