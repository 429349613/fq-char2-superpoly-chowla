import SuperPolyChar2.Part53RayEuler

/-! # Isolating exceptional reciprocal roots in an actual joint prime sum -/
namespace SuperPolyChar2.Part53RayPrime
open Polynomial Finset Char2Chowla.Part27a1
open Part53RayEuler Part53RaySeries
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

omit [Fintype K] in
def valueOnMonics (v : MonicWeight K) (P : K[X]) : ℂ :=
  if h : P.Monic then v.value P h else 0

omit [Fintype K] in
private theorem value_bound (v : MonicWeight K)
    (vb : ∀ P (hP : P.Monic), ‖v.value P hP‖ ≤ 1) (P : K[X]) :
    ‖valueOnMonics v P‖ ≤ 1 := by
  by_cases h : P.Monic
  · simpa only [valueOnMonics,dite_eq_left h] using vb P h
  · simp [valueOnMonics,h]

theorem proper_prime_power_error [CharP K 2] (v : MonicWeight K)
    (vb : ∀ P (hP : P.Monic), ‖v.value P hP‖ ≤ 1)
    {n : ℕ} (hn : 0<n) :
    ‖v.trace n - n * ∑ P ∈ monicIrredFinsetK K n, valueOnMonics v P‖ ≤
      (n:ℝ)*(Real.sqrt (qK K))^n := by
  classical
  have q0 := (qK_cast_pos (K:=K)).le
  have q1 : (1:ℝ)≤qK K := by linarith [qK_cast_ge_two (K:=K)]
  have root1 := Real.one_le_sqrt.mpr q1
  let row (d : ℕ) := ∑ P ∈ monicIrredFinsetK K d,(d:ℂ)*(valueOnMonics v P)^(n/d)
  have er : v.trace n - n*∑ P ∈ monicIrredFinsetK K n, valueOnMonics v P =
      ∑ d ∈ n.properDivisors, row d := by
    change (∑ d ∈ n.divisors,row d) - _ = _
    rw [←Nat.insert_self_properDivisors hn.ne',sum_insert Nat.self_notMem_properDivisors]
    simp only [Nat.div_self hn,pow_one,←mul_sum,row]
    ring
  have bound (d : ℕ) (hd : d∈n.properDivisors) : ‖row d‖≤(Real.sqrt (qK K))^n := by
    obtain ⟨hdn,lt⟩ := Nat.mem_properDivisors.mp hd
    have dp := Nat.pos_of_mem_properDivisors hd
    have twice : 2*d≤n := by
      obtain ⟨k,rfl⟩ := hdn
      by_cases hk : 2≤k
      · simpa [mul_comm] using Nat.mul_le_mul_left d hk
      · interval_cases k <;> simp_all
    have rowbd : ‖row d‖ ≤ d * (Iq K d : ℝ) := by
      apply (norm_sum_le ..).trans
      calc
        _ ≤ ∑ _P ∈ monicIrredFinsetK K d,(d:ℝ) := sum_le_sum fun P _ => by
          rw [norm_mul,norm_pow,Complex.norm_natCast]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _)
            (value_bound v vb P))
        _ = _ := by simp only [sum_const,nsmul_eq_mul,Iq];ring
    calc ‖row d‖ ≤ d*(Iq K d:ℝ) := rowbd
         _ ≤ (qK K:ℝ)^d := by exact_mod_cast Iq_upper_bound (K:=K) dp
         _ = (Real.sqrt (qK K))^(2*d) := by rw [pow_mul,Real.sq_sqrt q0]
         _ ≤ _ := pow_le_pow_right₀ root1 twice
  rw [er]
  apply (norm_sum_le ..).trans ((sum_le_sum bound).trans ?_)
  have count : n.properDivisors.card ≤ n := by
    simpa using (card_le_card (show n.properDivisors ⊆ range n from
      fun d hd => mem_range.mpr (Nat.mem_properDivisors.mp hd).2))
  simp only [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)

/-- Keep every indicated root exactly, while estimating all remaining
roots by the radius R and removing higher prime powers explicitly. -/
theorem ray_prime_exceptional_error [CharP K 2] {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k →* ℂ) {d : ℕ} (a : Fin d → ℂ) (saved : Finset (Fin d))
    (t : ∀ n : ℕ, 1 ≤ n → (rayWeight M k chi).trace n = -(∑ i, (a i)^n))
    {R : ℝ} (hR : ∀ i ∉ saved, ‖a i‖ ≤ R) {n : ℕ} (hn : 0 < n) :
    ‖(n:ℂ) * (∑ P ∈ monicIrredFinsetK K n, valueOnMonics (rayWeight M k chi) P) +
        (∑ i ∈ saved, (a i)^n)‖ ≤
      ((univ \ saved).card:ℝ)*R^n + (n:ℝ)*(Real.sqrt (qK K))^n := by
  let v := rayWeight M k chi
  let p := (n:ℂ) * (∑ P ∈ monicIrredFinsetK K n, valueOnMonics v P)
  let E := ∑ i ∈ saved, (a i)^n
  let S := univ \ saved
  change ‖p+E‖ ≤ (S.card:ℝ)*R^n + _
  have split : (∑ i, (a i)^n) = (∑ i ∈ S, (a i)^n) + E :=
    (Finset.sum_sdiff (subset_univ saved)).symm
  have te : v.trace n = -((∑ i ∈ S, (a i)^n) + E) := (t n hn).trans (congrArg Neg.neg split)
  have repr : p+E = -(∑ i ∈ S, (a i)^n) - (v.trace n-p) := by rw [te];ring
  rw [repr]
  have er := proper_prime_power_error v (norm_rayValue_le hm k chi) hn
  change ‖v.trace n - p‖ ≤ _ at er
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  apply add_le_add _ er
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ S, R^n := sum_le_sum fun i hi => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hR i (mem_sdiff.mp hi).2) _
    _ = _ := by simp only [sum_const,nsmul_eq_mul]

end
end SuperPolyChar2.Part53RayPrime
#print axioms SuperPolyChar2.Part53RayPrime.ray_prime_exceptional_error
