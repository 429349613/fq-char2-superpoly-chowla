import SuperPolyChar2.Part53RayEuler

/-! # Exact Euler deletion for the principal joint ray character -/
namespace SuperPolyChar2.Part53RayPrincipal
open Polynomial Finset Char2Chowla.Part27a1
open Part53RayEuler Part53RaySeries Part53RayPolynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

omit [Fintype K] in
theorem value_one (M : K[X]) (k : ℕ) {P : K[X]} (hP : P.Monic) :
    rayValue M k (1 : Ray M k →* ℂ) P hP = if IsCoprime P M then 1 else 0 := by
  unfold rayValue point
  rw [← Part46l4.unit_mk_iff M P]
  split_ifs with h
  · rfl
  · rfl

/-- The principal ray contributes the geometric pole minus exactly
the powers of primes excluded by the finite modulus. -/
theorem trace_one [CharP K 2] (M : K[X]) (k : ℕ) {n : ℕ} (hn : 0<n) :
    (rayWeight M k (1 : Ray M k →* ℂ)).trace n =
      (qK K:ℂ)^n -
        ∑ d ∈ n.divisors, ∑ P ∈ monicIrredFinsetK K d, if P∣M then (d:ℂ) else 0 := by
  have total : (∑ d ∈ n.divisors,∑ _P ∈ monicIrredFinsetK K d,(d:ℂ))=(qK K:ℂ)^n := by
    simp only [sum_const,nsmul_eq_mul]
    change ∑ d ∈ n.divisors,(Iq K d:ℂ)*d=_
    exact_mod_cast (by simpa only [mul_comm] using sum_divisors_mul_Iq_eq_pow (K:=K) n hn :
      ∑ d ∈ n.divisors,Iq K d*d=qK K^n)
  rw [←total,←sum_sub_distrib]
  unfold MonicWeight.trace
  apply sum_congr rfl
  intro d hd
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro P hP
  obtain ⟨pm,_,pi⟩ := mem_monicIrredFinsetK.mp hP
  rw [dite_eq_left pm]
  change (d:ℂ)*(rayValue M k 1 P pm)^(n/d) = (d:ℂ)-(if P∣M then (d:ℂ) else 0)
  have pos : 0<n/d := Nat.div_pos (Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1)
    (Nat.pos_of_mem_divisors hd)
  rw [value_one,pi.coprime_iff_not_dvd]
  by_cases h : P∣M <;> simp [h,pos.ne']

end
end SuperPolyChar2.Part53RayPrincipal
#print axioms SuperPolyChar2.Part53RayPrincipal.trace_one