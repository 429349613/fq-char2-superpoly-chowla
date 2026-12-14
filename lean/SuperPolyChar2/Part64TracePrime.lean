import SuperPolyChar2.Part64TraceMangoldt
import SuperPolyChar2.Part63GenericPowerTail

/-! S104/P5: remove one trace from a true prime box. The bound is uniform
in the trace and the finite field, with the explicit cutoff r ≥ 7. -/
namespace SuperPolyChar2.Part64
open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part46h1 Part53AdditiveVaughanArithmetic
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

private theorem q_two_le : (2:ℝ) ≤ qK K := by
  exact_mod_cast (show 1 < qK K from Fintype.one_lt_card)

private theorem weighted_prime_count_le {d : ℕ} (hd : 0<d) :
    (d:ℝ)*Iq K d ≤ (qK K:ℝ)^d := by
  have h := Part63.GenericPowerTail.mangoldt_phase_prime_powers (K:=K) (fun _ => 1) d
  simp only [mul_one, sum_const, nsmul_eq_mul] at h
  rw [mangoldt_monic_total hd] at h
  rw [h]
  change (d:ℝ)*Iq K d ≤ ∑ e∈d.divisors, (Iq K e:ℝ)*e
  rw [mul_comm]
  exact single_le_sum (f:=fun e => (Iq K e:ℝ)*e) (fun _ _ => by positivity)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hd.ne'⟩)

private theorem proper_le_half {r d : ℕ} (hd : d∈r.properDivisors) : d ≤ r/2 := by
  obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hd
  obtain ⟨j,rfl⟩ := dv
  have hj : 2 ≤ j := by
    by_contra! h
    interval_cases j <;> simp_all
  have h := Nat.mul_le_mul_left d hj
  omega

/-- Total Mangoldt weight of proper prime powers in degree r. We keep
the integer cutoff ⌊r/2⌋ rather than replacing it with r/2. -/
theorem trace_proper_power_mass (K : Type*) [Field K] [Fintype K] {r : ℕ}
    (hr : 7≤r) :
    (∑ d∈r.properDivisors, (d:ℝ)*Iq K d) ≤ (qK K:ℝ)^r/8 := by
  let q : ℝ := qK K
  have hq : 2 ≤ q := q_two_le (K:=K)
  have hq1 : 1 ≤ q := by linarith
  have hqp (e : ℕ) : 0≤q^e := pow_nonneg (by linarith only [hq]) _
  have hgeom (m : ℕ) : (∑ d∈range (m+1), q^d) ≤ 2*q^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, pow_succ]
      linarith only [ih, mul_le_mul_of_nonneg_left hq (hqp m)]
  have hhset : r.properDivisors ⊆ range (r/2+1) :=
    fun _ hd => mem_range.mpr (Nat.lt_succ_of_le (proper_le_half hd))
  calc
    _ ≤ ∑ d ∈ r.properDivisors, q^d :=
      sum_le_sum (fun _ hd => weighted_prime_count_le (Nat.pos_of_mem_properDivisors hd))
    _ ≤ ∑ d ∈ range (r/2+1), q^d :=
      sum_le_sum_of_subset_of_nonneg hhset (fun d _ _ => hqp d)
    _ ≤ 2*q^(r/2) := hgeom (r/2)
    _ ≤ _ := by
      have h16 : (16:ℝ) ≤ q^(r-r/2) := calc
        16 = (2:ℝ)^4 := by norm_num
        _ ≤ q^4 := pow_le_pow_left₀ (by norm_num) hq _
        _ ≤ _ := pow_le_pow_right₀ hq1 (by omega)
      have hfac := mul_le_mul_of_nonneg_left h16 (hqp (r/2))
      rw [← pow_add, show r/2+(r-r/2)=r by omega] at hfac
      change 2*q^(r/2) ≤ q^r/8
      linarith only [hfac]

/-- True monic primes with one forbidden coefficient trace removed. -/
def allowedTracePrimes (K : Type*) [Field K] [Fintype K] (r : ℕ) (a : K) :
    Finset K[X] := (monicIrredFinsetK K r).filter fun P => coeffTrace P ≠ a

private theorem trace_avoid_power_split {r : ℕ} (hr : 0<r) (a : K) :
    (∑ F∈(monics K r).filter (fun F => coeffTrace F ≠ a), (mangoldt F : ℝ)) =
      (r:ℝ)*(allowedTracePrimes K r a).card +
      ∑ d∈r.properDivisors, ∑ P∈monicIrredFinsetK K d,
        if coeffTrace (P^(r/d)) ≠ a then (d:ℝ) else 0 := by
  let phase : K[X] → ℝ := fun F => if coeffTrace F ≠ a then 1 else 0
  have eqmul (c : ℝ) (F : K[X]) :
      c * phase F = if coeffTrace F ≠ a then c else 0 := by simp [phase, mul_ite]
  have h := Part63.GenericPowerTail.mangoldt_phase_prime_powers phase r
  simp_rw [eqmul] at h
  rw [← sum_filter] at h
  rw [h, ← Nat.insert_self_properDivisors hr.ne', sum_insert Nat.self_notMem_properDivisors]
  simp only [Nat.div_self hr, pow_one]
  congr 1
  rw [allowedTracePrimes, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- The elementary count actually leaves at least 3/8 of q^r/r. -/
theorem trace_prime_lower_strong {r : ℕ} (hr : 7≤r) (a : K) :
    3*(qK K:ℝ)^r/(8*(r:ℝ)) ≤ (allowedTracePrimes K r a).card := by
  have rp : 0<r := by omega
  have h := trace_avoid_power_split rp a
  rw [mangoldt_avoid_trace rp a] at h
  have hu :
      (∑ d∈r.properDivisors, ∑ P∈monicIrredFinsetK K d,
        if coeffTrace (P^(r/d)) ≠ a then (d:ℝ) else 0) ≤ (qK K:ℝ)^r/8 := by
    apply le_trans _ (trace_proper_power_mass K hr)
    apply sum_le_sum
    intro d _
    calc
      _ ≤ ∑ _P∈monicIrredFinsetK K d, (d:ℝ) := by
        exact sum_le_sum (fun P _ => by split_ifs <;> first | exact le_rfl | positivity)
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]; rfl
  have hq := q_two_le (K:=K)
  have hp : 0 ≤ (qK K:ℝ)^(r-1) := by positivity
  have mid := mul_le_mul_of_nonneg_left hq hp
  rw [← pow_succ, show r-1+1=r by omega] at mid
  apply (div_le_iff₀ (by positivity : 0 < 8*(r:ℝ))).mpr
  linarith only [h, hu, mid]

/-- S104/P5 in the exact forbidden trace used on the even row. -/
theorem p5_traceAxis_lower {r : ℕ} (hr : 7≤r) (Q b : K[X]) :
    (qK K:ℝ)^r/(3*(r:ℝ)) ≤
      (allowedTracePrimes K r (coeffTrace Q+coeffTrace b+1)).card := by
  have rp : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
  apply le_trans _ (trace_prime_lower_strong hr _)
  have hp : 0≤(qK K:ℝ)^r := by positivity
  apply (div_le_div_iff₀ (by positivity : 0<3*(r:ℝ)) (by positivity : 0<8*(r:ℝ))).mpr
  nlinarith only [mul_nonneg hp rp.le]

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.trace_proper_power_mass
#print axioms SuperPolyChar2.Part64.allowedTracePrimes
#print axioms SuperPolyChar2.Part64.trace_prime_lower_strong
#print axioms SuperPolyChar2.Part64.p5_traceAxis_lower
