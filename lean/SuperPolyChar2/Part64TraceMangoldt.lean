import SuperPolyChar2.Part64Trace


/-! # Purely finite trace-stratum von Mangoldt masses
Sum the pointwise divisor identity `Λ * 1 = deg` on one trace class.
Every proper divisor has exactly the same number of completions in each
trace class; the full-degree divisor is the unknown mass itself. -/
namespace SuperPolyChar2.Part64
open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part46h1 Part53AdditiveVaughanArithmetic
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

private def traceIndicator (a : K) (F : K[X]) : ℝ := if coeffTrace F=a then 1 else 0

private theorem monics_zero : monics K 0 = {1} := by
  ext P
  rw [mem_monic_layer, mem_singleton]
  constructor
  · rintro ⟨hm, hd⟩
    have hc := hm.coeff_natDegree
    rw [hd] at hc
    calc P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hd
      _ = 1 := by rw [hc, C_1]
  · rintro rfl
    exact ⟨monic_one, natDegree_one⟩

private theorem trace_completion {r d : ℕ} (hd : d<r) (a : K) {D : K[X]}
    (hD : D ∈ monics K d) :
    (∑ G∈monics K (r-d), (mangoldt D : ℝ)*traceIndicator a (D*G)) =
      (mangoldt D : ℝ)*(qK K:ℝ)^(r-d-1) := by
  obtain ⟨dm, dd⟩ := mem_monic_layer.mp hD
  have hshift (G : K[X]) (hG : G ∈ monics K (r-d)) :
      traceIndicator a (D*G) = traceIndicator (a-coeffTrace D) G := by
    rw [traceIndicator, traceIndicator, coeffTrace_mul dm (mem_monic_layer.mp hG).1]
    exact if_congr (by rw [← eq_sub_iff_add_eq', eq_comm] : _ ↔ _) rfl rfl
  rw [sum_congr rfl (fun G hG => congrArg ((mangoldt D : ℝ)*·) (hshift G hG)), ← mul_sum]
  refine congrArg ((mangoldt D : ℝ)*·) ?_
  unfold traceIndicator
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  change ((traceStratum K (r-d) (a-coeffTrace D)).card : ℝ) = _
  rw [traceStratum_card (by omega), Nat.cast_pow]

private theorem trace_mangoldt_balance {r : ℕ} (hr : 0<r) (a : K) :
    (∑ d∈range r, ∑ D∈monics K d, (mangoldt D : ℝ)*(qK K:ℝ)^(r-d-1)) +
      (∑ F∈traceStratum K r a, (mangoldt F : ℝ)) =
        (r : ℝ)*(qK K : ℝ)^(r-1) := by
  have hn :
      (∑ F∈monics K r, (convolution mangoldt (fun _ => 1) F : ℝ) * traceIndicator a F) =
        (r : ℝ)*(qK K : ℝ)^(r-1) := by
    calc
      _ = ∑ F∈traceStratum K r a, (r : ℝ) := by
        simp only [traceStratum, sum_filter, traceIndicator]
        apply sum_congr rfl
        intro F hF
        obtain ⟨fm, fd⟩ := mem_monic_layer.mp hF
        rw [convolution_mangoldt_one fm, fd, Int.cast_natCast, mul_ite, mul_one, mul_zero]
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, traceStratum_card hr, Nat.cast_pow, mul_comm]
  rw [phase_layer_convolution mangoldt (fun _ => 1) (traceIndicator a) r,
    sum_range_succ] at hn
  simp only [Int.cast_one, mul_one] at hn
  have low :
      (∑ d∈range r, ∑ D∈monics K d, ∑ G∈monics K (r-d),
        (mangoldt D : ℝ)*traceIndicator a (D*G)) =
      ∑ d∈range r, ∑ D∈monics K d, (mangoldt D : ℝ)*(qK K:ℝ)^(r-d-1) :=
    sum_congr rfl (fun _ hd => sum_congr rfl (fun _ hD => trace_completion (mem_range.mp hd) a hD))
  have top :
      (∑ D∈monics K r, ∑ G∈monics K (r-r), (mangoldt D : ℝ)*traceIndicator a (D*G)) =
        ∑ F∈traceStratum K r a, (mangoldt F : ℝ) := by
    rw [Nat.sub_self, monics_zero, traceStratum, sum_filter]
    apply sum_congr rfl
    intro D _
    simp only [sum_singleton, mul_one, traceIndicator, mul_ite, mul_one, mul_zero]
  rwa [low, top] at hn

private theorem trace_partition (r : ℕ) :
    (∑ b : K, ∑ F∈traceStratum K r b, (mangoldt F : ℝ)) =
      ∑ F∈monics K r, (mangoldt F : ℝ) :=
  sum_fiberwise_of_maps_to (fun F _ => mem_univ (coeffTrace F)) _
 
/-- Exact trace-class von Mangoldt mass from the pointwise convolution
identity and induction on the proper divisor degree. No estimates for
L-functions or irreducible counts are used. -/
theorem mangoldt_traceStratum {r : ℕ} (hr : 0<r) (a : K) :
    (∑ F∈traceStratum K r a, (mangoldt F : ℝ)) = (qK K : ℝ)^(r-1) := by
  induction r using Nat.strong_induction_on generalizing a with
  | ind r ih =>
    have hh := trace_mangoldt_balance hr a
    let row (d : ℕ) := ∑ D∈monics K d, (mangoldt D : ℝ)*(qK K:ℝ)^(r-d-1)
    let c : ℝ := (qK K:ℝ)^(r-1)
    have row_eq (d : ℕ) (hd : d ∈ range r) : row d = if d=0 then 0 else c := by
      by_cases dz : d=0
      · subst d
        dsimp only [row]
        rw [monics_zero, sum_singleton]
        simp [mangoldt, Part52PrimeVaughan.primePowerWeight]
      · have dp : 0<d := Nat.pos_of_ne_zero dz
        have hl : d<r := mem_range.mp hd
        have ht := trace_partition (K:=K) d
        have hc := sum_congr rfl (fun (b : K) (_ : b∈univ) => ih d hl dp b)
        rw [hc, sum_const, nsmul_eq_mul, card_univ] at ht
        rw [ite_eq_right dz]
        dsimp only [row, c]
        rw [← sum_mul, ← ht]
        change (qK K:ℝ)*(qK K:ℝ)^(d-1)*(qK K:ℝ)^(r-d-1) = _
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
    have rzero : 0∈range r := mem_range.mpr hr
    have low : (∑ d∈range r, row d) = ((r-1 : ℕ):ℝ)*c := by
      rw [sum_congr rfl row_eq, ← sum_erase_add _ _ rzero]
      simp only [ite_true, add_zero]
      rw [sum_congr rfl (fun d hd => ite_eq_right (ne_of_mem_erase hd)), sum_const,
        nsmul_eq_mul, card_erase_of_mem rzero, card_range]
    change (∑ d∈range r, row d) + _ = (r:ℝ)*c at hh
    rw [low, Nat.cast_sub hr, Nat.cast_one] at hh
    change _ = c
    linarith only [hh]

theorem mangoldt_monic_total {r : ℕ} (hr : 0<r) :
    (∑ F∈monics K r, (mangoldt F : ℝ)) = (qK K : ℝ)^r := by
  rw [← trace_partition]
  simp_rw [mangoldt_traceStratum hr]
  rw [sum_const, nsmul_eq_mul, card_univ]
  change (qK K : ℝ)*(qK K : ℝ)^(r-1) = _
  rw [← pow_succ', show r-1+1=r by omega]


/-- Remove one prescribed trace: exactly a (1-1/q) fraction of the
degree-`r` von Mangoldt mass remains. -/
theorem mangoldt_avoid_trace {r : ℕ} (hr : 0<r) (a : K) :
    (∑ F∈(monics K r).filter (fun F => coeffTrace F ≠ a), (mangoldt F : ℝ)) =
      (qK K : ℝ)^r - (qK K : ℝ)^(r-1) := by
  have h :
      (∑ F∈(monics K r).filter (fun F => coeffTrace F ≠ a), (mangoldt F : ℝ)) +
       (∑ F∈traceStratum K r a, (mangoldt F : ℝ)) =
       ∑ F∈monics K r, (mangoldt F : ℝ) := by
    simp only [traceStratum, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro F _
    by_cases hf : coeffTrace F=a <;> simp [hf]
  rw [mangoldt_monic_total hr, mangoldt_traceStratum hr] at h
  linarith only [h]

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.mangoldt_monic_total
#print axioms SuperPolyChar2.Part64.mangoldt_traceStratum
#print axioms SuperPolyChar2.Part64.mangoldt_avoid_trace
