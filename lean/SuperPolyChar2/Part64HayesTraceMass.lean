import SuperPolyChar2.Part64TraceMangoldt
import SuperPolyChar2.Part63S94Ch2Smooth

/-! Exact complex Mangoldt transforms and finite deletion cost. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part46h1 Part52PrimeVaughan Part53AdditiveVaughanArithmetic
open Part53RayEuler Part53RayPrime
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

theorem trace_mangoldt_nonneg (F : K[X]) : 0 ≤ mangoldt F := by
  unfold mangoldt primePowerWeight
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- Complex form of the independent finite prime-power readout. -/
theorem mangoldt_complex_prime_powers (phase : K[X] → ℂ) (n : ℕ) :
    (∑ G ∈ monics K n, (mangoldt G : ℂ)*phase G) =
    ∑ d ∈ n.divisors, ∑ P ∈ monicIrredFinsetK K d, (d:ℂ)*phase (P^(n/d)) := by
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
  change (∑ G ∈ monics K n, (if Q ∣ G then (d:ℂ) else 0)*phase G) = (d:ℂ)*phase Q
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

omit [Fintype K] in
private theorem weight_pow (v : MonicWeight K) (P : K[X]) (hm : P.Monic) (e : ℕ) :
    v.value (P^e) (hm.pow e) = (v.value P hm)^e := by
  induction e with
  | zero => simpa using v.one
  | succ e ih =>
    have h := congrArg (fun z : {F : K[X] // F.Monic} => v.value z.1 z.2)
      (Subtype.ext (pow_succ P e) :
        (⟨P^(e+1),hm.pow (e+1)⟩ : {F : K[X] // F.Monic}) = ⟨P^e*P,(hm.pow e).mul hm⟩)
    exact h.trans ((v.mul (hm.pow e) hm).trans (by rw [ih, pow_succ]))

theorem monicWeight_trace_mangoldt (v : MonicWeight K) (n : ℕ) :
    v.trace n = ∑ G∈monics K n, (mangoldt G:ℂ)*valueOnMonics v G := by
  rw [mangoldt_complex_prime_powers, MonicWeight.trace]
  refine sum_congr rfl (fun d _ => sum_congr rfl (fun P hp => ?_))
  have pm := (mem_monicIrredFinsetK.mp hp).1
  rw [dite_eq_left pm, valueOnMonics, dite_eq_left (pm.pow _), weight_pow v P pm]

/-- A trace-dependent phase has exactly the unconstrained trace-stratum
mass times its additive phase mass. -/
theorem mangoldt_coeffTrace_transform {r : ℕ} (hr : 0<r) (f : K → ℂ) :
    (∑ F∈monics K r, (mangoldt F:ℂ)*f (coeffTrace F)) =
      (qK K : ℂ)^(r-1) * ∑ a : K, f a := by
  rw [← sum_fiberwise_of_maps_to
    (fun F (_ : F∈monics K r) => mem_univ (coeffTrace F))]
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  have hS : (∑ F∈traceStratum K r a, (mangoldt F:ℂ)) = (qK K:ℂ)^(r-1) := by
    exact_mod_cast mangoldt_traceStratum hr a
  change (∑ F∈traceStratum K r a, (mangoldt F:ℂ)*f (coeffTrace F)) = _
  rw [sum_congr rfl (fun F hF => by rw [(mem_traceStratum.mp hF).2.2]),
    ← sum_mul, hS]

/-- All omitted prime powers cost at most deg H, independently of their
trace, finite residue and any phase of absolute value at most one. -/
theorem mangoldt_nonunit_phase_bound {D : K[X]} (hD : D ≠ 0) (r : ℕ)
    (phase : K[X] → ℂ) (hp : ∀ G, ‖phase G‖≤1) :
    ‖∑ G∈monics K r, if IsCoprime G D then 0 else (mangoldt G:ℂ)*phase G‖ ≤ D.natDegree := by
  have gate := (Part63.ch2_gate_loss (M := (1:K[X])) hD r).2
  have e : (∑ G∈monics K r, if IsCoprime G D then 0 else (mangoldt G:ℝ)) =
      Part63.ch2APraw r D 1 - Part63.ch2APgated r D 1 := by
    rw [Part63.ch2APraw, Part63.ch2APgated, ← sum_sub_distrib]
    apply sum_congr rfl
    intro G _
    by_cases hg : IsCoprime G D
    · have hu := hg.symm
      simp [Part63.movingLambda, hg, hu]
    · have hu : ¬ IsCoprime D G := fun h => hg h.symm
      simp [Part63.movingLambda, hg, hu]
  calc
    _ ≤ ∑ G∈monics K r, if IsCoprime G D then 0 else (mangoldt G:ℝ) := by
      apply (norm_sum_le ..).trans
      apply sum_le_sum
      intro G _
      by_cases hg : IsCoprime G D
      · simp [hg]
      · rw [ite_eq_right hg, ite_eq_right hg, norm_mul, Complex.norm_intCast,
          abs_of_nonneg (by exact_mod_cast trace_mangoldt_nonneg G)]
        exact mul_le_of_le_one_right (by exact_mod_cast trace_mangoldt_nonneg G) (hp G)
    _ ≤ _ := e ▸ gate

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.mangoldt_complex_prime_powers
#print axioms SuperPolyChar2.Part64.monicWeight_trace_mangoldt
#print axioms SuperPolyChar2.Part64.mangoldt_coeffTrace_transform
#print axioms SuperPolyChar2.Part64.mangoldt_nonunit_phase_bound
