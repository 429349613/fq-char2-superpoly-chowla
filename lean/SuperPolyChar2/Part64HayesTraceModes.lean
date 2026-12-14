import SuperPolyChar2.Part64HayesTraceAP

/-! Explicit conductor cases for the depth-one character expansion.
The bounds concern the genuine ray over the given M, with any deleted
primes counted exactly once, and require no asserted primitive factor. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1
open Part46f Part46h1 Part46l4 Part53RaySeries Part53RayPolynomial Part53RayEuler Part53RayPrime
open Part53AdditiveVaughanArithmetic Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
variable {M : K[X]} {r : ℕ}

private theorem additive_char_norm (ψ : Multiplicative K →* ℂ) (a : K) :
    ‖ψ (Multiplicative.ofAdd a)‖ = 1 := by
  have h : ψ (Multiplicative.ofAdd a) ^ Fintype.card (Multiplicative K) = 1 := by
    rw [← map_pow, pow_card_eq_one, map_one]
  exact Complex.norm_eq_one_of_pow_eq_one h Fintype.card_pos.ne'

/-- The complete pure-infinity Mangoldt transform is zero for every
nontrivial additive character, with no geometric bound. -/
theorem traceRay_infty_complete_zero (ψ : Multiplicative K →* ℂ)
    (hψ : ∃ a : K, ψ (Multiplicative.ofAdd a)≠1) (hr : 0<r) :
    (∑ F ∈ monics K r, (mangoldt F:ℂ)*ψ (Multiplicative.ofAdd (coeffTrace F)))=0 := by
  obtain ⟨a,ha⟩ := hψ
  have he : (∑ b : K, ψ (Multiplicative.ofAdd (a+b))) =
      ∑ b : K, ψ (Multiplicative.ofAdd b) :=
    Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
  change (∑ b : K, ψ (Multiplicative.ofAdd a * Multiplicative.ofAdd b)) =
    ∑ b : K, ψ (Multiplicative.ofAdd b) at he
  simp only [map_mul, ← mul_sum] at he
  rw [mangoldt_coeffTrace_transform hr (fun b => ψ (Multiplicative.ofAdd b)),
    eq_zero_of_mul_eq_self_left ha he, mul_zero]

/-- A nonprincipal pure-infinity mode only pays for the finite Euler
factors omitted at primes of M. -/
theorem traceRay_infty_only (hm : M.Monic) (ψ : Multiplicative K →* ℂ)
    (hψ : ∃ a : K, ψ (Multiplicative.ofAdd a)≠1) (hr : 0<r) :
    ‖(rayWeight M 1 (jointTraceChar 1 ψ)).trace r‖ ≤ M.natDegree := by
  let f : K[X] → ℂ := fun F => ψ (Multiplicative.ofAdd (coeffTrace F))
  have hfull : (∑ F∈monics K r, (mangoldt F:ℂ)*f F)=0 :=
    traceRay_infty_complete_zero ψ hψ hr
  rw [← sub_zero (MonicWeight.trace _ _), ← hfull,
    monicWeight_trace_mangoldt, ← sum_sub_distrib]
  have he :
      (∑ F∈monics K r, ((mangoldt F:ℂ)*valueOnMonics (rayWeight M 1 (jointTraceChar 1 ψ)) F -
        (mangoldt F:ℂ)*f F)) =
      -(∑ F∈monics K r, if IsCoprime F M then 0 else (mangoldt F:ℂ)*f F) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro F hf
    have fm := (mem_monic_layer.mp hf).1
    rw [valueOnMonics, dite_eq_left fm]
    change (mangoldt F:ℂ)*rayValue M 1 (jointTraceChar 1 ψ) F fm -
        (mangoldt F:ℂ)*f F = _
    by_cases hc : IsCoprime F M
    · have hu := (unit_mk_iff M F).mpr hc
      unfold rayValue point
      rw [dite_eq_left hu, Option.elim_some, reverseUnit_one_eq_traceUnit, jointTraceChar_apply]
      simp [f, hc]
    · have hu := (unit_mk_iff M F).not.mpr hc
      simp [rayValue, point, hu, hc]
  rw [he, norm_neg]
  exact mangoldt_nonunit_phase_bound hm.ne_zero r f (fun _ => (additive_char_norm ψ _).le)

theorem traceRay_infty_modOne_zero (ψ : Multiplicative K →* ℂ)
    (hψ : ∃ a : K, ψ (Multiplicative.ofAdd a)≠1) (hr : 0<r) :
    (rayWeight (1:K[X]) 1 (jointTraceChar 1 ψ)).trace r = 0 := by
  have h := traceRay_infty_only monic_one ψ hψ hr
  simp only [natDegree_one,Nat.cast_zero,norm_le_zero_iff] at h
  exact h

/-- For a nontrivial pure-infinity character and finite modulus 1,
the actual Euler L-polynomial is identically one. -/
theorem traceRay_infty_modOne_polynomial (ψ : Multiplicative K →* ℂ)
    (hψ : ∃ a : K, ψ (Multiplicative.ofAdd a)≠1) :
    rayPolynomial (1:K[X]) 1 (jointTraceChar 1 ψ) = 1 := by
  obtain ⟨a,ha⟩ := hψ
  let χ := jointTraceChar (M:=(1:K[X])) 1 ψ
  have hn : ∃ g, χ g ≠ 1 := by
    refine ⟨(1,traceUnit a), ?_⟩
    simpa only [χ,jointTraceChar_apply,MonoidHom.one_apply,one_mul] using ha
  have hd := hayes_degree_lt (monic_one : (1:K[X]).Monic) χ hn
  have hz : (rayPolynomial (1:K[X]) 1 χ).natDegree=0 := by simpa using hd
  change rayPolynomial (1:K[X]) 1 χ = 1
  rw [eq_C_of_natDegree_eq_zero hz, coeff_rayPolynomial monic_one χ hn,
    ← ray_coeff, MonicWeight.coeff_zero, C_1]


variable [CharP K 2]

/-- A genuinely finite nonprincipal character has zero infinite
conductor. Its trace at depth one is identical to its depth-zero trace. -/
theorem traceRay_finite_only (hm : M.Monic) (χ : (AdjoinRoot M)ˣ →* ℂ)
    (hχ : ∃ u, χ u≠1) (hr : 0<r) :
    ‖(rayWeight M 1 (jointTraceChar χ 1)).trace r‖ ≤
      ((M.natDegree:ℝ)-1)*(Real.sqrt (qK K))^r := by
  let v : Ray M 0 →* ℂ := χ.comp (MonoidHom.fst _ _)
  have hv :
      (rayWeight M 1 (jointTraceChar χ 1)).trace r = (rayWeight M 0 v).trace r := by
    rw [monicWeight_trace_mangoldt, monicWeight_trace_mangoldt]
    apply sum_congr rfl
    intro F hf
    have fm := (mem_monic_layer.mp hf).1
    rw [valueOnMonics, valueOnMonics, dite_eq_left fm, dite_eq_left fm]
    change (mangoldt F:ℂ)*rayValue M 1 (jointTraceChar χ 1) F fm =
      (mangoldt F:ℂ)*rayValue M 0 v F fm
    unfold rayValue point
    by_cases hu : IsUnit (AdjoinRoot.mk M F)
    · rw [dite_eq_left hu,dite_eq_left hu,Option.elim_some,Option.elim_some,
        reverseUnit_one_eq_traceUnit,jointTraceChar_apply]
      simp [v]
    · simp [hu]
  rw [hv]
  obtain ⟨u,hu⟩ := hχ
  simpa only [Nat.cast_zero, add_zero] using
    (hayesSqrtRoots_charTwo K).trace_bound hm v ⟨(u,1),hu⟩ hr

/-- A nontrivial finite factor already makes the joint mode genuinely
nonprincipal, even when the additive factor is also present. -/
theorem traceRay_joint_finite_nonprincipal (hm : M.Monic) (χ : (AdjoinRoot M)ˣ →* ℂ)
    (ψ : Multiplicative K →* ℂ) (hχ : ∃ u, χ u≠1) (hr : 0<r) :
    ‖(rayWeight M 1 (jointTraceChar χ ψ)).trace r‖ ≤
      (M.natDegree:ℝ)*(Real.sqrt (qK K))^r := by
  obtain ⟨u,hu⟩ := hχ
  apply traceRay_nonprincipal hm _ ⟨(u,traceUnit 0),?_⟩ hr
  rw [jointTraceChar_apply]
  change χ u * ψ 1 ≠ 1
  rwa [map_one,mul_one]

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.traceRay_infty_complete_zero
#print axioms SuperPolyChar2.Part64.traceRay_infty_only
#print axioms SuperPolyChar2.Part64.traceRay_infty_modOne_zero
#print axioms SuperPolyChar2.Part64.traceRay_infty_modOne_polynomial
#print axioms SuperPolyChar2.Part64.traceRay_finite_only
#print axioms SuperPolyChar2.Part64.traceRay_joint_finite_nonprincipal
