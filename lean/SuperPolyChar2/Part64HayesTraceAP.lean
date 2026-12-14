import SuperPolyChar2.Part64HayesTrace
import SuperPolyChar2.Part64HayesTraceMass
import SuperPolyChar2.Part53RayPrincipal

/-! Actual prime-polynomial Mangoldt progression with a fixed
depth-one trace; the finite and infinite conditions are Fourier
inverted on the real joint ray, not on the additive residue ring. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part46h1 Part46l4 Part46l5 Part47e Part53HayesUnits Part53RaySeries
open Part53RayPolynomial Part53RayEuler Part53RayPrime Part53AdditiveVaughanArithmetic Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK
variable {M A : K[X]} {r : ℕ}

omit [CharP K 2] in
theorem traceRay_principal_error (hm : M.Monic) (hr : 0<r) :
    ‖(rayWeight M 1 (1 : Ray M 1 →* ℂ)).trace r - (qK K:ℂ)^r‖ ≤ M.natDegree := by
  have hmass : (∑ F∈monics K r,(mangoldt F:ℂ)) = (qK K:ℂ)^r := by
    exact_mod_cast mangoldt_monic_total (K:=K) hr
  rw [← hmass, monicWeight_trace_mangoldt, ← sum_sub_distrib]
  have he :
      (∑ F∈monics K r, ((mangoldt F:ℂ)*valueOnMonics (rayWeight M 1 1) F-(mangoldt F:ℂ))) =
        -(∑ F∈monics K r, if IsCoprime F M then 0 else (mangoldt F:ℂ)*1) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro F hF
    rw [valueOnMonics, dite_eq_left (mem_monic_layer.mp hF).1]
    change ((mangoldt F:ℂ)*rayValue M 1 1 F (mem_monic_layer.mp hF).1-(mangoldt F:ℂ)) = _
    rw [Part53RayPrincipal.value_one]
    by_cases hc : IsCoprime F M <;> simp [hc]
  rw [he, norm_neg]
  exact mangoldt_nonunit_phase_bound hm.ne_zero r (fun _ => 1) (fun _ => by simp)

theorem traceRay_nonprincipal (hm : M.Monic) (χ : Ray M 1 →* ℂ)
    (hχ : ∃ g, χ g ≠ 1) (hr : 0<r) :
    ‖(rayWeight M 1 χ).trace r‖ ≤ (M.natDegree:ℝ)*(Real.sqrt (qK K))^r := by
  simpa only [Nat.cast_one, add_sub_cancel_right] using
    (hayesSqrtRoots_charTwo K).trace_bound hm χ hχ hr

/-- The main term of the actual finite-plus-infinite progression.
No loss depending on the number of characters, repeated modulus
factors, or the chosen trace is paid. -/
theorem trace_mangoldt_AP (hm : M.Monic) (ha : IsCoprime A M) (hr : 0<r) (a : K) :
    |(∑ F∈traceStratum K r a, if M∣F-A then (mangoldt F:ℝ) else 0) -
      (qK K:ℝ)^(r-1) / (residueUnitCount M:ℝ)| ≤
      (M.natDegree:ℝ)*(Real.sqrt (qK K))^r := by
  let : Fintype (AdjoinRoot M) := residueFintype hm
  let : Fintype (Trunc K 1) := residueFintype ((monic_X (R:=K)).pow _)
  let : Fintype (Ray M 1) := Fintype.ofFinite _
  let C := MulChar (Ray M 1) ℂ
  let : Fintype C := Fintype.ofFinite _
  let u : Ray M 1 := ⟨((Part46l4.unit_mk_iff M A).mpr ha).unit,traceUnit a⟩
  let N := Nat.card (Ray M 1)ˣ
  let P₀ := (qK K:ℂ)^r
  let B : ℝ := (M.natDegree:ℝ)*(Real.sqrt (qK K))^r
  let L : ℝ := ∑ F∈traceStratum K r a, if M∣F-A then (mangoldt F:ℝ) else 0
  let w (χ : C) : ℂ := χ u⁻¹
  let T (χ : C) : ℂ := (rayWeight M 1 χ.toMonoidHom).trace r
  let R (χ : C) : ℂ := T χ - if χ=1 then P₀ else 0
  have hT (χ : C) : T χ =
      ∑ F : MonicDegK K r, (mangoldt F.val:ℂ)*((point M 1 r F).elim 0 χ) := by
    dsimp only [T]
    rw [monicWeight_trace_mangoldt, monics, sum_image Subtype.val_injective.injOn]
    apply sum_congr rfl
    intro F _
    rw [valueOnMonics, dite_eq_left F.prop.1]
    change (mangoldt F.val:ℂ)*(point M 1 F.val.natDegree ⟨F.val,F.prop.1,rfl⟩).elim 0 χ =
      (mangoldt F.val:ℂ)*(point M 1 r F).elim 0 χ
    rcases F with ⟨_,_,rfl⟩
    rfl
  have orth (F : MonicDegK K r) :
      (∑ χ : C, w χ*((point M 1 r F).elim 0 χ)) =
        if point M 1 r F=some u then (N:ℂ) else 0 := by
    cases eq : point M 1 r F with
    | none => simp
    | some g =>
      simp only [Option.elim_some, Option.some.injEq, w, ← map_mul]
      rw [Part46l4.orthogonal, inv_mul_eq_one]
      by_cases h : u=g
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  have hsum : (∑ χ : C, w χ*T χ) = (N:ℂ)*(L:ℂ) := by
    simp_rw [hT, mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ F : MonicDegK K r, (mangoldt F.val:ℂ)*
          (∑ χ : C, w χ*((point M 1 r F).elim 0 χ)) := by
            apply sum_congr rfl
            intro F _
            rw [mul_sum]
            apply sum_congr rfl
            intro χ _
            ring
      _ = _ := by
        simp_rw [orth]
        dsimp only [u]
        simp_rw [trace_ray_point_iff ha]
        dsimp only [L]
        rw [traceStratum, sum_filter, Complex.ofReal_sum, monics,
          sum_image Subtype.val_injective.injOn, mul_sum]
        apply sum_congr rfl
        intro F _
        by_cases hF : coeffTrace F.val=a <;> by_cases hmod : M∣F.val-A <;>
          simp [hF,hmod,mul_comm]
  have hw (χ : C) : ‖w χ‖=1 := by
    dsimp only [w]
    have hp : χ u⁻¹ ^ Fintype.card (Ray M 1) = 1 := by
      rw [← map_pow, pow_card_eq_one, map_one]
    exact Complex.norm_eq_one_of_pow_eq_one hp Fintype.card_pos.ne'
  have hone : (1:C).toMonoidHom = (1 : Ray M 1 →* ℂ) := by
    ext g
    exact MulChar.one_apply ⟨⟨g,g⁻¹,mul_inv_cancel _,inv_mul_cancel _⟩,rfl⟩
  have hbase : ‖T 1 - P₀‖ ≤ (M.natDegree:ℝ) := by
    dsimp only [T, P₀]
    rw [hone]
    exact traceRay_principal_error hm hr
  have sq1 : 1 ≤ Real.sqrt (qK K) :=
    Real.one_le_sqrt.mpr (by linarith [qK_cast_ge_two (K:=K)])
  have hR (χ : C) : ‖R χ‖ ≤ B := by
    by_cases hχ : χ=1
    · subst χ
      dsimp only [R]
      rw [ite_eq_left rfl]
      exact hbase.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ sq1))
    · dsimp only [R]
      rw [ite_eq_right hχ, sub_zero]
      apply traceRay_nonprincipal hm _ _ hr
      by_contra! hn
      apply hχ (MulChar.eq_one_iff.mpr (fun x => hn x.val))
  have hprin : (∑ χ : C, w χ*(if χ=1 then P₀ else 0))=P₀ := by
    rw [sum_eq_single 1]
    · rw [ite_eq_left rfl, show w 1=1 from
        MulChar.one_apply ⟨⟨u⁻¹,u,inv_mul_cancel _,mul_inv_cancel _⟩,rfl⟩,one_mul]
    · intro χ _ hχ
      rw [ite_eq_right hχ,mul_zero]
    · simp
  have he : (∑ χ : C, w χ*R χ) = (N:ℂ)*(L:ℂ)-P₀ := by
    simp only [R, mul_sub, sum_sub_distrib, hsum, hprin]
  have hc : Fintype.card C=N := by
    rw [← Nat.card_eq_fintype_card]
    exact MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity (Ray M 1) ℂ
  have hnorm : ‖(N:ℂ)*(L:ℂ)-P₀‖≤(N:ℝ)*B := by
    rw [← he]
    calc
      _ ≤ ∑ χ : C, ‖w χ*R χ‖ := norm_sum_le ..
      _ ≤ ∑ _χ : C, B := sum_le_sum fun χ _ => by rw [norm_mul,hw,one_mul]; exact hR χ
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,hc]
  have hN : 0<(N:ℝ) := by exact_mod_cast Nat.card_pos (α:=(Ray M 1)ˣ)
  have hNz : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  have facN : N = (qK K)*(residueUnitCount M) := by
    let e : (Ray M 1)ˣ ≃ Ray M 1 :=
      ⟨Units.val,fun g => ⟨g,g⁻¹,mul_inv_cancel _,inv_mul_cancel _⟩,
        fun _ => Units.ext rfl,fun _ => rfl⟩
    dsimp only [N]
    rw [Nat.card_congr e]
    change Nat.card ((AdjoinRoot M)ˣ × oneUnits (K:=K) 1) = _
    rw [Nat.card_prod,wild_top_card,pow_one,Nat.card_eq_fintype_card (α:=K),
      residue_unit_count_eq_card_units hm,mul_comm]; rfl
  have fac : P₀ = (N:ℂ)*((qK K:ℂ)^(r-1)/(residueUnitCount M:ℂ)) := by
    dsimp only [P₀]
    rw [facN,Nat.cast_mul]
    have hu : (residueUnitCount M:ℂ)≠0 := by
      intro h
      exact hNz (by rw [facN,Nat.cast_mul,h,mul_zero])
    calc
      _ = (qK K:ℂ)*(qK K:ℂ)^(r-1) := by rw [← pow_succ', show r-1+1=r by omega]
      _ = _ := by field_simp [hu]
  rw [fac, ← mul_sub, norm_mul,Complex.norm_natCast] at hnorm
  have H := le_of_mul_le_mul_left hnorm hN
  change ‖L-(qK K:ℝ)^(r-1)/(residueUnitCount M:ℝ)‖ ≤ B
  rw [← Complex.norm_real]
  simpa only [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast] using H

/-- Adding the true coprimality gate costs only the prime powers of H;
it does not increase the modulus seen by the joint ray. -/
theorem trace_mangoldt_AP_gated {H : K[X]} (hH : H≠0) (hm : M.Monic)
    (ha : IsCoprime A M) (hr : 0<r) (a : K) :
    |(∑ F∈traceStratum K r a, if IsCoprime H F ∧ M∣F-A then (mangoldt F:ℝ) else 0) -
      (qK K:ℝ)^(r-1)/(residueUnitCount M:ℝ)| ≤
      (M.natDegree:ℝ)*(Real.sqrt (qK K))^r + H.natDegree := by
  let L := ∑ F∈traceStratum K r a, if M∣F-A then (mangoldt F:ℝ) else 0
  let G := ∑ F∈traceStratum K r a, if IsCoprime H F ∧ M∣F-A then (mangoldt F:ℝ) else 0
  let f (F : K[X]) : ℂ := if M∣F-A ∧ coeffTrace F=a then 1 else 0
  have eq :
      ((L-G:ℝ):ℂ) =
        ∑ F∈monics K r, if IsCoprime F H then 0 else (mangoldt F:ℂ)*f F := by
    dsimp only [L,G]
    rw [← sum_sub_distrib,traceStratum,sum_filter,Complex.ofReal_sum]
    apply sum_congr rfl
    intro F _
    rw [show IsCoprime H F ↔ IsCoprime F H from isCoprime_comm]
    by_cases h : IsCoprime F H <;> by_cases e : M∣F-A <;>
      by_cases t : coeffTrace F=a <;> simp [h,e,t,f]
  have h := mangoldt_nonunit_phase_bound hH r f (fun F => by dsimp only [f]; split <;> simp)
  rw [← eq, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h
  change |G-(qK K:ℝ)^(r-1)/(residueUnitCount M:ℝ)| ≤ _
  exact (abs_sub_le _ L _).trans ((add_le_add h (trace_mangoldt_AP hm ha hr a)).trans_eq (add_comm _ _))

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.traceRay_principal_error
#print axioms SuperPolyChar2.Part64.traceRay_nonprincipal
#print axioms SuperPolyChar2.Part64.trace_mangoldt_AP
#print axioms SuperPolyChar2.Part64.trace_mangoldt_AP_gated
