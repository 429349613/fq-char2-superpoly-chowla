import SuperPolyChar2.Part40bMovingCompositeMu
import SuperPolyChar2.Part40aAffineLiouvilleKernel
import SuperPolyChar2.Part40cSharpComplexCS

/-! # Uniform complex Type II over all short factors for moving shifts -/

namespace SuperPolyChar2.Part40d

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b1A Char2Chowla.Part27b2A Char2Chowla.Part29b
open SuperPolyChar2.Part32d SuperPolyChar2.Part37h SuperPolyChar2.Part37k SuperPolyChar2.Part39a
open SuperPolyChar2.Part39s SuperPolyChar2.Part39w SuperPolyChar2.Part40c
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance movingClosureMonics (B : ℕ) : Fintype (MonicDegK K B) := fintypeMonicDegK K B

omit [CharP K 2] in
/-- The normalized complex-weight shifted bilinear correlation of a real
arithmetic function, indexed by both full monic spaces. -/
noncomputable def weightedShift (f : K[X] → ℤ) (h : K[X]) (A B : ℕ) (α β : K[X] → ℂ) : ℂ :=
  complexAvg (fun a : MonicDegK K A => α a.1 * complexAvg (fun b : MonicDegK K B =>
    β b.1 * ((f (b.1*a.1+h) : ℝ):ℂ)))

omit [Field K] [CharP K 2] in
/-- Both the lower limit for the divisor tail and the square-root comparison
survive halving the class cutoff for the output-degree strata. -/
theorem half_cut_bounds :
    ∀ᶠ A : ℕ in atTop, A.sqrt.sqrt ≤ classCut K A / 2 ∧
      Real.sqrt A ≤ (12000*((effectiveRows K 2:ℝ)+1))*(classCut K A / 2 : ℕ) := by
  let s := effectiveRows K 2
  let C := 4000*(s+1)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (SuperPolyChar2.Part39d.witnessRadius_eventually s (12*C+12))
  filter_upwards [cut_bounds (K:=K),eventually_ge_atTop (2*N)] with A hcut hA
  let J := classCut K A
  let H := J/2
  have hJ : 12*C+12 ≤ J := (hN (A/2) (by omega)).1
  have hH : 3*C ≤ H := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    calc 3*C*2 = 6*C := by ring
         _ ≤ 12*C := Nat.mul_le_mul_right C (by decide)
         _ ≤ 12*C+12 := Nat.le_add_right _ _
         _ ≤ _ := hJ
  have hHJ : J ≤ 3*H := by change J ≤ 3*(J/2); omega
  have hR : Real.sqrt A ≤ (C:ℝ)*J := by
    simpa only [C,s,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,J] using hcut.2.1
  have hr' : (A.sqrt:ℝ) ≤ Real.sqrt A := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' A)
  have hN' : A.sqrt ≤ C*J := by exact_mod_cast hr'.trans hR
  have hs : A.sqrt ≤ H^2 := by
    calc A.sqrt ≤ C*J := hN'
         _ ≤ C*(3*H) := Nat.mul_le_mul_left C hHJ
         _ = (3*C)*H := by ring
         _ ≤ H*H := Nat.mul_le_mul_right H hH
         _ = _ := (sq H).symm
  constructor
  · change A.sqrt.sqrt ≤ H
    simpa using Nat.sqrt_le_sqrt hs
  · apply hR.trans
    have h' := mul_le_mul_of_nonneg_left (show (J:ℝ) ≤ 3*(H:ℝ) by exact_mod_cast hHJ) (Nat.cast_nonneg C)
    calc (C:ℝ)*J ≤ C*(3*(H:ℝ)) := h'
         _ = _ := by dsimp only [C,s,J,H]; push_cast; ring

/-- Transfer a uniform retained-pair estimate to a Type II estimate, for any
specified family of shifts. The square-root diagonal has coefficient one. -/
theorem full_typeII_of_retained (f : K[X] → ℤ) (hf : ∀ F, |f F| ≤ 1)
    (cap Tcut : ℕ → ℕ) (M : ℝ) (hM : 0 < M)
    (hT : ∀ᶠ A : ℕ in atTop, A.sqrt.sqrt ≤ Tcut A ∧ Real.sqrt A ≤ M*Tcut A)
    (S : ℕ → ℕ → K[X] → Prop)
    (hS : ∀ {A B h}, B ≤ cap A → S A B h → h ≠ 0 ∧ h.natDegree ≤ 2*A+2)
    (hpair : ∃ c : ℝ, 0 < c ∧ ∀ᶠ A : ℕ in atTop, ∀ B ≤ cap A,
      ∀ (h : K[X]), S A B h → ∀ b : Fin 2 → K[X], (∀ i,(b i).Monic) →
      (∀ i,(b i).natDegree=B) → b 0 ≠ b 1 →
      (∀ i,(monicGcdK (b i) h).natDegree ≤ Tcut A) →
      (∀ i, ¬ ∃ z : K[X],z.Monic ∧ Tcut A < z.natDegree ∧ z^2 ∣ b i) →
      |(∑ a : MonicDegK K A,((∏ i, f (b i*a.1+h) : ℤ):ℝ))/(qK K:ℝ)^A| ≤
        Real.exp (-c*Real.sqrt A)) :
    ∃ v : ℝ, 0<v ∧ ∀ᶠ A : ℕ in atTop, ∀ B ≤ cap A, ∀ h : K[X], S A B h →
      ∀ α β : K[X] → ℂ, (∀ a, ‖α a‖≤1) → (∀ b, ‖β b‖≤1) →
      ‖weightedShift f h A B α β‖ ≤
        1/Real.sqrt ((qK K:ℝ)^B) + Real.sqrt 5 * Real.exp (-v*Real.sqrt A) := by
  classical
  obtain ⟨c,hc,hp⟩ := hpair
  let κ := Real.log (9/8:ℝ)/2
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let z := min c (κ/M)
  have hz : 0 < z := lt_min hc (div_pos hκ hM)
  refine ⟨z/2,by positivity,?_⟩
  filter_upwards [hp,hT,exceptional_slope_density (K:=K)] with A hpA hcut hrare
  intro B hB h hs α β hα hβ
  let T := Tcut A
  let _ : Nonempty (MonicDegK K A) := ⟨(monicOfDegLT A) 0⟩
  let _ : Nonempty (MonicDegK K B) := ⟨(monicOfDegLT B) 0⟩
  let bad (b : MonicDegK K B) := exceptSlope h T b.1
  have hs' := hS hB hs
  have htail := hrare B T hcut.1 h hs'.1 hs'.2
  have hκT : z*Real.sqrt A ≤ κ*T := by
    have h₁ : z*M ≤ κ := (le_div_iff₀ hM).mp (min_le_right _ _)
    have h₂ : Real.sqrt A ≤ M*T := hcut.2
    calc _ ≤ z*(M*T) := mul_le_mul_of_nonneg_left h₂ hz.le
         _ = (z*M)*T := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by positivity)
  have hsmall := Real.exp_le_exp.mpr (show -κ*T ≤ -z*Real.sqrt A by linarith only [hκT])
  have hE := Real.exp_le_exp.mpr (show -c*Real.sqrt A ≤ -z*Real.sqrt A by
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Real.sqrt_nonneg _))
  let F (a : MonicDegK K A) (b : MonicDegK K B) : ℝ := f (b.1*a.1+h)
  have hh := complex_bilinear_sq_le F (fun a b => by dsimp [F]; exact_mod_cast hf (b.1*a.1+h))
    (fun a => α a.1) (fun b => β b.1) (fun a => hα _) (fun b => hβ _)
    bad (Real.exp_pos (-z*Real.sqrt A)).le (fun i j hij hi hj => by
      let b : Fin 2 → K[X] := ![i.1,j.1]
      have hm (k : Fin 2) : (b k).Monic := by fin_cases k; exact i.2.1; exact j.2.1
      have hd (k : Fin 2) : (b k).natDegree = B := by fin_cases k; exact i.2.2; exact j.2.2
      have hgood (k : Fin 2) : ¬ exceptSlope h T (b k) := by fin_cases k; exact hi; exact hj
      have h' := hpA B hB h hs b hm hd (fun e => hij (Subtype.ext e))
        (fun k => le_of_not_gt (fun e => hgood k (Or.inl e)))
        (fun k e => hgood k (Or.inr e))
      simpa [wAvg,F,b,Fin.prod_univ_two,card_monicDegK] using h'.trans hE)
  change ‖weightedShift f h A B α β‖^2 ≤ _ at hh
  rw [card_monicDegK,Nat.cast_pow] at hh
  have hg := mul_le_mul_of_nonneg_left (htail.trans (mul_le_mul_of_nonneg_left hsmall (by norm_num : (0:ℝ)≤2)))
    (by norm_num : (0:ℝ)≤2)
  change 2*((univ.filter bad).card/((qK K:ℝ)^B)) ≤ 2*(2*Real.exp (-z*Real.sqrt A)) at hg
  have hsq : ‖weightedShift f h A B α β‖^2 ≤ 1/(qK K:ℝ)^B+5*Real.exp (-z*Real.sqrt A) := by
    rw [mul_div_assoc] at hh
    linarith only [hg,hh]
  have hq := qK_cast_pos (K:=K)
  have hleft : (1/Real.sqrt ((qK K:ℝ)^B))^2 = 1/(qK K:ℝ)^B := by
    rw [div_pow,one_pow,Real.sq_sqrt (by positivity)]
  have hexp : (Real.exp (-(z/2)*Real.sqrt A))^2 = Real.exp (-z*Real.sqrt A) := by
    rw [←Real.exp_nat_mul]; congr 1; push_cast; ring
  have hright : (Real.sqrt 5*Real.exp (-(z/2)*Real.sqrt A))^2 = 5*Real.exp (-z*Real.sqrt A) := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : 0≤(5:ℝ)),hexp]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply hsq.trans
  rw [←hleft,←hright]
  nlinarith [mul_nonneg (show 0≤1/Real.sqrt ((qK K:ℝ)^B) by positivity)
    (show 0≤Real.sqrt 5*Real.exp (-(z/2)*Real.sqrt A) by positivity)]

/-- A moving monic shift of degree A+B+1 with arbitrary complex weights and
every short degree up to a positive fraction of A. -/
theorem moving_mobius_typeII :
    ∃ v : ℝ, 0<v ∧ ∀ᶠ A : ℕ in atTop, ∀ B≤A/(40000*(effectiveRows K 2+1)),
      ∀ N : MonicDegK K (A+B+1), ∀ α β : K[X] → ℂ, (∀ a, ‖α a‖≤1) → (∀ b, ‖β b‖≤1) →
      ‖weightedShift muK N.1 A B α β‖ ≤
        1/Real.sqrt ((qK K:ℝ)^B) + Real.sqrt 5 * Real.exp (-v*Real.sqrt A) := by
  let cap (A : ℕ) := A/(40000*(effectiveRows K 2+1))
  let S (A B : ℕ) (h : K[X]) := h.Monic ∧ h.natDegree = A+B+1
  have hpc := Part40b.moving_composite_mu_retained (K:=K)
  obtain ⟨c,hc,hp⟩ := hpc
  have hcond : ∀ {A B : ℕ} {h : K[X]}, B ≤ cap A → S A B h → h ≠ 0 ∧ h.natDegree ≤ 2*A+2 := by
    intro A B h hb hh
    have hb' : B ≤ A := hb.trans (Nat.div_le_self ..)
    exact ⟨hh.1.ne_zero,hh.2.trans_le (by omega)⟩
  apply (full_typeII_of_retained (K:=K) muK abs_muK_le_one cap (classCut K)
    (4000*((effectiveRows K 2:ℝ)+1)) (by positivity)
    ((fourth_root_le_classCut (K:=K)).and ((cut_bounds (K:=K)).mono (fun _ hh => hh.2.1))) S hcond ?_).imp
  · intro v hv
    refine ⟨hv.1,?_⟩
    filter_upwards [hv.2] with A hA
    intro B hB N
    exact hA B hB N.1 N.2
  · refine ⟨c,hc,?_⟩
    filter_upwards [hp] with A ha
    intro B hB h hs
    exact ha B hB ⟨h,hs⟩

/-- The same uniform moving-shift Type II bound for Liouville, including
arbitrary complex coefficients and the exact square-root diagonal. -/
theorem moving_liouville_typeII :
    ∃ v : ℝ, 0<v ∧ ∀ᶠ A : ℕ in atTop, ∀ B≤A/(40000*(effectiveRows K 2+1)),
      ∀ N : MonicDegK K (A+B+1), ∀ α β : K[X] → ℂ, (∀ a, ‖α a‖≤1) → (∀ b, ‖β b‖≤1) →
      ‖weightedShift lambdaK N.1 A B α β‖ ≤
        1/Real.sqrt ((qK K:ℝ)^B) + Real.sqrt 5 * Real.exp (-v*Real.sqrt A) := by
  let cap (A : ℕ) := A/(40000*(effectiveRows K 2+1))
  let S (A B : ℕ) (h : K[X]) := h.Monic ∧ h.natDegree = A+B+1
  have hf (F : K[X]) : |lambdaK F| ≤ 1 := by unfold lambdaK; split_ifs <;> simp [abs_pow]
  have hcond : ∀ {A B : ℕ} {h : K[X]}, B ≤ cap A → S A B h → h ≠ 0 ∧ h.natDegree ≤ 2*A+2 := by
    intro A B h hb hh
    have hb' : B ≤ A := hb.trans (Nat.div_le_self ..)
    exact ⟨hh.1.ne_zero,hh.2.trans_le (by omega)⟩
  apply (full_typeII_of_retained (K:=K) lambdaK hf cap (fun A => classCut K A/2)
    (12000*((effectiveRows K 2:ℝ)+1)) (by positivity) half_cut_bounds S hcond ?_).imp
  · intro v hv
    refine ⟨hv.1,?_⟩
    filter_upwards [hv.2] with A hA
    intro B hB N
    exact hA B hB N.1 N.2
  · obtain ⟨v,hv,hp⟩ := Part40a.lambda_moving_hoff_half_cut (K:=K)
    refine ⟨v,hv,?_⟩
    filter_upwards [hp] with A hA
    intro B hB h hs b hb hd hne _hgc hkeep
    by_cases hpos : 1 ≤ B
    · let i : MonicDegK K B := ⟨b 0,hb 0,hd 0⟩
      let j : MonicDegK K B := ⟨b 1,hb 1,hd 1⟩
      have hi := hA B hpos hB ⟨h,hs⟩ i j (fun heq => hne (congrArg Subtype.val heq)) (hkeep 0) (hkeep 1)
      simpa only [wAvg,i,j,Fin.prod_univ_two,Int.cast_mul,card_monicDegK,Nat.cast_pow] using hi
    · have h0 : B = 0 := by omega
      exact False.elim (hne ((Polynomial.eq_one_of_monic_natDegree_zero (hb 0) ((hd 0).trans h0)).trans
        (Polynomial.eq_one_of_monic_natDegree_zero (hb 1) ((hd 1).trans h0)).symm))

end SuperPolyChar2.Part40d
