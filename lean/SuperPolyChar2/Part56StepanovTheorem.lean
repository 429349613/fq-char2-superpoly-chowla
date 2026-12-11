import SuperPolyChar2.Part56StepanovScalar
import SuperPolyChar2.Part56StepanovLocalAssembly
import SuperPolyChar2.Part56StepanovTaylor
import SuperPolyChar2.Part56StepanovPhaseTaylor

/-! # Assemble the elementary Stepanov scalar bound -/
namespace SuperPolyChar2.Part56StepanovTheorem

open Finset Polynomial Char2Chowla.Part1 Char2Chowla.Part27a1
open Part56ThreePoleSymmetry Part56StepanovScalar Part56StepanovRows
open Part56StepanovLocalAssembly Part56StepanovNorm Part56StepanovAuxClearing
open Part56KloostermanCurve
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private def PhaseData (a b c e u : K) (f : PowerSeries K) : Prop :=
  PowerSeries.coeff 0 f = value a b c e u ∧
  (clearedPhase a b c e).eval u = (denominator K).eval u*PowerSeries.coeff 0 f ∧
  (∀ j : ℕ, 0<j → ((denominator K).eval u)^(2*j)*PowerSeries.coeff j f =
    (clearedF a b c j).eval u) ∧
  Part56StepanovLocalAssembly.taylor u (denominator K)*f=Part56StepanovLocalAssembly.taylor u (clearedPhase a b c e)

private theorem upper_of_local_data (a b c e : K) (hc : c≠0) (r : ℕ) (hr : 1≤r)
    (hq : Fintype.card K=2^(r+1))
    (phase : ∀ u∈domain K, ∃ f : PowerSeries K, PhaseData a b c e u f)
    (root_from_taylor : ∀ (N : K[X]) (u : K) (n : ℕ),
      N≠0 → PowerSeries.X^n ∣ Part56StepanovLocalAssembly.taylor u N → n≤rootMultiplicity u N) :
    (twistedSum a b c e : ℝ)≤30*Real.sqrt (Fintype.card K:ℝ) := by
  obtain ⟨A,B,D,hA,hB,d2,dQ,Qd,dsmall⟩ := safe_parameters r hr
  have hAcard : 2*(A+1)=Fintype.card K := hA.trans hq.symm
  obtain ⟨w,wn,rows⟩ := exists_for_clearedRows a b c e (Fintype.card K) A B D
    hAcard hB d2 (hq ▸ dQ)
  let U := clearedPhase a b c e
  let P := rawAux U (denominator K) r w
  let N := clearedNorm U (denominator K) P.1 P.2
  obtain ⟨hn,H⟩ : N≠0 ∧ N.natDegree≤2*A+3+2^(r+1)*(2*B+3) :=
    phase_cleared_aux_norm hA a b c e hc wn
  have hcharge : 2*A+3+2^(r+1)*(2*B+3)=Fintype.card K*D+14*Fintype.card K+1 := by
    rw [←hq]
    calc _ = 2*(A+1)+1+Fintype.card K*(2*B+3) := by ring
         _ = _ := by rw [hAcard,hB]; ring
  apply scalar_upper_of_polynomial a b c e N D hn d2 (hq ▸ dQ) (hq ▸ Qd) (H.trans_eq hcharge)
  intro u hu
  have ⟨ud,tr⟩ := mem_filter.mp hu
  have ⟨u0,u1⟩ := (mem_filter.mp ud).2
  have du : (denominator K).eval u≠0 := by
    simp only [denominator,eval_mul,eval_X,eval_add,eval_one]
    apply mul_ne_zero u0
    intro E
    exact u1 (by simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left E)
  obtain ⟨f,hf0,h0,hj,hphase⟩ := phase u ud
  change trK (value a b c e u)=0 at tr
  obtain ⟨z,hz⟩ := (Char2Chowla.Part18b2.artin_schreier_surj_ker_tr
    trK trK_sq trK_ne_zero (PowerSeries.coeff 0 f)).mp (hf0 ▸ tr)
  exact root_from_taylor N u (2*D) hn
    (norm_taylor_dvd a b c e u z f A B D r w hq dsmall.le du h0 hz hj hphase rows)

private theorem bound_of_uniform_upper (a b c : K)
    (H : ∀ e : K, (twistedSum a b c e : ℝ)≤30*Real.sqrt (Fintype.card K:ℝ)) :
    |(threeSum a b c:ℝ)|≤30*Real.sqrt (Fintype.card K:ℝ) := by
  obtain ⟨e,he⟩ := trK_ne_zero (K:=K)
  have E : trK e=1 :=
    ((by decide : ∀ x : ZMod 2,x=0 ∨ x=1) (trK e)).resolve_left he
  have H₀ := H 0
  have H₁ := H e
  rw [twistedSum_flip a b c e E,Int.cast_neg] at H₁
  have P : twistedSum a b c 0=threeSum a b c := by simp [twistedSum,threeSum,value]
  rw [P] at H₀ H₁
  exact abs_le.mpr ⟨by linarith only [H₁],H₀⟩


omit [Fintype K] [CharP K 2] in
private theorem root_from_shift (N : K[X]) (u : K) (n : ℕ) (hn : N≠0)
    (H : PowerSeries.X^n ∣ Part56StepanovLocalAssembly.taylor u N) : n≤rootMultiplicity u N := by
  exact Part56StepanovTaylor.rootMultiplicity_of_series_taylor_dvd hn u n H

/-- Completes the finite cardinality reduction, including the empty
q=2 domain, once the explicit regular phase series is supplied. -/
private theorem bound_of_regular_phase_data (a b c : K) (hc : c≠0)
    (phase : ∀ e : K, ∀ u∈domain K, ∃ f : PowerSeries K, PhaseData a b c e u f) :
    |(threeSum a b c:ℝ)|≤30*Real.sqrt (Fintype.card K:ℝ) := by
  let r := rankK K-1
  have hR : rankK K=r+1 := by
    have H := one_le_rankK (K:=K)
    dsimp [r]
    omega
  have hq : Fintype.card K=2^(r+1) := by
    rw [←hR]
    exact qK_eq_two_pow_rankK
  by_cases r0 : r=0
  · have card0 : (domain K).card=0 := by rw [domain_card,hq,r0]; decide
    have emp := Finset.card_eq_zero.mp card0
    simp [threeSum,emp]
  · apply bound_of_uniform_upper a b c
    intro e
    exact upper_of_local_data a b c e hc r (by omega) hq (phase e) root_from_shift


/-- The complete elementary bound: no Hasse, Weil, Jacobian, or
external analytic hypothesis is used. The domain is the actual two
deleted finite places, and the coefficient c is nonzero. -/
theorem three_pole_stepanov (a b c : K) (hc : c≠0) :
    |(threeSum a b c:ℝ)|≤30*Real.sqrt (Fintype.card K:ℝ) := by
  apply bound_of_regular_phase_data a b c hc
  intro e u hu
  have ⟨u0,u1⟩ := (mem_filter.mp hu).2
  have u1' : u+1≠0 := fun E => u1 (by simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left E)
  let f := Part56StepanovPhaseTaylor.phase a b c e u u0 u1'
  have E := Part56StepanovPhaseTaylor.phase_coeff_zero a b c e u u0 u1'
  refine ⟨f,?_⟩
  unfold PhaseData
  refine ⟨?_,E,Part56StepanovPhaseTaylor.phase_coeff_pos a b c e u u0 u1',?_⟩
  · exact Part56StepanovPhaseTaylor.phase_coeff_value a b c e u u0 u1'
  · exact Part56StepanovPhaseTaylor.phase_taylor_mul a b c e u u0 u1'

end SuperPolyChar2.Part56StepanovTheorem
#print axioms SuperPolyChar2.Part56StepanovTheorem.three_pole_stepanov



