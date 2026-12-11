import SuperPolyChar2.Part53ActualBandResidual
import SuperPolyChar2.Part53FixedRoughBinPrime
import SuperPolyChar2.Part53RoughU3Constants
import SuperPolyChar2.Part53OffBoxEnergy

/-! # Strict-u=3 rough residual and the binary mixed-window energy gate -/
namespace SuperPolyChar2.Part53U3BandVariance
open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part53RaySeries Part53RayPolynomial Part53RayEuler Part53RayPrime
open Part53RayInversion Part53RayResidual Part53HayesBinary Part53MixedBandBridge
open Part53ActualBandResidual Part53FixedRoughBinPrime
open scoped Classical
noncomputable section

abbrev F := ZMod 2
attribute [local instance] fintypeMonicDegK

abbrev cut := Part53RoughU3Constants.cut

private theorem cut_bounds {n : ℕ} (h : 0<n) :
    0<cut n ∧ cut n≤n ∧ n<3*cut n := by
  unfold cut Part53RoughU3Constants.cut
  omega

/-- All three actual strict-u=3 populations have the same row cap.
    Prime powers on the square diagonal are kept explicitly. -/
theorem u3_rough_unnormalized_cap {M : F[X]} (hm : M.Monic) {k D n : ℕ}
    (D1 : 1≤D) (np : 0<n) (chi : Ray M k →* ℂ) (small : SmallRoots D chi)
    (s : Population) :
    ‖2*(∑ P ∈ roughMonics (K:=F) n (cut n),
        signWeight s P * valueOnMonics (rayWeight M k chi) P)‖ ≤
      2*(factorError D (cut n) n*(2:ℝ)^n/(n:ℝ)) +
      (n+1:ℝ)*(factorError D (cut n) n/(cut n:ℝ))^2*(2:ℝ)^n +
      (2:ℝ)^(n/2) := by
  obtain ⟨zp,zn,zcap⟩ := cut_bounds np
  let v := rayWeight M k chi
  have h := actual_rough_bound zp zn zcap s
    (valueOnMonics v) (valueOnMonics_mul v)
    (fun P pm => by
      unfold valueOnMonics
      rw [dite_eq_left pm]
      exact norm_rayValue_le hm k chi P pm)
    (factorError_nonneg D (cut n) n) (by norm_num : (0:ℝ)≤2)
    (fun d zd dn => by
      have h := factor_prime_cap hm D1 zd dn (zp.trans_le zd) chi small
      have e : (2:ℝ)^d/(d:ℝ)*factorError D (cut n) n =
          factorError D (cut n) n*(2:ℝ)^d/(d:ℝ) := by ring
      rw [e] at h
      exact h)
  simpa only [show qK F=2 by decide,Nat.cast_ofNat] using h

def roughError (D n : ℕ) : ℝ :=
  let f := factorError D (cut n) n
  3*f+(n+1:ℝ)*f^2

theorem roughError_nonneg (D n : ℕ) : 0≤roughError D n := by
  unfold roughError
  have h := factorError_nonneg D (cut n) n
  positivity

/-- Normalize on the full monic layer. The exact prime-square
    diagonal is absorbed in the proper-power piece already in factorError. -/
theorem u3_rough_normalized_cap {M : F[X]} (hm : M.Monic) {k D n : ℕ}
    (D1 : 1≤D) (np : 0<n) (chi : Ray M k →* ℂ) (small : SmallRoots D chi)
    (s : Population) :
    ‖((2:ℂ)^n)⁻¹*(∑ P ∈ roughMonics (K:=F) n (cut n),
        signWeight s P * valueOnMonics (rayWeight M k chi) P)‖ ≤ roughError D n := by
  obtain ⟨zp,zn,_⟩ := cut_bounds np
  let f := factorError D (cut n) n
  let w := ∑ P ∈ roughMonics (K:=F) n (cut n),
    signWeight s P * valueOnMonics (rayWeight M k chi) P
  have f0 : 0≤f := factorError_nonneg _ _ _
  have n1 : (1:ℝ)≤n := by exact_mod_cast np
  have z1 : (1:ℝ)≤cut n := by exact_mod_cast zp
  have n2 : (0:ℝ)<2^n := by positivity
  have h := u3_rough_unnormalized_cap hm D1 np chi small s
  change ‖2*w‖ ≤ 2*(f*(2:ℝ)^n/(n:ℝ))+(n+1:ℝ)*(f/(cut n:ℝ))^2*(2:ℝ)^n+
    (2:ℝ)^(n/2) at h
  rw [norm_mul,Complex.norm_ofNat] at h
  have nd : f/(n:ℝ)≤f := div_le_self f0 n1
  have zd : f/(cut n:ℝ)≤f := div_le_self f0 z1
  have L : (2:ℝ)^(n/2) ≤ (2:ℝ)^n*f := by
    let r : ℝ := Real.sqrt (2:ℝ)/2
    have r0 : 0≤r := by unfold r; positivity
    have r1 : r≤1 := by
      unfold r
      exact (div_le_one (by norm_num)).mpr ((Real.sqrt_le_iff).mpr (by norm_num))
    have sr : (1:ℝ)≤Real.sqrt 2 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have rr : r^n≤r^(cut n) := pow_le_pow_of_le_one r0 r1 zn
    have R : (2:ℝ)^n*r^n=(Real.sqrt 2)^n := by
      rw [← mul_pow]
      congr 1
      unfold r
      ring
    have P : (2:ℝ)^(n/2)≤(Real.sqrt 2)^n := by
      have e : (Real.sqrt 2)^(2*(n/2))=(2:ℝ)^(n/2) := by
        rw [pow_mul,Real.sq_sqrt (by norm_num)]
      rw [← e]
      exact pow_le_pow_right₀ sr (by omega)
    have fe : r^(cut n)≤f := by
      have w : r^(cut n)≤(n:ℝ)*r^(cut n) := le_mul_of_one_le_left (by unfold r; positivity) n1
      have e0 : 0≤(D:ℝ)*Real.exp (-(cut n:ℝ)/(100000*(D:ℝ))) := by positivity
      exact w.trans (by unfold f factorError r; linarith only [e0])
    rw [← R] at P
    exact P.trans (mul_le_mul_of_nonneg_left (rr.trans fe) n2.le)
  have hd : 2*(f*(2:ℝ)^n/(n:ℝ)) ≤ 2*f*(2:ℝ)^n := by
    rw [show f*(2:ℝ)^n/(n:ℝ)=(f/(n:ℝ))*(2:ℝ)^n by ring,mul_assoc (2:ℝ) f]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right nd n2.le) (by norm_num)
  have hp : (n+1:ℝ)*(f/(cut n:ℝ))^2*(2:ℝ)^n≤(n+1:ℝ)*f^2*(2:ℝ)^n := by
    gcongr
  change ‖((2:ℂ)^n)⁻¹*w‖ ≤ 3*f+(n+1:ℝ)*f^2
  rw [norm_mul,norm_inv,norm_pow,Complex.norm_ofNat,← div_eq_inv_mul]
  apply (div_le_iff₀ n2).mpr
  have W0 : 0≤‖w‖ := norm_nonneg _
  linarith only [h,hd,hp,L,W0]

def roughWeight (s : Population) (n : ℕ) (P : MonicDegK F n) : ℂ :=
  if Rough (cut n) P.val then ((2:ℂ)^n)⁻¹*signWeight s P.val else 0

private theorem mem_actual_rough {n : ℕ} {P : F[X]} :
    P∈roughMonics (K:=F) n (cut n) ↔ P.Monic ∧ P.natDegree=n ∧ Rough (cut n) P := by
  simp [roughMonics,monics,MonicDegK,and_assoc]

private theorem value_eq_point {M : F[X]} {k n : ℕ} (chi : Ray M k →* ℂ)
    (P : MonicDegK F n) :
    (point M k n P).elim 0 chi=valueOnMonics (rayWeight M k chi) P.val := by
  obtain ⟨P,hm,rfl⟩ := P
  simp only [valueOnMonics,dite_eq_left hm,rayWeight,rayValue]

theorem weightedMode_rough_eq {M : F[X]} {k n : ℕ} (chi : Ray M k →* ℂ)
    (s : Population) :
    weightedMode chi (roughWeight s n) = ((2:ℂ)^n)⁻¹*
      (∑ P ∈ roughMonics (K:=F) n (cut n),
        signWeight s P * valueOnMonics (rayWeight M k chi) P) := by
  unfold weightedMode roughWeight
  simp_rw [value_eq_point chi,ite_mul,zero_mul,mul_assoc]
  rw [← sum_filter,mul_sum]
  refine sum_bij (fun P _ => P.val) ?_ ?_ ?_ ?_
  · intro P hp
    exact mem_actual_rough.mpr ⟨P.property.1,P.property.2,(mem_filter.mp hp).2⟩
  · intro P _ Q _ eq
    exact Subtype.ext eq
  · intro P hp
    obtain ⟨pm,pn,pr⟩ := mem_actual_rough.mp hp
    exact ⟨⟨P,pm,pn⟩,mem_filter.mpr ⟨mem_univ _,pr⟩,rfl⟩
  · intro P _
    rfl

theorem u3_actual_nonexceptional {M : F[X]} (hm : M.Monic) {k D n : ℕ}
    (D1 : 1≤ D) (np : 0<n) (chi : Ray M k →* ℂ) (small : SmallRoots D chi)
    (s : Population) :
    ‖weightedMode chi (roughWeight s n)‖≤ roughError D n := by
  rw [weightedMode_rough_eq]
  exact u3_rough_normalized_cap hm D1 np chi small s

private theorem mode_inversion_local {M : F[X]} {k n : ℕ} [Fintype (Ray M k)]
    [Fintype (MulChar (Ray M k) ℂ)] (phase : Ray M k → ℂ)
    (W : MonicDegK F n → ℂ) :
    weightedMode phase W =
      ∑ chi : MulChar (Ray M k) ℂ, rayCoefficient phase chi *
        weightedMode (fun g => chi g) W := by
  unfold weightedMode
  rw [show (∑ P : MonicDegK F n,W P*((point M k n P).elim 0 phase)) =
    ∑ P : MonicDegK F n,∑ chi : MulChar (Ray M k) ℂ,
      W P*(rayCoefficient phase chi*((point M k n P).elim 0 chi)) by
        apply sum_congr rfl
        intro P _
        rw [← mul_sum]
        cases pt : point M k n P with
        | none => simp
        | some g => simpa using congrArg (fun z:ℂ=>W P*z) (inversion phase g).symm]
  rw [sum_comm]
  apply sum_congr rfl
  intro chi _
  rw [mul_sum]
  apply sum_congr rfl
  intro P _
  ring

private theorem principal_coeff_eq {M : F[X]} (hm : M.Monic) {k : ℕ}
    [Fintype (Ray M k)] (a : AdjoinRoot M) (b : Digits k) :
    rayCoefficient (binaryPhase a b) 1=selectedCoefficient hm 1 a b := by
  unfold selectedCoefficient rayCoefficient binaryPhase
  simp only [Fintype.card_eq_nat_card]
  congr 1
  apply sum_congr
  · ext g
    simp only [mem_univ]
  · intro g _
    rfl

/-- The genuinely no-exception branch, valid also on the trivial ray
    group. No artificial second character is introduced. -/
theorem binary_one_atom {M : F[X]} (hm : M.Monic) {k n : ℕ}
    [Fintype (MulChar (Ray M k) ℂ)] (a : AdjoinRoot M) (b : Digits k)
    (W : MonicDegK F n → ℂ) {s eps : ℝ} (ep0 : 0≤ eps)
    (principal : ‖weightedMode (fun g : Ray M k => (1:MulChar (Ray M k) ℂ) g) W‖≤ s)
    (off : ∀ chi : MulChar (Ray M k) ℂ, chi≠ 1 →
      ‖weightedMode (fun g => chi g) W‖≤ eps) :
    ‖weightedMode (binaryPhase a b) W‖ ≤
      s*‖selectedCoefficient hm (1 : MulChar (Ray M k) ℂ) a b‖ +
        (Fintype.card (MulChar (Ray M k) ℂ):ℝ)*eps := by
  let := Part46l4.residueFintype hm
  let : Fintype (Part53HayesActualMass.U k) :=
    Fintype.ofEquiv (Digits k) (Part53HayesCoordinates.fullBinaryDigits k).symm
  rw [← principal_coeff_eq hm a b,mode_inversion_local]
  let C (chi : MulChar (Ray M k) ℂ) := rayCoefficient (binaryPhase a b) chi
  let f (chi : MulChar (Ray M k) ℂ) := C chi*weightedMode (fun g => chi g) W
  change ‖∑ chi,f chi‖ ≤ s*‖C 1‖+(Fintype.card (MulChar (Ray M k) ℂ):ℝ)*eps
  rw [← sum_erase_add univ f (mem_univ 1)]
  have hA : ‖f 1‖ ≤ s*‖C 1‖ := by
    unfold f
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right principal (norm_nonneg _)
  have hB : ‖∑ chi ∈ univ.erase 1,f chi‖≤(Fintype.card (MulChar (Ray M k) ℂ):ℝ)*eps := by
    calc
      _ ≤ ∑ chi ∈ univ.erase 1,‖f chi‖ := norm_sum_le _ _
      _ ≤ ∑ _chi ∈ (univ : Finset (MulChar (Ray M k) ℂ)).erase 1,eps := by
        apply sum_le_sum
        intro chi hchi
        unfold f
        rw [norm_mul]
        simpa only [one_mul] using mul_le_mul
          (rayCoefficient_norm_le (binaryPhase a b) (fun g => le_of_eq (binaryPhase_norm a b g)) chi)
          (off chi (mem_erase.mp hchi).1) (norm_nonneg _) (by norm_num : (0:ℝ)≤ 1)
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) ep0
  linarith only [norm_add_le (∑ chi ∈ univ.erase 1,f chi) (f 1),hA,hB]

open Filter Part53BoxParseval
open scoped Topology

def windowError (D n : ℕ) : ℝ :=
  (2:ℝ)^D*(factorError D (cut n) n/(n:ℝ)+roughError D n)

theorem windowError_nonneg (D n : ℕ) : 0≤ windowError D n := by
  unfold windowError
  have h := factorError_nonneg D (cut n) n
  have h' := roughError_nonneg D n
  positivity

private theorem card_window_real {M : F[X]} (hm : M.Monic) {k D : ℕ}
    [Fintype (MulChar (Ray M k) ℂ)] (w : M.natDegree+k≤ D) :
    (Fintype.card (MulChar (Ray M k) ℂ):ℝ)≤(2:ℝ)^D := by
  exact_mod_cast (ray_character_card hm k).trans (Nat.pow_le_pow_right (by decide) w)

/-- Actual normalized binary coefficients at a strict-u=3 frequency
    with no exceptional row. The rough and prime estimates are
    instantiated rather than supplied as a shared residual assumption. -/
theorem u3_mode_no_exception {M : F[X]} (hm : M.Monic) {k D n : ℕ}
    [Fintype (MulChar (Ray M k) ℂ)] (D1 : 1≤ D) (np : 0<n)
    (w : M.natDegree+k≤ D) (a : AdjoinRoot M) (b : Digits k) (s : Population) {C : ℝ}
    (small : ∀ chi : MulChar (Ray M k) ℂ, chi≠ 1 → SmallRoots D chi.toMonoidHom)
    (pA : ‖weightedMode (fun g : Ray M k => (1:MulChar (Ray M k) ℂ) g) (primeWeight n)‖≤ C)
    (pB : ‖weightedMode (fun g : Ray M k => (1:MulChar (Ray M k) ℂ) g) (roughWeight s n)‖≤ C) :
    let cap := C*‖selectedCoefficient hm (1 : MulChar (Ray M k) ℂ) a b‖+windowError D n
    ‖weightedMode (binaryPhase a b) (primeWeight n)‖≤ cap ∧
      ‖weightedMode (binaryPhase a b) (roughWeight s n)‖≤ cap := by
  let r := factorError D (cut n) n/(n:ℝ)
  let t := roughError D n
  have r0 : 0≤ r := div_nonneg (factorError_nonneg _ _ _) (by positivity)
  have t0 : 0≤ t := roughError_nonneg _ _
  have ep0 : 0≤ r+t := add_nonneg r0 t0
  have card := card_window_real hm w
  have hA := binary_one_atom hm a b (primeWeight n) ep0 pA (fun chi h =>
    (normalized_prime_residual hm D1 (cut_bounds np).2.1 np chi.toMonoidHom
      (small chi h)).trans (le_add_of_nonneg_right t0))
  have hB := binary_one_atom hm a b (roughWeight s n) ep0 pB (fun chi h =>
    (u3_actual_nonexceptional hm D1 np chi.toMonoidHom
      (small chi h) s).trans (le_add_of_nonneg_left r0))
  have h := add_le_add_right (mul_le_mul_of_nonneg_right card ep0)
    (C*‖selectedCoefficient hm (1 : MulChar (Ray M k) ℂ) a b‖)
  exact ⟨hA.trans h,hB.trans h⟩

/-- Actual normalized binary coefficients at a strict-u=3 frequency
    with the unique exceptional row present. -/
theorem u3_mode_with_exception {M : F[X]} (hm : M.Monic) {k D n : ℕ}
    [Fintype (MulChar (Ray M k) ℂ)] (D1 : 1≤ D) (np : 0<n)
    (w : M.natDegree+k≤ D) (a : AdjoinRoot M) (b : Digits k) (s : Population) {C : ℝ}
    (E : MulChar (Ray M k) ℂ) (ne : E≠ 1) (he : ExceptionalRoot D E.toMonoidHom)
    (pA : ‖weightedMode (fun g : Ray M k => (1:MulChar (Ray M k) ℂ) g) (primeWeight n)‖≤ C)
    (pB : ‖weightedMode (fun g : Ray M k => (1:MulChar (Ray M k) ℂ) g) (roughWeight s n)‖≤ C)
    (eA : ‖weightedMode (fun g : Ray M k => E g) (primeWeight n)‖≤ C)
    (eB : ‖weightedMode (fun g : Ray M k => E g) (roughWeight s n)‖≤ C) :
    let cap := C*‖selectedCoefficient hm (1 : MulChar (Ray M k) ℂ) a b‖+
      C*‖selectedCoefficient hm E a b‖+windowError D n
    ‖weightedMode (binaryPhase a b) (primeWeight n)‖≤ cap ∧
      ‖weightedMode (binaryPhase a b) (roughWeight s n)‖≤ cap := by
  let r := factorError D (cut n) n/(n:ℝ)
  let t := roughError D n
  have h0 : 0≤ r+t := add_nonneg (div_nonneg (factorError_nonneg _ _ _) (by positivity))
    (roughError_nonneg _ _)
  have h := prime_rough_two_atom hm D1 (cut_bounds np).2.1 np a b (roughWeight s n)
    E ne.symm (roughError_nonneg D n) pA eA pB eB
    (nonexceptional_rows_small hm D1 w E ne he)
    (fun chi h e => u3_actual_nonexceptional hm D1 np chi.toMonoidHom
      (nonexceptional_rows_small hm D1 w E ne he chi h e) s)
  have size := add_le_add_right (mul_le_mul_of_nonneg_right (card_window_real hm w) h0)
    (C*‖selectedCoefficient hm (1 : MulChar (Ray M k) ℂ) a b‖+C*‖selectedCoefficient hm E a b‖)
  exact ⟨h.1.trans size,h.2.trans size⟩

def mixedVariance {n : ℕ} (S : Finset (Digits n)) (f g : Digits n → ℝ) : ℝ :=
  (∑ h,(project S (correlation f g) h)^2)/(Fintype.card (Digits n):ℝ)

theorem mixedVariance_eq {n : ℕ} (S : Finset (Digits n)) (f g : Digits n → ℝ) :
    mixedVariance S f g = ∑ a ∈ S,(transform f a*transform g a)^2 := by
  unfold mixedVariance
  rw [← parseval]
  simp_rw [transform_project,transform_correlation,ite_pow,zero_pow (by decide : (2:ℕ)≠ 0)]
  rw [← sum_filter]
  have e : (univ : Finset (Digits n)).filter (fun a => a∈S)=S := by ext; simp
  rw [e]

private theorem cut_linear (n : ℕ) : (1/3:ℝ)*(n:ℝ)≤ cut n := by
  have h : n≤ 3*cut n := (Part53RoughU3Constants.cut_cap n).le
  have h' : (n:ℝ)≤ 3*(cut n:ℝ) := by exact_mod_cast h
  linarith

/-- The normalized strict-u=3 remainder remains negligible after the
    actual mixed parameter count and the n^4 variance normalization. -/
theorem u3_window_residual_vanish (D : ℕ → ℕ) (B : ℕ)
    (dpos : ∀ᶠ n : ℕ in atTop, 1≤ D n)
    (dsmall : ∀ᶠ n : ℕ in atTop, (D n:ℝ)≤ Real.sqrt (n:ℝ))
    (logcap : ∀ᶠ n : ℕ in atTop, (2:ℝ)^(D n)≤(n:ℝ)^B) :
    Tendsto (fun n : ℕ => (n:ℝ)^4 *
      (((D n:ℝ)+1)^2*((2:ℝ)^(D n))^2) * (windowError (D n) n)^4) atTop (𝓝 0) := by
  let c : ℝ := 1/3
  have cp : 0<c := by norm_num [c]
  have cb : ∀ᶠ n : ℕ in atTop, c*(n:ℝ)≤ cut n :=
    Eventually.of_forall cut_linear
  have δ := factorError_beats_powers D cut 0 cp dpos dsmall cb
  have δ0 : Tendsto (fun n=>factorError (D n) (cut n) n) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using δ
  have dl : ∀ᶠ n : ℕ in atTop, factorError (D n) (cut n) n≤ 1 := by
    filter_upwards [δ0.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n h using h.le
  have E := actual_window_losses_vanish D cut B 8 cp dpos dsmall cb logcap
  have major : Tendsto (fun n : ℕ => (6:ℝ)^4*((n:ℝ)^8*
      windowMultiplicity (D n)*(factorError (D n) (cut n) n)^4)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=(6:ℝ)^4)).mul E
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ major
  filter_upwards [dl,eventually_ge_atTop (1:ℕ)] with n hf hn
  let f := factorError (D n) (cut n) n
  have f0 : 0≤ f := factorError_nonneg _ _ _
  have n1 : (1:ℝ)≤ n := by exact_mod_cast hn
  have hfn : f/(n:ℝ)≤ f := div_le_self f0 n1
  have hf2 : f^2≤ f := by rw [pow_two]; exact mul_le_of_le_one_right f0 hf
  have er : f/(n:ℝ)+roughError (D n) n≤ 6*(n:ℝ)*f := by
    unfold roughError
    change f/(n:ℝ)+(3*f+(n+1:ℝ)*f^2)≤_
    have ne := mul_le_mul_of_nonneg_left hf2 (show 0≤(n+1:ℝ) by positivity)
    have cap : (n:ℝ)+5≤ 6*(n:ℝ) := by linarith
    nlinarith only [hfn,ne,mul_le_mul_of_nonneg_right cap f0]
  have big : windowError (D n) n≤(2:ℝ)^D n*(6*(n:ℝ)*f) :=
    mul_le_mul_of_nonneg_left er (by positivity)
  change (n:ℝ)^4 * (((D n:ℝ)+1)^2*((2:ℝ)^(D n))^2) *
      (windowError (D n) n)^4≤(6:ℝ)^4*((n:ℝ)^8*windowMultiplicity (D n)*f^4)
  calc
    _ ≤ (n:ℝ)^4 * (((D n:ℝ)+1)^2*((2:ℝ)^(D n))^2) *
        (((2:ℝ)^D n)*(6*(n:ℝ)*f))^4 := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (windowError_nonneg _ _) big _) (by positivity)
    _ = _ := by unfold windowMultiplicity; ring

/-- n^4 times the actual mixed projection variance tends to zero.
    The caller supplies the chosen-mode/common-core bookkeeping:
    S is the actual off-box mixed subset, p/e are its coefficient norms,
    their fourth sums vanish, and the two ray-to-additive estimates
    hold on S. No input on other (e.g. genuine minor) frequencies is used. -/
theorem mixed_band_variance_vanish (D : ℕ → ℕ) (B : ℕ)
    (S : ∀ n : ℕ, Finset (Digits n)) (A G p e : ∀ n : ℕ, Digits n → ℝ)
    (C : ℝ) (C0 : 0≤ C)
    (dpos : ∀ᶠ n : ℕ in atTop, 1≤ D n)
    (dsmall : ∀ᶠ n : ℕ in atTop, (D n:ℝ)≤ Real.sqrt (n:ℝ))
    (logcap : ∀ᶠ n : ℕ in atTop, (2:ℝ)^(D n)≤(n:ℝ)^B)
    (card : ∀ᶠ n : ℕ in atTop, ((S n).card:ℝ)≤((D n:ℝ)+1)^2*((2:ℝ)^(D n))^2)
    (p0 : Tendsto (fun n => ∑ i ∈ S n,(p n i)^4) atTop (𝓝 0))
    (e0 : Tendsto (fun n => ∑ i ∈ S n,(e n i)^4) atTop (𝓝 0))
    (approx : ∀ᶠ n : ℕ in atTop, ∀ i∈S n,
      0≤ p n i ∧ 0≤ e n i ∧
      |transform (A n) i|≤(C/(n:ℝ))*p n i+(C/(n:ℝ))*e n i+windowError (D n) n ∧
      |transform (G n) i|≤(C/(n:ℝ))*p n i+(C/(n:ℝ))*e n i+windowError (D n) n) :
    Tendsto (fun n : ℕ => (n:ℝ)^4*mixedVariance (S n) (A n) (G n)) atTop (𝓝 0) := by
  have tails := p0.add e0
  have E := u3_window_residual_vanish D B dpos dsmall logcap
  have J : Tendsto (fun n : ℕ => 27*(C^4*((∑ i∈S n,(p n i)^4)+(∑ i∈S n,(e n i)^4))+
      (n:ℝ)^4*(((D n:ℝ)+1)^2*((2:ℝ)^(D n))^2)*(windowError (D n) n)^4))
      atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using (tendsto_const_nhds (x := (27:ℝ))).mul
      (((tendsto_const_nhds (x:=C^4)).mul tails).add E)
  apply squeeze_zero' (Eventually.of_forall fun n => by unfold mixedVariance; positivity) _ J
  filter_upwards [card,approx,eventually_ge_atTop (1:ℕ)] with n hcard ha hn
  let er := windowError (D n) n
  have h0 := windowError_nonneg (D n) n
  have Q := Part53ProductEnergy.sum_bound (S n) (p n) (e n) (fun _=>er)
    (transform (A n)) (transform (G n)) (div_nonneg C0 (by positivity))
    (fun i hi => ⟨(ha i hi).1,(ha i hi).2.1,h0⟩) (fun i hi => (ha i hi).2.2)
  rw [mixedVariance_eq]
  simp only [sum_const,nsmul_eq_mul] at Q
  have nr : (n:ℝ)≠ 0 := by exact_mod_cast (show n≠ 0 by omega)
  calc
    _ ≤ (n:ℝ)^4*(27*((C/(n:ℝ))^4*((∑ i∈S n,(p n i)^4)+(∑ i∈S n,(e n i)^4))+
        ((S n).card:ℝ)*er^4)) := mul_le_mul_of_nonneg_left Q (by positivity)
    _ = 27*(C^4*((∑ i∈S n,(p n i)^4)+(∑ i∈S n,(e n i)^4))+
        (n:ℝ)^4*((S n).card:ℝ)*er^4) := by field_simp
    _ ≤ _ := by gcongr

/-- Finite fourth budgets from the principal window and common
    exceptional core suffice; no separate analytic limit for these
    two sums is required. -/
theorem mixed_band_from_actual_budgets (D w : ℕ → ℕ) (B : ℕ)
    (S : ∀ n : ℕ, Finset (Digits n)) (A G p e : ∀ n : ℕ, Digits n → ℝ)
    (C : ℝ) (C0 : 0≤ C) (wl : Tendsto w atTop atTop)
    (dpos : ∀ᶠ n : ℕ in atTop, 1≤ D n)
    (dsmall : ∀ᶠ n : ℕ in atTop, (D n:ℝ)≤ Real.sqrt (n:ℝ))
    (logcap : ∀ᶠ n : ℕ in atTop, (2:ℝ)^(D n)≤(n:ℝ)^B)
    (card : ∀ᶠ n : ℕ in atTop, ((S n).card:ℝ)≤((D n:ℝ)+1)^2*((2:ℝ)^(D n))^2)
    (pCap : ∀ᶠ n : ℕ in atTop, (∑ i ∈ S n,(p n i)^4)≤
      Part53PrincipalBand.principalWindow (w n) (D n))
    (eCap : ∀ᶠ n : ℕ in atTop, (∑ i ∈ S n,(e n i)^4)≤
      (4*144*144/(1-63/128):ℝ)*(63/64:ℝ)^(w n))
    (approx : ∀ᶠ n : ℕ in atTop, ∀ i∈S n,
      0≤ p n i ∧ 0≤ e n i ∧
      |transform (A n) i|≤(C/(n:ℝ))*p n i+(C/(n:ℝ))*e n i+windowError (D n) n ∧
      |transform (G n) i|≤(C/(n:ℝ))*p n i+(C/(n:ℝ))*e n i+windowError (D n) n) :
    Tendsto (fun n : ℕ => (n:ℝ)^4*mixedVariance (S n) (A n) (G n)) atTop (𝓝 0) := by
  have pGeom := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (r:=(63/128:ℝ)) (by norm_num) (by norm_num)).comp wl
  have eGeom := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (r:=(63/64:ℝ)) (by norm_num) (by norm_num)).comp wl
  have pMajor : Tendsto (fun n : ℕ => 144*(63/128:ℝ)^(w n+1)/(1-63/128)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x:=(144:ℝ))).mul
      (pGeom.mul (tendsto_const_nhds (x:=(63/128:ℝ))))
    have h' := h.div_const (1-63/128:ℝ)
    simpa only [mul_zero,zero_mul,zero_div,pow_succ,Function.comp_apply] using h'
  have eMajor : Tendsto (fun n : ℕ => (4*144*144/(1-63/128):ℝ)*(63/64:ℝ)^(w n))
      atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using
      (tendsto_const_nhds (x:=(4*144*144/(1-63/128):ℝ))).mul eGeom
  have p0 := squeeze_zero' (Eventually.of_forall (fun n => show
      0≤∑ i ∈ S n,(p n i)^4 by positivity))
    (pCap.mono fun n hn => hn.trans (Part53PrincipalBand.principalWindow_bound (w n) (D n))) pMajor
  have e0 := squeeze_zero' (Eventually.of_forall (fun n => show
      0≤∑ i ∈ S n,(e n i)^4 by positivity)) eCap eMajor
  exact mixed_band_variance_vanish D B S A G p e C C0 dpos dsmall logcap card p0 e0 approx

end
end SuperPolyChar2.Part53U3BandVariance
#print axioms SuperPolyChar2.Part53U3BandVariance.u3_rough_unnormalized_cap
#print axioms SuperPolyChar2.Part53U3BandVariance.u3_rough_normalized_cap
#print axioms SuperPolyChar2.Part53U3BandVariance.u3_actual_nonexceptional
#print axioms SuperPolyChar2.Part53U3BandVariance.binary_one_atom


#print axioms SuperPolyChar2.Part53U3BandVariance.u3_window_residual_vanish
#print axioms SuperPolyChar2.Part53U3BandVariance.mixed_band_variance_vanish


#print axioms SuperPolyChar2.Part53U3BandVariance.u3_mode_no_exception
#print axioms SuperPolyChar2.Part53U3BandVariance.u3_mode_with_exception

#print axioms SuperPolyChar2.Part53U3BandVariance.mixed_band_from_actual_budgets


