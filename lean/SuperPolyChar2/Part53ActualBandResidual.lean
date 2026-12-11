import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.MulChar.Duality
import SuperPolyChar2.Part53RayResidual
import SuperPolyChar2.Part53PrimeWindowDecay
import SuperPolyChar2.Part53MixedBandBridge
import SuperPolyChar2.Part53PrincipalBand

/-! # Actual two-atom residual for the binary mixed window -/
namespace SuperPolyChar2.Part53ActualBandResidual
open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part53RaySeries Part53RayPolynomial Part53RayEuler Part53RayPrime
open Part53RayInversion Part53RayResidual Part53HayesBinary Part53MixedBandBridge
open scoped Classical
noncomputable section

abbrev F := ZMod 2
attribute [local instance] fintypeMonicDegK

def binaryPhase {M : F[X]} {k : ℕ} (a : AdjoinRoot M) (b : Digits k)
    (g : Ray M k) : ℂ :=
  (Part53FiniteGaussBinary.phase (a*(g.1 : AdjoinRoot M)):ℂ) *
    Part53HayesExpansion.phase Part53HayesActualMass.sign
      (Part53HayesActualMass.digitWeight b) g.2

theorem binaryPhase_norm {M : F[X]} {k : ℕ} (a : AdjoinRoot M) (b : Digits k)
    (g : Ray M k) : ‖binaryPhase a b g‖=1 := by
  unfold binaryPhase
  rw [norm_mul]
  have I : ‖Part53HayesExpansion.phase Part53HayesActualMass.sign
      (Part53HayesActualMass.digitWeight b) g.2‖=1 :=
    Part53HayesActualMass.sign_norm _
  rw [I,mul_one]
  unfold Part53FiniteGaussBinary.phase Part42c.primeSign
  have T : ∀ x : F, x=0 ∨ x=1 := by decide
  suffices ∀ x : F, ‖(Char2Chowla.Part25d1.walshSign x:ℂ)‖=1 from this _
  intro x
  rcases T x with h|h <;> simp [h,Char2Chowla.Part25d1.walshSign]

/-- The analytic window condition on all reciprocal roots, with the
    logarithmic derivative normalization used by PrimeWindowDecay. -/
def SmallRoots {M : F[X]} {k : ℕ} (D : ℕ) (chi : Ray M k →* ℂ) : Prop :=
  ∃ d : ℕ, ∃ a : Fin d → ℂ, d≤ D ∧
    (∀ t : ℕ, 1≤ t → (rayWeight M k chi).trace t=-(∑ i,(a i)^t)) ∧
    (∀ i, ‖a i‖≤(qK F:ℝ)*(1-1/(100000*(D:ℝ))))

/-- Genuine near-edge witness in the same reciprocal-root polynomial,
    not an arbitrary exceptional label at a frequency. -/
def ExceptionalRoot {M : F[X]} {k : ℕ} (D : ℕ) (chi : Ray M k →* ℂ) : Prop :=
  ∃ a : Fin (rayPolynomial M k chi).natDegree → ℂ,
    (∀ t : ℕ, 1≤ t → (rayWeight M k chi).trace t=-(∑ i,(a i)^t)) ∧
    ∃ i,(qK F:ℝ)*(1-1/(100000*(D:ℝ)))<‖a i‖

theorem small_or_exceptional {M : F[X]} (hm : M.Monic) {k D : ℕ}
    (window : M.natDegree+k≤ D) (chi : Ray M k →* ℂ)
    (non : ∃ g, chi g≠ 1) : SmallRoots D chi ∨ ExceptionalRoot D chi := by
  obtain ⟨a,_,ta⟩ := ray_reciprocal_traces hm chi non
  have hd : (rayPolynomial M k chi).natDegree≤ D := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_rayPolynomial hm chi non]
    exact coefficient_zero hm (by omega) chi non
  by_cases h : ∀ i, ‖a i‖≤(qK F:ℝ)*(1-1/(100000*(D:ℝ)))
  · exact Or.inl ⟨_,a,hd,ta,h⟩
  · push Not at h
    exact Or.inr ⟨a,ta,h⟩

open Part53RayTransport

/-- Two actual exceptional witnesses have the same ray after lifting
    to the common product modulus. SupportedCore can then recover their
    common inverse primitive core at contributing frequency cells. -/
theorem exceptional_lifts_agree {M N : F[X]} (hm : M.Monic) (hn : N.Monic)
    {k l D : ℕ} (D1 : 1≤ D) (wM : M.natDegree+k≤ D) (wN : N.natDegree+l≤ D)
    (chi : Ray M k →* ℂ) (eta : Ray N l →* ℂ)
    (cn : ∃ g,chi g≠ 1) (en : ∃ g,eta g≠ 1)
    (hc : ExceptionalRoot D chi) (he : ExceptionalRoot D eta) :
    pull (dvd_mul_right M N) (Nat.le_max_left k l) chi =
      pull (show N ∣ M*N from ⟨M,mul_comm _ _⟩) (Nat.le_max_right k l) eta := by
  obtain ⟨a,ta,i,ha⟩ := hc
  obtain ⟨b,tb,j,hb⟩ := he
  exact Part53RayExceptionActual.actual_cross_modulus_exception_unique
    hm hn D1 wM wN chi eta cn en a b ta tb i j ha hb

private theorem nonprincipal_exists {M : F[X]} {k : ℕ}
    {chi : MulChar (Ray M k) ℂ} (h : chi≠ 1) :
    ∃ g, chi.toMonoidHom g≠ 1 := by
  by_contra! z
  apply h
  apply MulChar.ext
  intro u
  exact (z u).trans (MulChar.one_apply u.isUnit).symm

/-- At one actual ray modulus there cannot be two different
    nonprincipal exceptional characters. Surjectivity removes the
    common-product lift from the cross-modulus assertion. -/
theorem exceptional_local_unique {M : F[X]} (hm : M.Monic) {k D : ℕ}
    (D1 : 1≤ D) (window : M.natDegree+k≤ D)
    (chi eta : MulChar (Ray M k) ℂ) (cn : chi≠ 1) (en : eta≠ 1)
    (hc : ExceptionalRoot D chi.toMonoidHom) (he : ExceptionalRoot D eta.toMonoidHom) :
    chi=eta := by
  have A := exceptional_lifts_agree hm hm D1 window window chi.toMonoidHom eta.toMonoidHom
    (nonprincipal_exists cn) (nonprincipal_exists en) hc he
  have surj := rayReduce_surjective (hm.mul hm) (dvd_mul_right M M) (Nat.le_max_left k k)
  apply MulChar.ext
  intro u
  obtain ⟨v,hv⟩ := surj (u:Ray M k)
  have eq := congrArg (fun f : Ray (M*M) (max k k) →* ℂ => f v) A
  change chi (rayReduce (dvd_mul_right M M) (Nat.le_max_left k k) v) =
    eta (rayReduce (dvd_mul_right M M) (Nat.le_max_left k k) v) at eq
  simpa only [hv] using eq

/-- If E contributes an exceptional root, all other nonprincipal
    local rows are small. This supplies the actual input to the
    two-atom estimate without assuming a uniform gap separately. -/
theorem nonexceptional_rows_small {M : F[X]} (hm : M.Monic) {k D : ℕ}
    (D1 : 1≤ D) (window : M.natDegree+k≤ D)
    (E : MulChar (Ray M k) ℂ) (en : E≠ 1) (he : ExceptionalRoot D E.toMonoidHom)
    (chi : MulChar (Ray M k) ℂ) (cn : chi≠ 1) (ce : chi≠ E) :
    SmallRoots D chi.toMonoidHom := by
  rcases small_or_exceptional hm window chi.toMonoidHom (nonprincipal_exists cn) with hs|hb
  · exact hs
  · exact (ce (exceptional_local_unique hm D1 window chi E cn en hb he)).elim

def factorError (D m n : ℕ) : ℝ :=
  (D:ℝ)*Real.exp (-(m:ℝ)/(100000*(D:ℝ))) +
    (n:ℝ)*(Real.sqrt (2:ℝ)/2)^m

theorem factorError_nonneg (D m n : ℕ) : 0≤ factorError D m n := by
  unfold factorError
  positivity

/-- Uniform over the whole rough-factor degree interval, with the
    exact prime ray sums from PrimeWindowDecay. -/
theorem factor_prime_cap {M : F[X]} (hm : M.Monic) {k D m j n : ℕ}
    (D1 : 1≤ D) (mJ : m≤ j) (jN : j≤ n) (jp : 0<j)
    (chi : Ray M k →* ℂ) (h : SmallRoots D chi) :
    ‖∑ P ∈ monicIrredFinsetK F j,valueOnMonics (rayWeight M k chi) P‖ ≤
      ((2:ℝ)^j/(j:ℝ))*factorError D m n := by
  obtain ⟨d,a,dd,ta,none⟩ := h
  simpa only [factorError,show qK F=2 by decide,Nat.cast_ofNat] using
    Part53PrimeWindowDecay.nonexceptional_rough_prime_cap hm D1 mJ jN jp chi a dd ta none

def weightedMode {M : F[X]} {k n : ℕ} (phase : Ray M k → ℂ)
    (W : MonicDegK F n → ℂ) : ℂ :=
  ∑ P,W P*((point M k n P).elim 0 phase)

def primeWeight (n : ℕ) (P : MonicDegK F n) : ℂ :=
  if Irreducible P.val then ((2:ℂ)^n)⁻¹ else 0

private theorem primeVal_eq_point {M : F[X]} {k n : ℕ} (chi : Ray M k →* ℂ)
    (P : MonicDegK F n) :
    (point M k n P).elim 0 chi = valueOnMonics (rayWeight M k chi) P.val := by
  obtain ⟨P,hm,rfl⟩ := P
  simp only [valueOnMonics,dite_eq_left hm,rayWeight,rayValue]

theorem weightedMode_prime_eq {M : F[X]} {k n : ℕ} (chi : Ray M k →* ℂ) :
    weightedMode chi (primeWeight n) = ((2:ℂ)^n)⁻¹ *
      (∑ P ∈ monicIrredFinsetK F n,valueOnMonics (rayWeight M k chi) P) := by
  unfold weightedMode primeWeight
  simp_rw [primeVal_eq_point chi,ite_mul,zero_mul]
  rw [← sum_filter, mul_sum]
  refine sum_bij (fun P _ => P.val) ?_ ?_ ?_ ?_
  · intro P hp
    exact mem_monicIrredFinsetK.mpr ⟨P.property.1,P.property.2,(mem_filter.mp hp).2⟩
  · intro P _ Q _ eq
    exact Subtype.ext eq
  · intro P hp
    obtain ⟨pm,pn,pi⟩ := mem_monicIrredFinsetK.mp hp
    exact ⟨⟨P,pm,pn⟩,mem_filter.mpr ⟨mem_univ _,pi⟩,rfl⟩
  · intro P _
    rfl

theorem normalized_prime_residual {M : F[X]} (hm : M.Monic) {k D m n : ℕ}
    (D1 : 1≤ D) (mn : m≤ n) (np : 0<n) (chi : Ray M k →* ℂ)
    (small : SmallRoots D chi) :
    ‖weightedMode chi (primeWeight n)‖ ≤ factorError D m n/(n:ℝ) := by
  rw [weightedMode_prime_eq,norm_mul,norm_inv,norm_pow,Complex.norm_ofNat]
  have h := factor_prime_cap hm D1 mn le_rfl np chi small
  calc
    _ ≤ ((2:ℝ)^n)⁻¹ * ((2:ℝ)^n/(n:ℝ)*factorError D m n) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      have nz : (2:ℝ)^n≠ 0 := by positivity
      field_simp

private theorem binary_coefficient_eq {M : F[X]} (hm : M.Monic) {k : ℕ}
    [Fintype (Ray M k)] (a : AdjoinRoot M) (b : Digits k) (chi : MulChar (Ray M k) ℂ) :
    rayCoefficient (binaryPhase a b) chi=selectedCoefficient hm chi a b := by
  unfold selectedCoefficient rayCoefficient binaryPhase
  simp only [Fintype.card_eq_nat_card]
  congr 1
  apply sum_congr
  · ext g
    simp only [mem_univ]
  · intro g _
    rfl

private theorem mode_inversion {M : F[X]} {k n : ℕ} [Fintype (Ray M k)]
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

/-- Specialization of the two-atom estimate to the actual finite residue
    and binary upper phase on monic inputs. Bounds on the rough signed
    sequence are independent inputs: prime cancellation is not silently
    reused for that sequence. -/
theorem actual_binary_two_atom {M : F[X]} (hm : M.Monic) {k n : ℕ}
    [Fintype (MulChar (Ray M k) ℂ)]
    (a : AdjoinRoot M) (b : Digits k)
    (W : MonicDegK F n → ℂ) (E : MulChar (Ray M k) ℂ) (ne : 1≠ E)
    {s eps : ℝ} (eps0 : 0≤ eps)
    (pr : ‖weightedMode (fun g : Ray M k => (1:MulChar (Ray M k) ℂ) g) W‖≤ s)
    (ex : ‖weightedMode (fun g : Ray M k => E g) W‖≤ s)
    (off : ∀ chi : MulChar (Ray M k) ℂ, chi≠ 1 → chi≠ E →
      ‖weightedMode (fun g : Ray M k => chi g) W‖≤ eps) :
    ‖weightedMode (binaryPhase a b) W‖ ≤
      s*‖selectedCoefficient hm (1 : MulChar (Ray M k) ℂ) a b‖ +
      s*‖selectedCoefficient hm E a b‖ +
      (Fintype.card (MulChar (Ray M k) ℂ):ℝ)*eps := by
  let := Part46l4.residueFintype hm
  let : Fintype (Part53HayesActualMass.U k) :=
    Fintype.ofEquiv (Digits k) (Part53HayesCoordinates.fullBinaryDigits k).symm
  rw [← binary_coefficient_eq hm a b,← binary_coefficient_eq hm a b]
  rw [mode_inversion]
  exact two_atom_error 1 E ne (fun chi => weightedMode (fun g => chi g) W)
    (rayCoefficient (binaryPhase a b)) eps0 pr ex off
    (rayCoefficient_norm_le (binaryPhase a b) fun g => le_of_eq (binaryPhase_norm a b g))

/-- Same actual mixed mode for both the prime input and a rough signed
    output. Prime residuals come from SmallRoots and the uniform
    logarithmic window; the rough transform input remains explicit. -/
theorem prime_rough_two_atom {M : F[X]} (hm : M.Monic) {k D m n : ℕ}
    [Fintype (MulChar (Ray M k) ℂ)]
    (D1 : 1≤ D) (mn : m≤ n) (np : 0<n)
    (a : AdjoinRoot M) (b : Digits k) (W : MonicDegK F n → ℂ)
    (E : MulChar (Ray M k) ℂ) (ne : 1≠ E)
    {s eta : ℝ} (eta0 : 0≤ eta)
    (pA : ‖weightedMode (fun g : Ray M k => (1:MulChar (Ray M k) ℂ) g) (primeWeight n)‖≤ s)
    (eA : ‖weightedMode (fun g : Ray M k => E g) (primeWeight n)‖≤ s)
    (pB : ‖weightedMode (fun g : Ray M k => (1:MulChar (Ray M k) ℂ) g) W‖≤ s)
    (eB : ‖weightedMode (fun g : Ray M k => E g) W‖≤ s)
    (small : ∀ chi : MulChar (Ray M k) ℂ, chi≠ 1 → chi≠ E → SmallRoots D chi.toMonoidHom)
    (rough : ∀ chi : MulChar (Ray M k) ℂ, chi≠ 1 → chi≠ E → ‖weightedMode (fun g => chi g) W‖≤ eta) :
    let H := s*‖selectedCoefficient hm (1 : MulChar (Ray M k) ℂ) a b‖ +
      s*‖selectedCoefficient hm E a b‖ +
        (Fintype.card (MulChar (Ray M k) ℂ):ℝ)*(factorError D m n/(n:ℝ)+eta)
    ‖weightedMode (binaryPhase a b) (primeWeight n)‖≤ H ∧
      ‖weightedMode (binaryPhase a b) W‖≤ H := by
  let ep := factorError D m n/(n:ℝ)
  have ep0 : 0≤ ep := div_nonneg (factorError_nonneg D m n) (by positivity)
  have sum0 : 0≤ ep+eta := add_nonneg ep0 eta0
  refine ⟨actual_binary_two_atom hm a b _ E ne sum0 pA eA ?_,
    actual_binary_two_atom hm a b _ E ne sum0 pB eB ?_⟩
  · intro chi cp ce
    exact (normalized_prime_residual hm D1 mn np chi.toMonoidHom
      (small chi cp ce)).trans (le_add_of_nonneg_right eta0)
  · intro chi cp ce
    exact (rough chi cp ce).trans (le_add_of_nonneg_left ep0)

/-- The character-count loss in the inversion error is at most the
    size of the full additive residue/top-digit parameter group. -/
theorem ray_character_card {M : F[X]} (hm : M.Monic) (k : ℕ)
    [Fintype (MulChar (Ray M k) ℂ)] :
    Fintype.card (MulChar (Ray M k) ℂ) ≤ 2^(M.natDegree+k) := by
  let := Part46l4.residueFintype hm
  let : Fintype (Part53HayesActualMass.U k) :=
    Fintype.ofEquiv (Digits k) (Part53HayesCoordinates.fullBinaryDigits k).symm
  let e : (Ray M k)ˣ ≃ Ray M k :=
    ⟨Units.val,fun g => ⟨g,g⁻¹,mul_inv_cancel _,inv_mul_cancel _⟩,
      fun _ => Units.ext rfl,fun _ => rfl⟩
  have A : Fintype.card (AdjoinRoot M)=2^M.natDegree := by
    rw [Fintype.card_congr (AdjoinRoot.powerBasisAux' hm).equivFun.toEquiv]
    simp
  have U : Fintype.card (Part53HayesActualMass.U k)=2^k := by
    rw [Fintype.card_congr (Part53HayesCoordinates.fullBinaryDigits k)]
    simp
  have Ule : Fintype.card ((AdjoinRoot M)ˣ)≤ 2^M.natDegree := by
    rw [← A]
    exact Fintype.card_le_of_injective Units.val Units.val_injective
  rw [Fintype.card_eq_nat_card,
    MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,
    Nat.card_congr e,Nat.card_eq_fintype_card]
  change Fintype.card ((AdjoinRoot M)ˣ × Part53HayesActualMass.U k) ≤ _
  rw [Fintype.card_prod,U,pow_add]
  exact Nat.mul_le_mul_right _ Ule

open Filter
open scoped Topology

private theorem sqrt_poly_exp_zero (P : ℕ) {c : ℝ} (cp : 0<c) :
    Tendsto (fun n : ℕ => (Real.sqrt (n:ℝ))^P *
      Real.exp (-c*Real.sqrt (n:ℝ))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (P:ℝ) c cp).comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  change Tendsto (fun n : ℕ => (Real.sqrt (n:ℝ))^(P:ℝ) * Real.exp (-c*Real.sqrt (n:ℝ))) atTop (𝓝 0) at h
  simpa only [Real.rpow_natCast] using h

/-- The actual PrimeWindowDecay error beats every inverse power,
    uniformly when m is linear and D is at most square-root size.
    The logarithmic mixed window is well inside this range. -/
theorem factorError_beats_powers (D m : ℕ → ℕ) (P : ℕ) {c : ℝ} (cp : 0<c)
    (dpos : ∀ᶠ n : ℕ in atTop, 1≤ D n)
    (dsmall : ∀ᶠ n : ℕ in atTop, (D n:ℝ)≤ Real.sqrt (n:ℝ))
    (mlarge : ∀ᶠ n : ℕ in atTop, c*(n:ℝ)≤ m n) :
    Tendsto (fun n : ℕ => (n:ℝ)^P*factorError (D n) (m n) n) atTop (𝓝 0) := by
  have hA := sqrt_poly_exp_zero (2*P+1) (c:=c/100000) (by positivity)
  have hB := sqrt_poly_exp_zero (2*P+2) (c:=c/4) (by positivity)
  apply squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (by positivity) (factorError_nonneg _ _ _)) _ (by simpa using hA.add hB)
  filter_upwards [dpos,dsmall,mlarge,eventually_ge_atTop (1:ℕ)] with n hd hs hm hn
  let t := Real.sqrt (n:ℝ)
  have t0 : 0≤ t := Real.sqrt_nonneg _
  have tsq : t^2=(n:ℝ) := Real.sq_sqrt (by positivity)
  have t1 : 1≤ t := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using (show (1:ℝ)≤n by exact_mod_cast hn))
  have tN : t≤(n:ℝ) := by
    rw [← tsq,pow_two]
    exact le_mul_of_one_le_right t0 t1
  have d0 : 0<(D n:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hd)
  have E1 : Real.exp (-(m n:ℝ)/(100000*(D n:ℝ))) ≤ Real.exp (-(c/100000*t)) := by
    apply Real.exp_le_exp.mpr
    have X : (c/100000)*t≤(m n:ℝ)/(100000*(D n:ℝ)) := by
      apply (le_div_iff₀ (by positivity : 0<100000*(D n:ℝ))).mpr
      calc
        _ = c*(t*(D n:ℝ)) := by ring
        _ ≤ c*(t*t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs t0) cp.le
        _ = c*(n:ℝ) := by rw [← sq,tsq]
        _ ≤ _ := hm
    rw [neg_div]
    exact neg_le_neg X
  have base : Real.sqrt (2:ℝ)/2 ≤ Real.exp (-(1/4:ℝ)) := by
    have hs2 : Real.sqrt (2:ℝ)≤ 3/2 := (Real.sqrt_le_iff).mpr (by norm_num)
    calc
      _ ≤ (3/4:ℝ) := by linarith
      _ = -(1/4:ℝ)+1 := by norm_num
      _ ≤ _ := Real.add_one_le_exp _
  have E2 : (Real.sqrt (2:ℝ)/2)^(m n) ≤ Real.exp (-(c/4*t)) := by
    calc
      _ ≤ (Real.exp (-(1/4:ℝ)))^(m n) := pow_le_pow_left₀ (by positivity) base _
      _ = Real.exp (-(m n:ℝ)/4) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have h := (mul_le_mul_of_nonneg_left tN cp.le).trans hm
        linarith)
  have Pn : (n:ℝ)^P = t^(2*P) := by rw [pow_mul,tsq]
  change (n:ℝ)^P*factorError (D n) (m n) n ≤
    t^(2*P+1)*Real.exp (-(c/100000*t))+t^(2*P+2)*Real.exp (-(c/4*t))
  rw [Pn]
  calc
    _ ≤ t^(2*P)*(t*Real.exp (-(c/100000*t)) + t^2*Real.exp (-(c/4*t))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold factorError
      rw [tsq]
      exact add_le_add
        (mul_le_mul hs E1 (by positivity) t0)
        (mul_le_mul_of_nonneg_left E2 (by positivity))
    _ = _ := by rw [pow_add,pow_add,pow_one]; ring

/-- Polynomially many actual rational/top modes, multiplied by the
    fourth power of the per-ray-character-count loss. -/
def windowMultiplicity (D : ℕ) : ℝ := ((D:ℝ)+1)^2*((2:ℝ)^D)^6

theorem actual_window_losses_vanish (D m : ℕ → ℕ) (B P : ℕ) {c : ℝ} (cp : 0<c)
    (dpos : ∀ᶠ n : ℕ in atTop, 1≤ D n)
    (dsmall : ∀ᶠ n : ℕ in atTop, (D n:ℝ)≤ Real.sqrt (n:ℝ))
    (mlarge : ∀ᶠ n : ℕ in atTop, c*(n:ℝ)≤ m n)
    (logcap : ∀ᶠ n : ℕ in atTop, (2:ℝ)^(D n)≤(n:ℝ)^B) :
    Tendsto (fun n : ℕ => (n:ℝ)^P * windowMultiplicity (D n) *
      (factorError (D n) (m n) n)^4) atTop (𝓝 0) := by
  let N := 6*B+P+2
  have t := factorError_beats_powers D m N cp dpos dsmall mlarge
  have major : Tendsto (fun n : ℕ => (4:ℝ)*((n:ℝ)^N*
      factorError (D n) (m n) n)^4) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (4:ℕ)≠ 0),mul_zero] using
      (tendsto_const_nhds (x:=(4:ℝ))).mul (t.pow 4)
  apply squeeze_zero' (Eventually.of_forall fun n => by unfold windowMultiplicity; positivity) _ major
  filter_upwards [dsmall,logcap,eventually_ge_atTop (1:ℕ)] with n hD hlog hn
  have n1 : (1:ℝ)≤ n := by exact_mod_cast hn
  have rt1 : 1≤ Real.sqrt (n:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using n1)
  have rN : Real.sqrt (n:ℝ)≤ n := by
    calc
      _ ≤ Real.sqrt (n:ℝ) * Real.sqrt (n:ℝ) :=
        le_mul_of_one_le_right (by positivity) rt1
      _ = _ := Real.mul_self_sqrt (by positivity)
  have h1 : ((D n:ℝ)+1)^2≤(2*(n:ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [hD.trans rN]) _
  have h2 : ((2:ℝ)^(D n))^6≤(n:ℝ)^(B*6) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hlog _
  have pN : (1:ℝ)≤(n:ℝ)^N := one_le_pow₀ n1
  have p4 : (n:ℝ)^N≤((n:ℝ)^N)^4 := by
    simpa only [pow_one] using (pow_le_pow_right₀ pN (show (1:ℕ)≤ 4 by decide))
  let f := factorError (D n) (m n) n
  have ph : 0≤ f := factorError_nonneg _ _ _
  change (n:ℝ)^P * windowMultiplicity (D n) * f^4 ≤ 4*((n:ℝ)^N*f)^4
  unfold windowMultiplicity
  calc
    _ ≤ (n:ℝ)^P * ((2*(n:ℝ))^2*((n:ℝ)^(B*6))) * f^4 := by gcongr
    _ = 4*(n:ℝ)^N*f^4 := by
      rw [mul_pow,show N=P+2+B*6 by unfold N; omega,pow_add,pow_add]
      ring
    _ ≤ 4*((n:ℝ)^N)^4*f^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p4 (by norm_num)) (by positivity)
    _ = _ := by rw [mul_pow]; ring

end
end SuperPolyChar2.Part53ActualBandResidual
#print axioms SuperPolyChar2.Part53ActualBandResidual.factor_prime_cap
#print axioms SuperPolyChar2.Part53ActualBandResidual.actual_binary_two_atom
#print axioms SuperPolyChar2.Part53ActualBandResidual.normalized_prime_residual

#print axioms SuperPolyChar2.Part53ActualBandResidual.prime_rough_two_atom

#print axioms SuperPolyChar2.Part53ActualBandResidual.factorError_beats_powers


#print axioms SuperPolyChar2.Part53ActualBandResidual.actual_window_losses_vanish

#print axioms SuperPolyChar2.Part53ActualBandResidual.ray_character_card



#print axioms SuperPolyChar2.Part53ActualBandResidual.exceptional_lifts_agree

#print axioms SuperPolyChar2.Part53ActualBandResidual.nonexceptional_rows_small




