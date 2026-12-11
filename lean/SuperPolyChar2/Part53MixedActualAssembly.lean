import SuperPolyChar2.Part53ActualRayPhase
import SuperPolyChar2.Part53U3BandVariance

namespace SuperPolyChar2.Part53MixedActualAssembly
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part53HayesBinary Part53ArithmeticBoxes Part53ActualRayPhase Part53ActualFrequencyBridge
open Part53RaySeries Part53RayResidual Part53ActualBandResidual Part53U3BandVariance
open Part53FixedRoughBinPrime Part53RayInversion Part53MixedBandBridge
open Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
attribute [local instance] fintypeMonicDegK

abbrev F := ZMod 2

def primeProfile (n : ℕ) (x : Digits n) : ℝ :=
  if Irreducible (monicOf x).val then 1 else 0

def profileSign (s : Population) (P : F[X]) : ℝ :=
  match s with
  | .rough => 1
  | .moebius => muK P
  | .liouville => lambdaK P

theorem profileSign_cast (s : Population) (P : F[X]) :
    (profileSign s P : ℂ)=signWeight s P := by
  cases s <;> simp [profileSign,signWeight]

def roughProfile (s : Population) (n : ℕ) (x : Digits n) : ℝ :=
  if Rough (cut n) (monicOf x).val then profileSign s (monicOf x).val else 0

theorem transform_weightedMode {n k : ℕ} {M : F[X]} (hm : M.Monic) (kn : k≤n)
    (a : F[X]) (b : Digits k) (gamma : Digits n)
    (expansion : ∀ i : Fin n, gamma i=ratBit M a i.val+upperBit b i)
    (v : MonicDegK F n → ℝ)
    (support : ∀ P : MonicDegK F n, v P≠0 → IsUnit (AdjoinRoot.mk M P.val)) :
    (Part53BoxParseval.transform (fun x => v (monicOf x)) gamma : ℂ) =
      Part53HayesActualMass.sign (laurent M a (X^n)) *
      weightedMode (binaryPhase (AdjoinRoot.mk M a) b)
        (fun P => ((2:ℂ)^n)⁻¹*(v P:ℂ)) := by
  have card : Fintype.card (Digits n)=2^n := by simp [Digits,Fintype.card_pi,ZMod.card]
  unfold Part53BoxParseval.transform weightedMode
  rw [card]
  push_cast
  rw [div_eq_inv_mul,mul_sum,mul_sum]
  symm
  rw [← (monicEquiv n).sum_comp]
  apply sum_congr rfl
  intro x _
  change Part53HayesActualMass.sign (laurent M a (X^n)) *
    (((2:ℂ)^n)⁻¹*(v (monicOf x):ℂ)*(point M k n (monicOf x)).elim 0
      (binaryPhase (AdjoinRoot.mk M a) b)) = ((2:ℂ)^n)⁻¹ * ((v (monicOf x):ℂ)*(walsh gamma x:ℂ))
  by_cases h : v (monicOf x)=0
  · simp [h]
  · have hu := support (monicOf x) h
    have pt : point M k n (monicOf x) = some (hu.unit,Part53HayesUnits.reverseUnit k (monicOf x).property.1) := by
      unfold point
      rw [dite_eq_left hu]
    rw [pt,Option.elim_some,walsh_eq_point hm kn a b gamma x expansion pt]
    ring

theorem transform_prime {n k : ℕ} {M : F[X]} (hm : M.Monic) (kn : k≤n) (d : M.natDegree<n)
    (a : F[X]) (b : Digits k) (gamma : Digits n)
    (expansion : ∀ i : Fin n, gamma i=ratBit M a i.val+upperBit b i) :
    |Part53BoxParseval.transform (primeProfile n) gamma| =
      ‖weightedMode (binaryPhase (AdjoinRoot.mk M a) b) (primeWeight n)‖ := by
  let v : MonicDegK F n → ℝ := fun P => if Irreducible P.val then 1 else 0
  have h := transform_weightedMode hm kn a b gamma expansion v (fun P hn => by
    apply prime_finite_unit hm d _ P.property.2
    by_contra hh
    exact hn (ite_eq_right hh))
  have eq : (fun P => ((2:ℂ)^n)⁻¹*(v P:ℂ)) = primeWeight n := by
    funext P
    by_cases h : Irreducible P.val <;> simp [v,primeWeight,h]
  have vp : (fun x => v (monicOf x)) = primeProfile n := by
    funext x
    by_cases hx : Irreducible (monicOf x).val <;> simp [primeProfile,v,hx]
  rw [eq,vp] at h
  simpa [norm_mul,leading_sign_norm] using congrArg norm h

theorem transform_rough {n k : ℕ} {M : F[X]} (hm : M.Monic) (kn : k≤n)
    (d : M.natDegree<cut n) (a : F[X]) (b : Digits k) (gamma : Digits n) (s : Population)
    (expansion : ∀ i : Fin n, gamma i=ratBit M a i.val+upperBit b i) :
    |Part53BoxParseval.transform (roughProfile s n) gamma| =
      ‖weightedMode (binaryPhase (AdjoinRoot.mk M a) b) (roughWeight s n)‖ := by
  let v : MonicDegK F n → ℝ := fun P => if Rough (cut n) P.val then profileSign s P.val else 0
  have h := transform_weightedMode hm kn a b gamma expansion v (fun P hn => by
    apply rough_finite_unit hm P.property.1 d
    by_contra hh
    exact hn (ite_eq_right hh))
  have eq : (fun P => ((2:ℂ)^n)⁻¹*(v P:ℂ)) = roughWeight s n := by
    funext P
    by_cases h : Rough (cut n) P.val <;> simp [v,roughWeight,h,profileSign_cast]
  have vp : (fun x => v (monicOf x)) = roughProfile s n := by
    funext x
    by_cases hx : Rough (cut n) (monicOf x).val <;> simp [roughProfile,v,hx]
  rw [eq,vp] at h
  simpa [norm_mul,leading_sign_norm] using congrArg norm h

open Part53RayEuler Part53RayPrime Part53RoughRayProducts SuperPolyChar2.Part32a

private theorem ray_norm {M : F[X]} (hm : M.Monic) {k : ℕ} (chi : Ray M k →* ℂ)
    (P : F[X]) (p : P.Monic) :
    ‖valueOnMonics (rayWeight M k chi) P‖≤1 := by
  unfold valueOnMonics
  rw [dite_eq_left p]
  exact norm_rayValue_le hm k chi P p

theorem prime_row_trivial {M : F[X]} (hm : M.Monic) {k d : ℕ} (d1 : 0<d)
    (chi : Ray M k →* ℂ) :
    ‖degreePrime (valueOnMonics (rayWeight M k chi)) d‖≤(2:ℝ)^d/(d:ℝ) := by
  have dc : (0:ℝ)<d := by exact_mod_cast d1
  have hc : (d:ℝ)*(Iq F d:ℝ)≤(qK F:ℝ)^d := by
    exact_mod_cast Iq_upper_bound (K:=F) d1
  have q : qK F=2 := by decide
  rw [q,Nat.cast_ofNat] at hc
  unfold degreePrime
  calc
    _ ≤ ∑ P ∈ monicIrredFinsetK F d, ‖valueOnMonics (rayWeight M k chi) P‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _P ∈ monicIrredFinsetK F d, (1:ℝ) := by
      apply sum_le_sum
      intro P hP
      exact ray_norm hm chi P (mem_monicIrredFinsetK.mp hP).1
    _ = (Iq F d:ℝ) := by simp [Iq]
    _ ≤ _ := (le_div_iff₀ dc).mpr (by linarith)

theorem prime_amplitude {M : F[X]} (hm : M.Monic) {k n : ℕ} (n1 : 0<n)
    (chi : Ray M k →* ℂ) :
    ‖weightedMode chi (primeWeight n)‖≤1/(n:ℝ) := by
  rw [weightedMode_prime_eq,norm_mul,norm_inv,norm_pow,Complex.norm_ofNat]
  have h := prime_row_trivial hm n1 chi
  unfold degreePrime at h
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  have H : (2:ℝ)^n≠0 := by positivity
  field_simp

private theorem n_le_binary_half (n : ℕ) : n≤2^(n-n/2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : 2≤n
    · have m := ih (n-2) (by omega)
      have e : n-n/2 = ((n-2)-(n-2)/2)+1 := by omega
      rw [e,pow_succ]
      by_cases hh : 4≤n
      · omega
      · interval_cases n <;> decide
    · interval_cases n <;> decide

theorem rough_amplitude {M : F[X]} (hm : M.Monic) {k n : ℕ} (n1 : 0<n)
    (s : Population) (chi : Ray M k →* ℂ) :
    ‖weightedMode chi (roughWeight s n)‖≤11/(n:ℝ) := by
  have z1 : 0<cut n := by unfold cut Part53RoughU3Constants.cut; omega
  have zn : cut n≤n := by unfold cut Part53RoughU3Constants.cut; omega
  have cap : n<3*cut n := Part53RoughU3Constants.cut_cap n
  let v := valueOnMonics (rayWeight M k chi)
  have h := actual_rough_bound z1 zn cap s v (valueOnMonics_mul _)
    (ray_norm hm chi) (show (0:ℝ)≤1 by norm_num) (show (0:ℝ)≤2 by norm_num)
    (fun d zd _ => by simpa only [one_mul] using prime_row_trivial hm (z1.trans_le zd) chi)
  let W := ∑ P ∈ roughMonics (K:=F) n (cut n), signWeight s P * v P
  have q : qK F=2 := by decide
  rw [q,Nat.cast_ofNat,one_mul] at h
  change ‖2*W‖ ≤ _ at h
  rw [norm_mul,Complex.norm_ofNat] at h
  have np : (0:ℝ)<n := by exact_mod_cast n1
  have nr : (1:ℝ)≤n := by exact_mod_cast n1
  have zp : (0:ℝ)<cut n := by exact_mod_cast z1
  have c3 : (n:ℝ)≤3*(cut n:ℝ) := by exact_mod_cast cap.le
  have r : 1/(cut n:ℝ)≤3/(n:ℝ) := (div_le_div_iff₀ zp np).mpr (by linarith)
  have pq : (0:ℝ)<2^n := by positivity
  have hs : (2:ℝ)^(n/2) ≤ (2:ℝ)^n/(n:ℝ) := by
    apply (le_div_iff₀ np).mpr
    have u : (n:ℝ)≤(2:ℝ)^(n-n/2) := by exact_mod_cast n_le_binary_half n
    have eq : n/2+(n-n/2)=n := by omega
    calc
      _ ≤ (2:ℝ)^(n/2)*(2:ℝ)^(n-n/2) := mul_le_mul_of_nonneg_left u (by positivity)
      _ = _ := by rw [←pow_add,eq]
  have hp : (n+1:ℝ)*(1/(cut n:ℝ))^2 ≤ 18/(n:ℝ) := by
    calc
      _ ≤ (2*(n:ℝ))*(3/(n:ℝ))^2 := by
        exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) r 2) (by positivity) (by positivity)
      _ = _ := by field_simp; ring
  rw [weightedMode_rough_eq,norm_mul,norm_inv,norm_pow,Complex.norm_ofNat,←div_eq_inv_mul]
  change ‖W‖/(2:ℝ)^n≤11/(n:ℝ)
  apply (div_le_iff₀ pq).mpr
  have hh := mul_le_mul_of_nonneg_right hp pq.le
  rw [show 18/(n:ℝ)*(2:ℝ)^n=18*((2:ℝ)^n/(n:ℝ)) by ring] at hh
  rw [show 11/(n:ℝ)*(2:ℝ)^n=11*((2:ℝ)^n/(n:ℝ)) by ring]
  have u0 : 0≤(2:ℝ)^n/(n:ℝ) := by positivity
  linarith only [h,hs,hh,u0]


structure Mode (n : ℕ) (gamma : Digits n) where
  k : ℕ
  M : F[X]
  monic : M.Monic
  a : F[X]
  b : Digits k
  expand : ∀ i : Fin n, gamma i=ratBit M a i.val+upperBit b i

namespace Mode
def principal {n : ℕ} {gamma : Digits n} (m : Mode n gamma) : ℝ :=
  ‖selectedCoefficient m.monic (1 : MulChar (Ray m.M m.k) ℂ) (AdjoinRoot.mk m.M m.a) m.b‖

def exception {n : ℕ} {gamma : Digits n} (m : Mode n gamma) (D : ℕ) :
    Option (MulChar (Ray m.M m.k) ℂ) :=
  if h : ∃ e : MulChar (Ray m.M m.k) ℂ, e≠1 ∧ ExceptionalRoot D e.toMonoidHom then
    some (Classical.choose h)
  else none

def exceptional {n : ℕ} {gamma : Digits n} (m : Mode n gamma) (D : ℕ) : ℝ :=
  (m.exception D).elim 0 (fun e => ‖selectedCoefficient m.monic e (AdjoinRoot.mk m.M m.a) m.b‖)

theorem exception_spec {n D : ℕ} {gamma : Digits n} (m : Mode n gamma)
    {e : MulChar (Ray m.M m.k) ℂ} (h : m.exception D=some e) :
    e≠1 ∧ ExceptionalRoot D e.toMonoidHom := by
  unfold exception at h
  split at h
  · rw [←Option.some.inj h]
    exact Classical.choose_spec ‹_›
  · simp at h

theorem principal_nonneg {n : ℕ} {gamma : Digits n} (m : Mode n gamma) :
    0 ≤ m.principal := norm_nonneg _

theorem exceptional_nonneg {n : ℕ} {gamma : Digits n} (m : Mode n gamma) (D : ℕ) :
    0 ≤ m.exceptional D := by unfold exceptional; cases m.exception D <;> simp
end Mode

theorem selected_mode_bound {n D : ℕ} {gamma : Digits n} (m : Mode n gamma)
    [Fintype (MulChar (Ray m.M m.k) ℂ)] (D1 : 1≤D) (n1 : 0<n) (kn : m.k≤n)
    (window : m.M.natDegree+m.k≤D) (dm : m.M.natDegree<cut n) (s : Population) :
    let cap := (11/(n:ℝ))*m.principal+(11/(n:ℝ))*m.exceptional D+windowError D n
    |Part53BoxParseval.transform (primeProfile n) gamma|≤cap ∧
    |Part53BoxParseval.transform (roughProfile s n) gamma|≤cap := by
  have dn : m.M.natDegree<n := by
    unfold cut Part53RoughU3Constants.cut at dm
    omega
  let U : ℝ := 11/(n:ℝ)
  have pcap (chi : MulChar (Ray m.M m.k) ℂ) :
      ‖weightedMode (fun g => chi g) (primeWeight n)‖≤U :=
    (prime_amplitude m.monic n1 chi.toMonoidHom).trans (by
      unfold U
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have rcap (chi : MulChar (Ray m.M m.k) ℂ) :
      ‖weightedMode (fun g => chi g) (roughWeight s n)‖≤U :=
    rough_amplitude m.monic n1 s chi.toMonoidHom
  by_cases ex : ∃ e : MulChar (Ray m.M m.k) ℂ, e≠1 ∧ ExceptionalRoot D e.toMonoidHom
  · let e := Classical.choose ex
    obtain ⟨en,he⟩ := Classical.choose_spec ex
    dsimp
    rw [transform_prime m.monic kn dn m.a m.b gamma m.expand,
      transform_rough m.monic kn dm m.a m.b gamma s m.expand]
    simpa only [Mode.principal,Mode.exceptional,Mode.exception,dite_eq_left ex,Option.elim_some] using
      u3_mode_with_exception m.monic D1 n1 window (AdjoinRoot.mk m.M m.a) m.b s e en he
        (pcap 1) (rcap 1) (pcap e) (rcap e)
  ·
    have notPrincipal (chi : MulChar (Ray m.M m.k) ℂ) (h : chi≠1) :
        ∃ g, chi.toMonoidHom g≠1 := by
      by_contra! z
      apply h
      apply MulChar.ext
      intro u
      exact (z u).trans (MulChar.one_apply u.isUnit).symm
    have small (chi : MulChar (Ray m.M m.k) ℂ) (h : chi≠1) : SmallRoots D chi.toMonoidHom := by
      rcases small_or_exceptional m.monic window chi.toMonoidHom (notPrincipal chi h) with hs|hb
      · exact hs
      · exact (ex ⟨chi,h,hb⟩).elim
    dsimp
    rw [transform_prime m.monic kn dn m.a m.b gamma m.expand,
      transform_rough m.monic kn dm m.a m.b gamma s m.expand]
    simpa only [Mode.principal,Mode.exceptional,Mode.exception,dite_eq_right ex,Option.elim_none,
      mul_zero,add_zero] using
      u3_mode_no_exception m.monic D1 n1 window (AdjoinRoot.mk m.M m.a) m.b s small (pcap 1) (rcap 1)



/-- The actual mixed slice for the true degree-n prime and strict-u=3
profiles. Finite Gauss budgets are the only remaining bounds on the
selected mixed cells; no ray-to-Walsh or atom-amplitude input remains. -/
theorem actual_mixed_variance_from_budgets (D w : ℕ → ℕ) (B : ℕ)
    (S : ∀ n : ℕ, Finset (Digits n)) (m : ∀ n (gamma : Digits n), Mode n gamma)
    (s : Population) (wl : Filter.Tendsto w Filter.atTop Filter.atTop)
    (dpos : ∀ᶠ n : ℕ in Filter.atTop, 1≤D n)
    (dsmall : ∀ᶠ n : ℕ in Filter.atTop, (D n:ℝ)≤Real.sqrt (n:ℝ))
    (logcap : ∀ᶠ n : ℕ in Filter.atTop, (2:ℝ)^(D n)≤(n:ℝ)^B)
    (dcut : ∀ᶠ n : ℕ in Filter.atTop, D n<cut n)
    (card : ∀ᶠ n : ℕ in Filter.atTop, ((S n).card:ℝ)≤((D n:ℝ)+1)^2*((2:ℝ)^(D n))^2)
    (size : ∀ᶠ n : ℕ in Filter.atTop, ∀ gamma∈S n,
      (m n gamma).M.natDegree+(m n gamma).k≤D n)
    (pCap : ∀ᶠ n : ℕ in Filter.atTop, (∑ i ∈ S n,((m n i).principal)^4)≤
      Part53PrincipalBand.principalWindow (w n) (D n))
    (eCap : ∀ᶠ n : ℕ in Filter.atTop, (∑ i ∈ S n,((m n i).exceptional (D n))^4)≤
      (4*144*144/(1-63/128):ℝ)*(63/64:ℝ)^(w n)) :
    Filter.Tendsto (fun n : ℕ => (n:ℝ)^4*mixedVariance (S n) (primeProfile n) (roughProfile s n))
      Filter.atTop (nhds 0) := by
  apply mixed_band_from_actual_budgets D w B S primeProfile (roughProfile s)
    (fun n i => (m n i).principal) (fun n i => (m n i).exceptional (D n))
    11 (by norm_num) wl dpos dsmall logcap card pCap eCap
  filter_upwards [dpos,dcut,size,Filter.eventually_ge_atTop (1:ℕ)] with n pos dc sz n1
  intro gamma h
  let j := m n gamma
  have ls : j.M.natDegree+j.k≤D n := sz gamma h
  have kn : j.k≤n := by
    unfold cut Part53RoughU3Constants.cut at dc
    omega
  let := Part46l4.residueFintype j.monic
  let : Fintype (Part53HayesActualMass.U j.k) :=
    Fintype.ofEquiv (Digits j.k) (Part53HayesCoordinates.fullBinaryDigits j.k).symm
  let : Fintype (MulChar (Ray j.M j.k) ℂ) := Fintype.ofFinite _
  refine ⟨j.principal_nonneg,j.exceptional_nonneg _,?_⟩
  exact selected_mode_bound j pos n1 kn ls (by omega) s

end
end SuperPolyChar2.Part53MixedActualAssembly
#print axioms SuperPolyChar2.Part53MixedActualAssembly.transform_prime
#print axioms SuperPolyChar2.Part53MixedActualAssembly.transform_rough
#print axioms SuperPolyChar2.Part53MixedActualAssembly.prime_amplitude
#print axioms SuperPolyChar2.Part53MixedActualAssembly.rough_amplitude
#print axioms SuperPolyChar2.Part53MixedActualAssembly.selected_mode_bound
#print axioms SuperPolyChar2.Part53MixedActualAssembly.actual_mixed_variance_from_budgets

