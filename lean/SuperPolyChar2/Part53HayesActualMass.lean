import SuperPolyChar2.Part53HayesCoordinates
import SuperPolyChar2.Part53HayesBinary

/-! # Actual normalized binary Hayes infinity coefficients -/
namespace SuperPolyChar2.Part53HayesActualMass
open Polynomial Finset Char2Chowla.Part27a1
open Part53HayesUnits Part53HayesCoset Part53HayesPhase Part53HayesCoordinates
open Part53HayesExpansion Part53HayesSurvivors Part53HayesBinary
open scoped Classical
noncomputable section

abbrev F := ZMod 2
abbrev U (k : ℕ) := oneUnits (K:=F) k

local instance fUnits (k : ℕ) : Fintype (U k) :=
  Fintype.ofEquiv (Digits k) (fullBinaryDigits k).symm

local instance tailFin (d : ℕ) : Fintype (degreeLT F d) := fintypeDegreeLTK F d

def sign (x : F) : ℂ := (Char2Chowla.Part1.signZ2 x : ℤ)

theorem sign_add (x y : F) : sign (x+y)=sign x*sign y := by
  simp only [sign,Char2Chowla.Part1.signZ2_add,Int.cast_mul]

theorem sign_zero : sign 0=1 := by simp [sign,Char2Chowla.Part1.signZ2_zero]

theorem sign_nontrivial : ∃ x,sign x≠sign 0 := by
  refine ⟨1,?_⟩
  norm_num [sign,Char2Chowla.Part1.signZ2_zero,Char2Chowla.Part1.signZ2_one]

theorem sign_norm (x : F) : ‖sign x‖=1 := by
  have e : ∀ x : F, x=0 ∨ x=1 := by decide
  rcases e x with h|h
  · rw [h,sign_zero,norm_one]
  · rw [h]
    have e1 : sign 1 = -1 := by simp [sign,Char2Chowla.Part1.signZ2_one]
    rw [e1,norm_neg,norm_one]

theorem chi_norm {k : ℕ} (chi : U k →* ℂ) (x : U k) : ‖chi x‖=1 := by
  have e : (chi x)^(Fintype.card (U k))=1 := by
    rw [←map_pow,pow_card_eq_one,map_one]
  exact Complex.norm_eq_one_of_pow_eq_one e Fintype.card_ne_zero

def coeff {k : ℕ} (chi : U k →* ℂ) (beta : ℕ→F) : ℂ :=
  (∑ u,phase sign beta u*chi u)/(Fintype.card (U k):ℂ)

private def highSum {k b : ℕ} (b0 : 0<b) (chi : U k →* ℂ)
    (beta : ℕ→F) (P : F[X]) : ℂ :=
  ∑ u : degreeLT F (k-b+1),summand b0 sign chi beta P u

private theorem highSum_zero {k b : ℕ} (b0 : 0<b) (bk : b≤k) (hb : k+1≤b+b)
    (chi : U k →* ℂ) (primitive : chi (highUnit k b b0 (X^(k-b)))≠1)
    (beta : ℕ→F) (inactive : beta k=0) (P : F[X]) :
    highSum b0 chi beta P=0 := by
  by_contra n
  let v : degreeLT F (k-b+1) := ⟨X^(k-b),mem_degreeLT.mpr (by
    rw [degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))⟩
  have e := survivor_character b0 hb sign sign_add chi beta P n v
  have E : P*X^b*v.val=P*X^k := by
    change P*X^b*X^(k-b)=P*X^k
    rw [mul_assoc,←pow_add,show b+(k-b)=k by omega]
  have Z : linearDigits k beta (P*X^k)=0 := by
    have H := Part53HayesTriangular.pure_high_digit P beta (show 0≤k by omega)
    simpa [inactive] using H
  exact primitive (by simpa only [summand,E,Z,sign_zero,one_mul,v] using e)

set_option maxHeartbeats 650000 in
private theorem normalized_expansion {k b : ℕ} (b0 : 0<b) (bk : b≤k)
    (chi : U k →* ℂ) (beta : ℕ→F) :
    let d := k-b+1
    let rep := (lowDigits b0).symm
    coeff chi beta =
      (∑ x : Fin (b-1)→F,
        (sign (linearDigits k beta (rep x).val) * chi (ofPoly k (rep x).val (rep x).property.2)) *
        (highSum b0 chi beta (rep x).val / (Fintype.card (degreeLT F d):ℂ))) /
        (Fintype.card (Fin (b-1)→F):ℂ) := by
  classical
  intro d rep
  let : Fintype (Low F b) := Fintype.ofEquiv (Fin (b-1)→F) rep
  let : Fintype (High F b k) := Fintype.ofEquiv (degreeLT F d) (highDegree bk).symm
  let t (P : Low F b) := sign (linearDigits k beta P.val)*chi (ofPoly k P.val P.property.2)
  have CH : Fintype.card (U k)=Fintype.card (Fin (b-1)→F)*Fintype.card (degreeLT F d) := by
    have Q := Fintype.card_congr ((low_high_equiv (K:=F) b0 bk).symm.trans
      (Equiv.prodCongr (lowDigits b0) (highDegree bk)))
    rwa [Fintype.card_prod] at Q
  have high (P : Low F b) :
      (∑ u : High F b k, sign (linearDigits k beta (P.val*X^b*u.val)) *
        chi (highUnit k b b0 u.val))=highSum b0 chi beta P.val := by
    unfold highSum
    exact Fintype.sum_equiv (highDegree bk) _ _ (fun _ => rfl)
  let l : ℂ := Fintype.card (Fin (b-1)→F)
  let h : ℂ := Fintype.card (degreeLT F d)
  let a (P : Low F b) : ℂ := t P*(highSum b0 chi beta P.val/h)
  have E : (∑ P : Low F b,a P) = ∑ x : Fin (b-1)→F,a (rep x) :=
    (Fintype.sum_equiv rep (fun x => a (rep x)) a (fun _ => rfl)).symm
  have ex := exact_expansion (K:=F) (k:=k) b0 bk sign sign_add chi beta
  simp_rw [high] at ex
  change (∑ u : U k,phase sign beta u*chi u) /(Fintype.card (U k):ℂ) =
    (∑ x : Fin (b-1)→F,a (rep x))/l
  rw [ex,CH,Nat.cast_mul]
  change (∑ P : Low F b,t P*highSum b0 chi beta P.val)/(l*h)=_
  calc
    _ = (∑ P : Low F b,a P)/l := by
      rw [show l*h=h*l by ring,div_mul_eq_div_div]
      congr 1
      rw [Finset.sum_div]
      exact sum_congr rfl fun P _ => mul_div_assoc _ _ _
    _ = _ := congrArg (fun z : ℂ => z/l) E

/-- Normalized coefficients of an actual character which is nontrivial
on the last digit: the low frequencies vanish, and the surviving
frequencies have saving 2^(-(k-b)). -/
theorem actual_pointwise {k b : ℕ} (b0 : 0<b) (bk : b≤k) (hb : k+1≤b+b)
    (chi : U k →* ℂ) (primitive : chi (highUnit k b b0 (X^(k-b)))≠1)
    (beta : ℕ→F) : ‖coeff chi beta‖≤((2:ℝ)⁻¹)^(k-b) := by
  classical
  let d := k-b+1
  let rep := (lowDigits b0).symm
  let a (x : Fin (b-1)→F) : ℂ :=
    (sign (linearDigits k beta (rep x).val) * chi (ofPoly k (rep x).val (rep x).property.2)) *
      (highSum b0 chi beta (rep x).val / (Fintype.card (degreeLT F d):ℂ))
  have exp : coeff chi beta=(∑ x,a x)/(Fintype.card (Fin (b-1)→F):ℂ) :=
    normalized_expansion b0 bk chi beta
  by_cases top : beta k=0
  · have zero (x) : a x=0 := by
      simp only [a,highSum_zero b0 bk hb chi primitive beta top,zero_div,mul_zero]
    rw [exp]
    simp [zero]
  · let S := (univ : Finset (Fin (b-1)→F)).filter fun x => highSum b0 chi beta (rep x).val≠0
    have vanish (x) (hx : x∉S) : a x=0 := by
      have z : highSum b0 chi beta (rep x).val=0 := by simpa [S] using hx
      simp [a,z]
    have unit (x) (_ : x∈S) : ‖a x‖≤1 := by
      simp only [a,norm_mul,sign_norm,chi_norm,mul_one,one_mul,norm_div,Complex.norm_natCast]
      have dp : (0:ℝ)<(Fintype.card (degreeLT F d):ℝ) := by exact_mod_cast Fintype.card_pos
      apply (div_le_iff₀ dp).mpr
      rw [one_mul]
      unfold highSum
      apply (norm_sum_le _ _).trans
      simp [summand,sign_norm,chi_norm,d]
    have md (x : Fin (b-1)→F) (i : Fin (b-1)) : (rep x).val.coeff (i.val+1)=x i := by
      rw [←lowDigits_coeff b0 (rep x) i]
      exact congrFun ((lowDigits b0).apply_symm_apply x) i
    have same (x) (hx : x∈S) (y) (hy : y∈S) (i : Fin (b-1)) (hi : i.val<k-b) :
        x i=y i := by
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      have eq := survivor_prefix b0 bk hb sign sign_add sign_nontrivial chi beta top
        (rep x).val (rep y).val hx' hy' (i.val+1) (by omega)
      simpa only [md] using eq
    have cap := Part53HayesMass.prefix_card (K:=F) (show k-b≤b-1 by omega) S same
    rw [exp]
    apply (Part53HayesMass.cosine_bound S a vanish unit).trans
    have Q : (S.card:ℝ)≤(2:ℝ)^((b-1)-(k-b)) := by
      rw [ZMod.card] at cap
      exact_mod_cast cap
    have C : (Fintype.card (Fin (b-1)→F):ℝ)=(2:ℝ)^(b-1) := by simp
    rw [C]
    apply (div_le_div_of_nonneg_right Q (by positivity)).trans_eq
    rw [inv_pow,show (2:ℝ)^(b-1)=(2:ℝ)^((b-1)-(k-b))*(2:ℝ)^(k-b) by
      rw [←pow_add,Nat.sub_add_cancel (by omega)]]
    field_simp

/-- Extend the k frequency digits to polynomial indices 1 through k. -/
def digitWeight {k : ℕ} (a : Digits k) (i : ℕ) : F :=
  if h : i≠0 ∧ i≤k then a ⟨i-1,by omega⟩ else 0

private theorem phase_digits {k : ℕ} (a : Digits k) (u : U k) :
    phase sign (digitWeight a) u=(walsh a (fullBinaryDigits k u):ℂ) := by
  let P := (fullLow (K:=F) (k:=k)).symm u
  have e : ofPoly k P.val P.property.2=u := (fullLow (K:=F) (k:=k)).apply_symm_apply u
  have hd (i : Fin k) : fullBinaryDigits k u i=P.val.coeff (i.val+1) := by
    change ((Equiv.cast (by simp) (lowDigits (Nat.succ_pos k) P) : Digits k) i) = _
    exact lowDigits_coeff (Nat.succ_pos k) P ⟨i.val,by have := i.isLt; omega⟩
  conv_lhs => rw [←e,phase_ofPoly]
  have L : linearDigits k (digitWeight a) P.val=pairing a (fullBinaryDigits k u) := by
    unfold linearDigits pairing
    rw [sum_range_succ']
    have z : digitWeight a 0=0 := by simp [digitWeight]
    rw [z,zero_mul,add_zero]
    rw [←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    rw [hd]
    have h : i.val+1≠0 ∧ i.val+1≤k := by have := i.isLt; omega
    unfold digitWeight
    rw [dite_eq_left h]
    rfl
  rw [L]
  unfold sign walsh
  push_cast
  rfl

theorem coeff_is_digit_transform {k : ℕ} (chi : U k →* ℂ) (a : Digits k) :
    coeff chi (digitWeight a) = normalized (fun x => chi ((fullBinaryDigits k).symm x)) a := by
  unfold coeff normalized
  have nc : Fintype.card (U k)=Fintype.card (Digits k) := Fintype.card_congr (fullBinaryDigits k)
  rw [nc]
  congr 1
  apply Fintype.sum_equiv (fullBinaryDigits k)
  intro u
  change phase sign (digitWeight a) u * chi u =
    chi ((fullBinaryDigits k).symm (fullBinaryDigits k u)) * (walsh a (fullBinaryDigits k u):ℂ)
  rw [(fullBinaryDigits k).symm_apply_apply,phase_digits,mul_comm]

/-- Actual binary infinity fourth mass, with the only hypothesis being
nontriviality on the last digit of the given 1-unit character. -/
theorem actual_fourth {k : ℕ} (hk : 0<k) (chi : U k →* ℂ)
    (primitive : let b := (k+2)/2
      chi (highUnit k b (by omega) (X^(k-b)))≠1) :
    (∑ a : Digits k,‖coeff chi (digitWeight a)‖^4)≤((2:ℝ)⁻¹)^(2*((k-1)/2)) := by
  let b := (k+2)/2
  have b0 : 0<b := by dsimp [b]; omega
  have bk : b≤k := by dsimp [b]; omega
  have hb : k+1≤b+b := by dsimp [b]; omega
  have e : k-b=(k-1)/2 := by dsimp [b]; omega
  simp_rw [coeff_is_digit_transform]
  rw [←e,mul_comm 2 (k-b),pow_mul]
  apply fourth_of_sup _ (fun x => chi_norm chi _)
  intro a
  rw [←coeff_is_digit_transform]
  exact actual_pointwise b0 bk hb chi primitive (digitWeight a)

def lastDigit (k : ℕ) (hk : 0<k) : U k :=
  ofPoly k (1+X^k) (by rw [coeff_add,coeff_X_pow,ite_eq_right hk.ne]; simp)

theorem highUnit_last {k b : ℕ} (b0 : 0<b) (bk : b≤k) :
    highUnit k b b0 (X^(k-b))=lastDigit k (b0.trans_le bk) := by
  apply Subtype.ext
  apply Units.ext
  change (((highUnit k b b0 (X^(k-b):F[X])).val : (Trunc F k)ˣ):Trunc F k)=
    (((lastDigit k (b0.trans_le bk)).val : (Trunc F k)ˣ):Trunc F k)
  simp only [highUnit,lastDigit,ofPoly_coe,←pow_add,Nat.add_sub_cancel' bk]

/-- No conditional Fourier-model input: only the primitive last-digit
condition on the actual character of the truncated 1-unit group. -/
theorem binary_primitive_fourth {k : ℕ} (hk : 0<k) (chi : U k →* ℂ)
    (primitive : chi (lastDigit k hk)≠1) :
    (∑ a : Digits k,‖coeff chi (digitWeight a)‖^4)≤((2:ℝ)⁻¹)^(2*((k-1)/2)) := by
  apply actual_fourth hk chi
  dsimp only
  rw [highUnit_last (bk:=by omega)]
  exact primitive


/-- At a nonzero coefficient the last-digit value of the actual Hayes
character is exactly the binary additive sign of the last digit. -/
theorem last_digit_selection {k : ℕ} (hk : 0<k) (chi : U k →* ℂ)
    (beta : ℕ→F) (nonzero : coeff chi beta ≠ 0) :
    chi (lastDigit k hk) = sign (beta k) := by
  let b := (k+2)/2
  have b0 : 0<b := by dsimp [b]; omega
  have bk : b≤k := by dsimp [b]; omega
  have hb : k+1≤b+b := by dsimp [b]; omega
  let rep := (lowDigits b0).symm
  have H : ∃ x, highSum b0 chi beta (rep x).val ≠ 0 := by
    by_contra! no
    apply nonzero
    rw [normalized_expansion b0 bk chi beta]
    simp only [show ∀ x, highSum b0 chi beta ((lowDigits b0).symm x).val=0 from no,
      zero_div,mul_zero,sum_const_zero]
  obtain ⟨x,non⟩ := H
  let P := rep x
  let v : degreeLT F (k-b+1) := ⟨X^(k-b),mem_degreeLT.mpr (by
    rw [degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))⟩
  have e := survivor_character b0 hb sign sign_add chi beta P.val non v
  have eq : P.val*X^b*v.val=P.val*X^k := by
    change P.val*X^b*X^(k-b)=P.val*X^k
    rw [mul_assoc,←pow_add,Nat.add_sub_cancel' bk]
  have D : linearDigits k beta (P.val*X^k)=beta k := by
    have h := Part53HayesTriangular.pure_high_digit P.val beta (show 0≤k by omega)
    simpa [P.property.2] using h
  have R : sign (beta k) * chi (lastDigit k hk) = 1 := by
    simpa only [summand,eq,D,v,highUnit_last b0 bk] using e
  have S : sign (beta k)*sign (beta k)=1 := by
    rw [←sign_add, show beta k + beta k = 0 from CharTwo.add_self_eq_zero _,sign_zero]
  linear_combination sign (beta k)*R - chi (lastDigit k hk)*S


end
end SuperPolyChar2.Part53HayesActualMass
#print axioms SuperPolyChar2.Part53HayesActualMass.actual_pointwise
#print axioms SuperPolyChar2.Part53HayesActualMass.actual_fourth
#print axioms SuperPolyChar2.Part53HayesActualMass.binary_primitive_fourth
