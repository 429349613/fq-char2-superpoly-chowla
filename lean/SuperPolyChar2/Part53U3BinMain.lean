import SuperPolyChar2.Part53RoughU3Constants
import SuperPolyChar2.Part53AbsoluteRayBins
import SuperPolyChar2.Part53ArithmeticBoxes
import SuperPolyChar2.Part53HayesCoordinates

/-! # Actual fixed-box principal limits at the strict one-third cutoff -/
namespace SuperPolyChar2.Part53U3BinMain
open Finset Filter Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part53FixedRoughBinPrime Part53RoughU3Constants Part53RaySeries Part53RayPolynomial
open scoped Classical Topology
noncomputable section

private theorem divAtTop (k : ℕ) (hp : 0<k) :
    Tendsto (fun n : ℕ => n/k) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [eventually_ge_atTop (k*a)] with n hn
  exact (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using hn)

private theorem linearCutDecay {C b : ℝ}
    (C0 : 0≤C) (b0 : 0≤b) (b1 : b<1) :
    Tendsto (fun n : ℕ => (C+(n:ℝ))*b^(cut n)) atTop (𝓝 0) := by
  have lin : Tendsto (fun j : ℕ => (j:ℝ)*b^j) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1 b0 b1
  have geo := tendsto_pow_atTop_nhds_zero_of_lt_one b0 b1
  have M : Tendsto (fun n : ℕ => (3*((n/3:ℕ):ℝ)+(C+2))*b^(n/3)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_add,mul_zero,add_mul,mul_assoc] using
      (((lin.const_mul 3).add (geo.const_mul (C+2))).comp (divAtTop 3 (by decide)))
  apply squeeze_zero' (Eventually.of_forall fun _=>by positivity) ?_ M
  apply Eventually.of_forall
  intro n
  have N : (n:ℝ) ≤ 3*((n/3:ℕ):ℝ)+2 := by exact_mod_cast (show n≤3*(n/3)+2 by omega)
  apply mul_le_mul (by linarith only [N])
    (pow_le_pow_of_le_one b0 b1.le (by unfold cut;omega)) (by positivity) (by positivity)

/-- The normalized square-diagonal envelope tends to zero, independent
of the actual fixed box or its ray class. -/
theorem square_envelope_zero {q : ℝ} (q1 : 1<q) :
    Tendsto (fun n : ℕ => (n:ℝ)*q^(n/2)/q^n) atTop (𝓝 0) := by
  have qp := zero_lt_one.trans q1
  let b := q⁻¹
  have b0 : 0≤b := inv_nonneg.mpr qp.le
  have b1 : b<1 := inv_lt_one_of_one_lt₀ q1
  have base : Tendsto (fun n : ℕ => (n:ℝ)*b^n) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1 b0 b1
  have geo := tendsto_pow_atTop_nhds_zero_of_lt_one b0 b1
  have major : Tendsto (fun n : ℕ => (2*((n/2:ℕ):ℝ)+1)*b^(n/2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,zero_add,add_mul,one_mul,mul_assoc] using
      (((base.const_mul 2).add geo).comp (divAtTop 2 (by decide)))
  apply squeeze_zero' (Eventually.of_forall fun _=>by positivity) ?_ major
  apply Eventually.of_forall
  intro n
  have e : q^(n/2)/q^n = b^(n-n/2) := by
    conv_lhs => rhs; rw [show n=(n/2)+(n-n/2) by omega,pow_add]
    rw [div_mul_eq_div_div,div_self (pow_ne_zero _ qp.ne'),one_div]
    exact (inv_pow q _).symm
  rw [mul_div_assoc,e]
  exact mul_le_mul (by exact_mod_cast (show n≤2*(n/2)+1 by omega))
    (pow_le_pow_of_le_one b0 b1.le (by omega)) (by positivity) (by positivity)

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def classMass {M : K[X]} {k : ℕ} (g : Ray M k) (s : Population) (n : ℕ) : ℝ :=
  (∑ F∈roughMonics (K:=K) n (cut n), signWeight s F * rayClass g F).re

omit [CharP K 2] in
private theorem total_re (s : Population) (n : ℕ) :
    (∑ F∈roughMonics (K:=K) n (cut n), signWeight s F).re = total K s n := by
  simp [total,Complex.re_sum]

/-- After scaling by n/q^n, the actual fixed-ray class error tends to
zero. This uses the finite-ray spectral bound on actual rough sums. -/
theorem class_error_zero {M : K[X]} (hm : M.Monic) {k : ℕ}
    [Fintype (Ray M k)] [Fintype (MulChar (Ray M k) ℂ)]
    (g : Ray M k) (s : Population) :
    Tendsto (fun n : ℕ => (n:ℝ)/(qK K:ℝ)^n *
      (classMass g s n - total K s n/(Fintype.card (Ray M k):ℝ))) atTop (𝓝 0) := by
  obtain ⟨b,hb,hbnd⟩ := fixed_rough_class_bound hm (k:=k)
  let q : ℝ := qK K
  have q1 : 1<q := by
    have hh : 2≤q := by dsimp [q]; exact_mod_cast two_le_qK (K:=K)
    linarith
  have qp := zero_lt_one.trans q1
  let R : ℝ := Fintype.card (Ray M k)
  have Rp : 0<R := by dsimp [R]; exact_mod_cast Fintype.card_pos
  let T := (univ : Finset (MulChar (Ray M k) ℂ)).erase 1
  let δ (chi : MulChar (Ray M k) ℂ) (n : ℕ) :=
    (((rayPolynomial M k chi.toMonoidHom).natDegree:ℝ)+(n:ℝ))*(b chi)^(cut n)
  let U (chi : MulChar (Ray M k) ℂ) (n : ℕ) :=
    2*δ chi n+12*(δ chi n)^2+(n:ℝ)*q^(n/2)/q^n
  have limδ (chi : MulChar (Ray M k) ℂ) : Tendsto (δ chi) atTop (𝓝 0) :=
    linearCutDecay (Nat.cast_nonneg _) (hb chi).1 (hb chi).2
  have limU (chi : MulChar (Ray M k) ℂ) : Tendsto (U chi) atTop (𝓝 0) := by
    dsimp [U]
    simpa using (((limδ chi).const_mul 2).add ((limδ chi).pow 2 |>.const_mul 12)).add
      (square_envelope_zero q1)
  have limSum : Tendsto (fun n : ℕ => ∑ chi∈T,U chi n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum T (fun chi _=>limU chi)
  have lim := limSum.div_const R
  apply tendsto_zero_iff_norm_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_
    (by simpa only [zero_div] using lim)
  have large : ∀ᶠ n in atTop,M.natDegree<cut n := cut_tendsto.eventually_ge_atTop (M.natDegree+1)
  filter_upwards [eventually_ge_atTop (4:ℕ),large] with n hn m
  have z0 : 0<cut n := by unfold cut;omega
  have zn : cut n≤n := by unfold cut; omega
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have zR : 0<(cut n:ℝ) := by exact_mod_cast z0
  have cap := cut_cap n
  have N : (n:ℝ)≤3*(cut n:ℝ) := by exact_mod_cast cap.le
  have N' : (n:ℝ)+1≤4*(cut n:ℝ) := by
    have z1 : 1≤(cut n:ℝ) := by exact_mod_cast z0
    linarith
  have prodN : (n:ℝ)*((n:ℝ)+1)≤12*(cut n:ℝ)^2 := by
    nlinarith only [mul_le_mul N N' (by positivity : 0≤(n:ℝ)+1) (by positivity : 0≤3*(cut n:ℝ))]
  let A : ℂ := (∑ F∈roughMonics (K:=K) n (cut n), signWeight s F*rayClass g F)
  let B : ℂ := (∑ F∈roughMonics (K:=K) n (cut n), signWeight s F)
  have re : (2*(A-B/(Fintype.card (Ray M k):ℂ))).re =
      2*(classMass g s n-total K s n/R) := by
    change _ = 2*(A.re-total K s n/R)
    rw [←total_re s n]
    rw [show (Fintype.card (Ray M k):ℂ)=(R:ℂ) by simp [R]]
    simp [B,Complex.div_ofReal_re,Complex.mul_re]
  have bound : ‖2*(A-B/(Fintype.card (Ray M k):ℂ))‖ ≤
      (∑ chi∈T,(2*(δ chi n*q^n/(n:ℝ)) +
        (n+1:ℝ)*(δ chi n/(cut n:ℝ))^2*q^n+q^(n/2)))/R :=
    hbnd n (cut n) z0 zn cap m s g
  have small : ‖classMass g s n-total K s n/R‖ ≤
      (∑ chi∈T,(2*(δ chi n*q^n/(n:ℝ)) +
        (n+1:ℝ)*(δ chi n/(cut n:ℝ))^2*q^n+q^(n/2)))/R := by
    have E := (Complex.abs_re_le_norm (2*(A-B/(Fintype.card (Ray M k):ℂ)))).trans bound
    rw [re, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at E
    rw [Real.norm_eq_abs]
    linarith [abs_nonneg (classMass g s n-total K s n/R)]
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (div_pos hnR (pow_pos qp n))]
  apply (mul_le_mul_of_nonneg_left small (by positivity)).trans
  rw [←mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ Rp.le
  apply sum_le_sum
  intro chi _
  change (n:ℝ)/q^n * _ ≤ U chi n
  unfold U
  have hc : (n:ℝ)*((n:ℝ)+1)*(δ chi n)^2/(cut n:ℝ)^2≤12*(δ chi n)^2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right prodN (sq_nonneg (δ chi n))]
  have E : (n:ℝ)/q^n * (2*(δ chi n*q^n/(n:ℝ)) +
        (n+1:ℝ)*(δ chi n/(cut n:ℝ))^2*q^n+q^(n/2)) =
      2*δ chi n+(n:ℝ)*((n:ℝ)+1)*(δ chi n)^2/(cut n:ℝ)^2 +
        (n:ℝ)*q^(n/2)/q^n := by
    field_simp
  rw [E]
  linarith only [hc]

/-- The actual fixed-ray-bin main term uses one copy of the pooled
constant per unit ray class. -/
theorem fixed_class_limit {M : K[X]} (hm : M.Monic) {k : ℕ}
    [Fintype (Ray M k)] [Fintype (MulChar (Ray M k) ℂ)]
    (g : Ray M k) (s : Population) :
    Tendsto (fun n : ℕ => (n:ℝ)*classMass g s n/(qK K:ℝ)^n) atTop
      (𝓝 ((psgn s+Real.log 2)/(Fintype.card (Ray M k):ℝ))) := by
  have E := class_error_zero hm g s
  have P := (pooled_limit K s).div_const (Fintype.card (Ray M k):ℝ)
  apply (show Tendsto _ atTop (𝓝 ((psgn s+Real.log 2)/(Fintype.card (Ray M k):ℝ))) by
    simpa only [zero_add] using E.add P).congr
  intro n
  ring

section Binary
open Part53ArithmeticBoxes Part53HayesBinary Part53HayesUnits Part53HayesCoordinates
open Part53HayesCoset

/-- The Hayes infinity label is exactly the top arithmetic digits of the
same monic polynomial, not merely a bijective recoding of the classes. -/
theorem reverse_top {n k : ℕ} (kn : k≤n) (P : MonicDegK B n) :
    fullBinaryDigits k (reverseUnit k P.property.1) =
      (fun j : Fin k=>P.val.coeff (n-1-j.val)) := by
  let u := reverseUnit k P.property.1
  let Q := (fullLow (K:=B) (k:=k)).symm u
  have e : ofPoly k Q.val Q.property.2=u := (fullLow (K:=B) (k:=k)).apply_symm_apply u
  have E : AdjoinRoot.mk (powerMod (K:=B) k) Q.val =
      AdjoinRoot.mk (powerMod (K:=B) k) P.val.reverse := by
    rw [←reverseUnit_coe k P.property.1, ←show u=reverseUnit k P.property.1 by rfl,←e]
    exact (ofPoly_coe k Q.val Q.property.2).symm
  funext j
  have hd : fullBinaryDigits k u j=Q.val.coeff (j.val+1) := by
    change ((Equiv.cast (by simp) (lowDigits (Nat.succ_pos k) Q) : Digits k) j) = _
    exact lowDigits_coeff (Nat.succ_pos k) Q ⟨j.val,by have := j.isLt;omega⟩
  rw [hd,Part53HayesPhase.coeff_eq_of_trunc E (by have := j.isLt;omega)]
  rw [coeff_reverse,P.property.2,revAt_le (by have := j.isLt; omega : j.val+1≤n)]
  congr 1
  omega

/-- Genuine arithmetic-box cut on the absolute residue and top digits
of the polynomial. The definition is total in n (for n>=k this is
exactly ArithmeticBoxes.absoluteBox). -/
def arithmeticPoint (M : B[X]) (k n : ℕ) (P : B[X]) : AdjoinRoot M × Digits k :=
  (AdjoinRoot.mk M P, fun j => P.coeff (n-1-j.val))

def arithmeticMass {M : B[X]} {k : ℕ} (a : AdjoinRoot M × Digits k)
    (s : Population) (n : ℕ) : ℝ :=
  (∑ F∈roughMonics (K:=B) n (cut n), signWeight s F *
    (if arithmeticPoint M k n F=a then 1 else 0)).re

private theorem rough_monic_deg {n z : ℕ} {F : B[X]}
    (h : F∈roughMonics (K:=B) n z) : F.Monic ∧ F.natDegree=n := by
  have H : F∈(Part53FixedRoughBinPrime.monics (K:=B) n) := (mem_filter.mp h).1
  simp only [Part53FixedRoughBinPrime.monics,mem_image,mem_univ,true_and,Subtype.exists] at H
  obtain ⟨P,pm,rfl⟩ := H
  exact pm

/-- Arithmetic top/residue bin masses, with zeros on nonunit classes. -/
theorem arithmetic_class_limit {M : B[X]} (hm : M.Monic) {k : ℕ}
    [Fintype (Ray M k)] [Fintype (MulChar (Ray M k) ℂ)]
    (a : AdjoinRoot M × Digits k) (s : Population) :
    Tendsto (fun n : ℕ=> (n:ℝ)*arithmeticMass a s n/(2:ℝ)^n) atTop
      (𝓝 (if IsUnit a.1 then (psgn s+Real.log 2)/(Fintype.card (Ray M k):ℝ) else 0)) := by
  have q : (qK B:ℝ)=2 := by exact_mod_cast (show qK B=2 by decide)
  have large : ∀ᶠ n in atTop,M.natDegree<cut n := cut_tendsto.eventually_ge_atTop (M.natDegree+1)
  by_cases u : IsUnit a.1
  · let g : Ray M k := (u.unit,(fullBinaryDigits k).symm a.2)
    rw [ite_eq_left u,←q]
    apply (fixed_class_limit hm g s).congr'
    filter_upwards [eventually_ge_atTop k] with n kn
    congr 2
    unfold arithmeticMass classMass
    congr 1
    apply sum_congr rfl
    intro F hF
    obtain ⟨fm,fd⟩ := rough_monic_deg hF
    let P : MonicDegK B n := ⟨F,fm,fd⟩
    have top := reverse_top kn P
    unfold rayClass
    rw [dite_eq_left fm]
    by_cases h : IsUnit (AdjoinRoot.mk M F)
    · have eq : point M k F.natDegree ⟨F,fm,rfl⟩=some g ↔ arithmeticPoint M k n F=a := by
        simp only [point,dite_eq_left h,Option.some.injEq]
        constructor
        · intro e
          have r := congrArg (fun b : Ray M k => (b.1:AdjoinRoot M)) e
          have d := congrArg (fun b : Ray M k=>fullBinaryDigits k b.2) e
          change (h.unit:AdjoinRoot M)=(u.unit:AdjoinRoot M) at r
          rw [h.unit_spec,u.unit_spec] at r
          change fullBinaryDigits k (reverseUnit k fm)=fullBinaryDigits k
            ((fullBinaryDigits k).symm a.2) at d
          rw [(fullBinaryDigits k).apply_symm_apply] at d
          have s := top.symm.trans d
          exact Prod.ext r s
        · intro e
          apply Prod.ext
          · apply Units.ext
            exact h.unit_spec.trans ((congrArg Prod.fst e).trans u.unit_spec.symm)
          · apply (fullBinaryDigits k).injective
            rw [(fullBinaryDigits k).apply_symm_apply]
            exact top.trans (congrArg Prod.snd e)
      simp [eq]
    · have h' : arithmeticPoint M k n F≠a := by
        intro e
        have r : AdjoinRoot.mk M F=a.1 := congrArg Prod.fst e
        exact h (r.symm ▸ u)
      simp [point,h,h']
  · rw [ite_eq_right u]
    apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
    filter_upwards [eventually_ge_atTop (4:ℕ),large] with n hn small
    have zn : cut n≤n := by unfold cut;omega
    have z0 : 0<n := by omega
    have zero : arithmeticMass a s n=0 := by
      unfold arithmeticMass
      have eq : (∑ F∈roughMonics (K:=B) n (cut n), signWeight s F *
          (if arithmeticPoint M k n F=a then 1 else 0))=0 := by
        apply sum_eq_zero
        intro F hF
        have hc := unit_on_rough hm z0 zn (cut_cap n) small hF
        have r := (Part46l4.unit_mk_iff M F).2 hc
        have d : arithmeticPoint M k n F≠a := fun e=>u ((congrArg Prod.fst e) ▸ r)
        simp [d]
      rw [eq,Complex.zero_re]
    simp [zero]

def arithmeticPrime {M : B[X]} {k : ℕ} (a : AdjoinRoot M × Digits k) (n : ℕ) : ℝ :=
  ∑ F∈monicIrredFinsetK B n, if arithmeticPoint M k n F=a then 1 else 0

def arithmeticSquare {M : B[X]} {k : ℕ} (a : AdjoinRoot M × Digits k) (n : ℕ) : ℝ :=
  ∑ F∈diag B n, if arithmeticPoint M k n F=a then 1 else 0

/-- Square count in every actual arithmetic bin is uniformly negligible. -/
theorem arithmetic_square_limit {M : B[X]} {k : ℕ} (a : AdjoinRoot M × Digits k) :
    Tendsto (fun n : ℕ => (n:ℝ)*arithmeticSquare a n/(2:ℝ)^n) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun n=>by
    unfold arithmeticSquare
    positivity) ?_ (square_envelope_zero (by norm_num : (1:ℝ)<2))
  apply Eventually.of_forall
  intro n
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _F∈diag B n,(1:ℝ) := sum_le_sum (fun _ _=>by split <;> norm_num)
    _ = ((diag B n).card:ℝ) := by simp
    _ ≤ _ := by
      exact_mod_cast (show (diag B n).card≤2^(n/2) by
        simpa only [show qK B=2 by decide] using diag_card B n)

/-- In the same actual arithmetic bin, rough minus Möbius isolates
twice the prime count plus the square diagonal. -/
theorem arithmetic_prime_identity {M : B[X]} {k n : ℕ}
    (a : AdjoinRoot M × Digits k) (hn : 4≤n) :
    2*arithmeticPrime a n =
      arithmeticMass a .rough n - arithmeticMass a .moebius n - arithmeticSquare a n := by
  have nz : cut n≤n := by unfold cut;omega
  let w (P : B[X]) : ℂ := if arithmeticPoint M k n P=a then 1 else 0
  have hr := weighted_rough_identity (K:=B) (show 0<n by omega) nz (cut_cap n) .rough w
  have hm := weighted_rough_identity (K:=B) (show 0<n by omega) nz (cut_cap n) .moebius w
  let P : ℂ := ∑ F∈monicIrredFinsetK B n,w F
  let Q : ℂ := ∑ b∈primePairs n (cut n),w (b.1*b.2)
  let D : ℂ := ∑ F∈Part53RoughU3Constants.diag B n,w F
  let R : ℂ := ∑ F∈roughMonics (K:=B) n (cut n),signWeight .rough F*w F
  let S : ℂ := ∑ F∈roughMonics (K:=B) n (cut n),signWeight .moebius F*w F
  change 2*R=2*(1:ℂ)*P+Q+(1:ℂ)*D at hr
  change 2*S=2*(-1:ℂ)*P+Q+(-1:ℂ)*D at hm
  have e : 2*P=R-S-D := by linear_combination (1/2:ℂ)*hm - (1/2:ℂ)*hr
  have W (P : B[X]) : (w P).re = if arithmeticPoint M k n P=a then 1 else 0 := by
    unfold w
    split <;> simp
  have pr : P.re=arithmeticPrime a n := by simp only [P,Complex.re_sum,W,arithmeticPrime]
  have dr : D.re=arithmeticSquare a n := by simp only [D,Complex.re_sum,W,arithmeticSquare]
  have E := congrArg Complex.re e
  rw [Complex.sub_re,Complex.sub_re,dr] at E
  have E' : (2*P).re=2*arithmeticPrime a n := by
    norm_num [Complex.mul_re,pr]
  rw [E'] at E
  exact E

theorem arithmetic_prime_limit {M : B[X]} (hm : M.Monic) {k : ℕ}
    [Fintype (Ray M k)] [Fintype (MulChar (Ray M k) ℂ)] (a : AdjoinRoot M × Digits k) :
    Tendsto (fun n : ℕ=> (n:ℝ)*arithmeticPrime a n/(2:ℝ)^n) atTop
      (𝓝 (if IsUnit a.1 then 1/(Fintype.card (Ray M k):ℝ) else 0)) := by
  have rough := arithmetic_class_limit hm a .rough
  have mu := arithmetic_class_limit hm a .moebius
  have sq := arithmetic_square_limit a
  have L := ((rough.sub mu).sub sq).div_const 2
  have rhs : ((if IsUnit a.1 then (psgn .rough+Real.log 2)/(Fintype.card (Ray M k):ℝ) else 0) -
      (if IsUnit a.1 then (psgn .moebius+Real.log 2)/(Fintype.card (Ray M k):ℝ) else 0)-0)/2 =
      if IsUnit a.1 then 1/(Fintype.card (Ray M k):ℝ) else 0 := by
    split_ifs with h
    · simp only [psgn,primeSign,Complex.one_re,Complex.neg_re,sub_zero]
      ring
    · norm_num
  rw [rhs] at L
  apply L.congr'
  filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
  have H := arithmetic_prime_identity a hn
  change ((n:ℝ)*arithmeticMass a .rough n/(2:ℝ)^n -
     (n:ℝ)*arithmeticMass a .moebius n/(2:ℝ)^n -
     (n:ℝ)*arithmeticSquare a n/(2:ℝ)^n)/2 = _
  rw [←sub_div,←sub_div,←mul_sub,←mul_sub,←H]
  ring

set_option maxHeartbeats 1600000 in
/-- Limit of the actual arithmetic-bin convolution with fixed difference c.
The finite pair of unit residue constraints is the local singular factor. -/
theorem arithmetic_convolution_limit {M : B[X]} (hm : M.Monic) {k : ℕ}
    [Fintype (AdjoinRoot M)] [Fintype (Ray M k)] [Fintype (MulChar (Ray M k) ℂ)]
    (c : AdjoinRoot M × Digits k) (s : Population) :
    Tendsto (fun n : ℕ=> ∑ a : AdjoinRoot M × Digits k,
      ((n:ℝ)*arithmeticPrime a n/(2:ℝ)^n) *
      ((n:ℝ)*arithmeticMass (a+c) s n/(2:ℝ)^n)) atTop
      (𝓝 ((((univ : Finset (AdjoinRoot M × Digits k)).filter
        (fun a=>IsUnit a.1 ∧ IsUnit (a.1+c.1))).card:ℝ) *
        ((1/(Fintype.card (Ray M k):ℝ))*
          ((psgn s+Real.log 2)/(Fintype.card (Ray M k):ℝ))))) := by
  have L := tendsto_finsetSum univ (fun a _=>
    (arithmetic_prime_limit hm a).mul (arithmetic_class_limit hm (a+c) s))
  let u : ℝ := 1/(Fintype.card (Ray M k):ℝ)
  let v : ℝ := (psgn s+Real.log 2)/(Fintype.card (Ray M k):ℝ)
  have E :
      (∑ a : AdjoinRoot M × Digits k,
        (if IsUnit a.1 then u else 0)*(if IsUnit (a+c).1 then v else 0)) =
      (((univ : Finset (AdjoinRoot M × Digits k)).filter
        (fun a=>IsUnit a.1 ∧ IsUnit (a.1+c.1))).card:ℝ)*(u*v) := by
    have eq (a : AdjoinRoot M × Digits k) :
        (if IsUnit a.1 then u else 0)*(if IsUnit (a+c).1 then v else 0) =
        if IsUnit a.1 ∧ IsUnit (a.1+c.1) then u*v else 0 := by
      by_cases h : IsUnit a.1 <;> by_cases h' : IsUnit (a.1+c.1) <;> simp [h,h']
    simp_rw [eq]
    rw [←sum_filter,sum_const,nsmul_eq_mul]
  convert L using 1
  congr 1
  rw [←E]
  apply sum_congr rfl
  intro a _
  by_cases h : IsUnit a.1 <;> by_cases h' : IsUnit (a.1+c.1) <;> simp [u,v,h,h']

/-- The bin count is an actual sum over prime/rough polynomial pairs
with the bin coordinates of their difference fixed. -/
def actualPairBin {M : B[X]} {k : ℕ} (c : AdjoinRoot M × Digits k)
    (s : Population) (n : ℕ) : ℝ :=
  ∑ P∈monicIrredFinsetK B n, ∑ F∈roughMonics (K:=B) n (cut n),
    if arithmeticPoint M k n F - arithmeticPoint M k n P=c
    then (signWeight s F).re else 0

theorem arithmetic_pair_bin_exact {M : B[X]} {k : ℕ} [Fintype (AdjoinRoot M)]
    (c : AdjoinRoot M × Digits k) (s : Population) (n : ℕ) :
    actualPairBin c s n =
      ∑ a : AdjoinRoot M × Digits k,arithmeticPrime a n*arithmeticMass (a+c) s n := by
  have H (a : AdjoinRoot M × Digits k) :
      arithmeticMass a s n =
        ∑ F∈roughMonics (K:=B) n (cut n),
          if arithmeticPoint M k n F=a then (signWeight s F).re else 0 := by
    unfold arithmeticMass
    rw [Complex.re_sum]
    apply sum_congr rfl
    intro F _
    split <;> simp_all
  simp_rw [H,arithmeticPrime,sum_mul,mul_sum]
  rw [sum_comm]
  unfold actualPairBin
  apply sum_congr rfl
  intro P _
  rw [sum_comm]
  apply sum_congr rfl
  intro F _
  rw [sum_eq_single (arithmeticPoint M k n P)]
  · have eq : arithmeticPoint M k n F - arithmeticPoint M k n P=c ↔
      arithmeticPoint M k n F=arithmeticPoint M k n P+c := by
      rw [sub_eq_iff_eq_add,add_comm c]
    simp [eq]
  · intro a _ ne
    simp [Ne.symm ne]
  · simp

/-- The real fixed-W shift-bin mass, not just its abstract class model.
This is an average over all shifts in the bin, not a pointwise shift estimate. -/
theorem actual_pair_bin_limit {M : B[X]} (hm : M.Monic) {k : ℕ}
    [Fintype (AdjoinRoot M)] [Fintype (Ray M k)] [Fintype (MulChar (Ray M k) ℂ)]
    (c : AdjoinRoot M × Digits k) (s : Population) :
    Tendsto (fun n : ℕ=> ((n:ℝ)/(2:ℝ)^n)^2 * actualPairBin c s n) atTop
      (𝓝 ((((univ : Finset (AdjoinRoot M × Digits k)).filter
        (fun a=>IsUnit a.1 ∧ IsUnit (a.1+c.1))).card:ℝ) *
        ((1/(Fintype.card (Ray M k):ℝ))*
          ((psgn s+Real.log 2)/(Fintype.card (Ray M k):ℝ))))) := by
  apply (arithmetic_convolution_limit hm c s).congr
  intro n
  rw [arithmetic_pair_bin_exact,mul_sum]
  apply sum_congr rfl
  intro a _
  ring

theorem arithmeticPoint_sub (M : B[X]) (k n : ℕ) (F P : B[X]) :
    arithmeticPoint M k n (F-P) = arithmeticPoint M k n F-arithmeticPoint M k n P := by
  apply Prod.ext
  · exact map_sub (AdjoinRoot.mk M) F P
  · funext j
    exact coeff_sub _ _ _

/-- In characteristic two, the bin condition on a pair is precisely
the arithmetic box of the actual shift F+P. -/
theorem actualPairBin_shift {M : B[X]} {k : ℕ} (c : AdjoinRoot M × Digits k)
    (s : Population) (n : ℕ) :
    actualPairBin c s n =
      ∑ P∈monicIrredFinsetK B n, ∑ F∈roughMonics (K:=B) n (cut n),
        if arithmeticPoint M k n (F+P)=c then (signWeight s F).re else 0 := by
  unfold actualPairBin
  have eq (F P : B[X]) : F-P=F+P := by rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero P)]
  simp_rw [←arithmeticPoint_sub,eq]

end Binary

end
end SuperPolyChar2.Part53U3BinMain
#print axioms SuperPolyChar2.Part53U3BinMain.square_envelope_zero
#print axioms SuperPolyChar2.Part53U3BinMain.fixed_class_limit

#print axioms SuperPolyChar2.Part53U3BinMain.arithmetic_class_limit
#print axioms SuperPolyChar2.Part53U3BinMain.arithmetic_convolution_limit
#print axioms SuperPolyChar2.Part53U3BinMain.actual_pair_bin_limit
#print axioms SuperPolyChar2.Part53U3BinMain.actualPairBin_shift
