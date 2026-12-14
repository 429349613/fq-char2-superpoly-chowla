import SuperPolyChar2.Part64CornerGeometry
import SuperPolyChar2.Part63S86CaseOneEndpoint

/-!
# The light smooth collars on the two adjacent degrees

For the reflected (depth-one) side we take the zero extension of the
actual opposite-side weight outside the prescribed monic class. The
finite divisor majorant is nonnegative on *all* polynomials, including
the zero polynomial. Hence the majorant can be averaged over the full
prime tuple without imposing a mixed finite/infinite character
condition. This can cost a factor q in an upper bound, never in the
Goldbach main term.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S86.CaseOne SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part52InputBins SuperPolyChar2.Part52BinMoments SuperPolyChar2.Part52LocalDensity
open SuperPolyChar2.Part63.EulerRelative
open scoped Classical Topology FourierTransform
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option maxHeartbeats 1100000

omit [CharP K 2] in
theorem divisor_majorant_nonneg (D Y : K[X]) (k z : ℕ) {u : K[X]→ℝ}
    (u₀ : ∀ P,0≤u P) (u₁ : ∀ P∈primeBand K 2 z, u P≤1) :
    0≤expansion (moduli D k z u) (upperCoeff D z u) Y := by
  rw [expansion_eq]
  apply mul_nonneg
  · exact sum_nonneg fun T _ => by split; exact tagWeight_nonneg T; exact le_rfl
  · apply le_trans _ (low_pointwise D Y z u₀ u₁)
    apply prod_nonneg
    intro P _
    unfold divFactor
    split
    · exact u₀ P
    · exact zero_le_one

omit [CharP K 2] in
private theorem opposite_gate {h U : K[X]} {r : ℕ} {d : Fin r → ℕ}
    {P : Fin r→K[X]} (hc : IsCoprime h U) (hp : P ∈ primeBox h d) :
    IsCoprime (h*U) (U*(∏ i,P i)+h) := by
  have hcop : IsCoprime h (∏ i,P i) := IsCoprime.prod_right (fun i _ => by
    obtain ⟨hi,hd⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hp i)
    exact ((mem_monicIrredFinsetK_iff.mp hi).2.1.coprime_iff_not_dvd.mpr hd).symm)
  apply IsCoprime.mul_left
  · simpa only [mul_one] using (hc.mul_right hcop).add_mul_left_right 1
  · rw [add_comm]
    exact hc.symm.add_mul_left_right _

def guardedPhase (k : ℕ) (t : ℝ) (Y : K[X]) : ℝ :=
  if Y.Monic ∧ Y.natDegree=k then phaseProduct k t Y else 0

def guardedGamma (k : ℕ) (Y : K[X]) : ℝ :=
  if Y.Monic ∧ Y.natDegree=k then |fixedGammaUnnormalized k Y| else 0

omit [CharP K 2] in
theorem guardedGamma_nonneg (k : ℕ) (Y : K[X]) : 0 ≤ guardedGamma k Y := by
  unfold guardedGamma
  split
  · positivity
  · exact le_rfl

private theorem ceil_gap {x : ℝ} (hx : 1≤x) {n l : ℕ}
    (H : n-1≤l) : ⌈(n:ℝ)/x⌉₊ ≤ ⌈(l:ℝ)/x⌉₊+1 := by
  have x₀ : 0<x := by linarith
  have h : (n:ℝ) ≤ l+1 := by exact_mod_cast (show n≤l+1 by omega)
  have hn : (n:ℝ)/x ≤ (l:ℝ)/x + 1 := by
    rw [div_le_iff₀ x₀, add_mul,div_mul_cancel₀ _ x₀.ne',one_mul]
    linarith only [h,hx]
  apply Nat.ceil_le.mpr
  rw [Nat.cast_add,Nat.cast_one]
  exact hn.trans (add_le_add (Nat.le_ceil _) le_rfl)

private theorem ceil_small {x : ℝ} (hx : 20000<x) {l : ℕ} (h : 1≤(l:ℝ)/x) :
    1000*⌈(l:ℝ)/x⌉₊ ≤ l := by
  have x₀ : 0<x := by linarith
  have ca := Nat.ceil_lt_add_one (show 0 ≤ (l:ℝ)/x by positivity)
  have H : 20000*((l:ℝ)/x) ≤ l := by
    rw [←mul_div_assoc,div_le_iff₀ x₀]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hx.le (Nat.cast_nonneg (α:=ℝ) l)
  exact_mod_cast (show (1000:ℝ)*⌈(l:ℝ)/x⌉₊≤l by linarith only [h,ca,H])

private theorem tagBudget_mono' {x : ℝ} (hx : 0<x) {k n : ℕ} (kn : k≤n) :
    tagBudget K x k ≤ tagBudget K x n := by
  unfold tagBudget
  have h : (k:ℝ)/x ≤ (n:ℝ)/x := div_le_div_of_nonneg_right (by exact_mod_cast kn) hx.le
  exact pow_le_pow_right₀ (by linarith [qK_cast_ge_two (K:=K)])
    (by have q := Nat.ceil_mono h; omega)

/-- Both adjacent-degree prime tuple bounds with their actual
opposite-side phase and scale. -/
theorem unequal_light_box_spectrum {x : ℝ} (hx : 20000<x) {n k l : ℕ} (hn : 5000≤n)
    (hk : n-1≤k ∧ k≤n) (hl : n-1≤l ∧ l≤n) (ly : 1≤(l:ℝ)/x)
    (paid : DiscrepancyPaid K x n) {h U : K[X]} (h0 : h ≠ 0) (dh : h.natDegree≤n)
    (adm : qK K=2 → X*(X+1)∣h) (um : U.Monic) (uc : IsCoprime h U)
    (ud : 5*U.natDegree≤2*l) {r : ℕ} (hr : r ≤ ⌊x⌋₊) {d : Fin r→ℕ}
    (hd : ∀ i,(l:ℝ)/x≤d i) (he : (∑ i,d i)=l-U.natDegree) (t : ℝ) :
    (k:ℝ)*boxMass h U (guardedPhase k t) d ≤
      ((principalCost K + (qK K:ℝ))*movingSingular h*(ratio U)^2*volume K d) *
        (1 + |t|)^(YExp+1) := by
  let q : ℝ := qK K
  let z := freqCut k t
  let m := k/100 + 12*z
  let a := ⌈(l:ℝ)/x⌉₊
  let W := tagBudget K x n
  let u := phase (K:=K) k t
  let E := moduli (h*U) k z u
  let β := upperCoeff (h*U) z u
  let V := movingSingular h * (ratio U)^2 * (1 + |t|)^(YExp+1)
  let H := principalCost K * V / k
  let num := ((m:ℝ)+1)*W*(((m:ℝ)+1+h.natDegree)^r+r*(m:ℝ)*Real.exp 3)
  let err := num/q^a
  have q₀ : 0<q := qK_cast_pos (K:=K)
  have q₁ : 1≤q := by linarith [qK_cast_ge_two (K:=K)]
  have x₀ : 0<x := by linarith
  have k₁ : 0<k := by omega
  have k₀ : 0<(k:ℝ) := by exact_mod_cast k₁
  have ha : 0<a := Nat.ceil_pos.mpr (by linarith)
  have hz : 1000*z≤k := by
    have e := freqCut_degrees (δ:=1) (by norm_num) le_rfl k t t
    have f := le_max_right (freqCut ((1:ℝ)*k) t) (freqCut k t)
    unfold z
    omega
  have hm : 1000*m≤22*k := by unfold m; omega
  have hd' (i) : a≤d i := Nat.ceil_le.mpr (hd i)
  have hroom : 2*(m+a)≤∑ i,d i := by
    have A := ceil_small hx ly
    rw [he]
    unfold a
    omega
  have hspec (M) (hM : M∈E) : M.Monic ∧ IsCoprime h M ∧ M.natDegree≤ m := by
    obtain ⟨h1,h2,h3⟩ := modulus_spec hM
    exact ⟨h1,h2.of_isCoprime_of_dvd_left (dvd_mul_right ..),h3⟩
  have w₀ : 0≤W := by unfold W tagBudget; positivity
  have u₀ (P : K[X]) : 0≤u P := freqWeight_nonneg ..
  have hβ (M) (hM : M∈E) : |β M| ≤ W :=
    (coeff_budget hM u₀ x₀).trans (tagBudget_mono' x₀ hk.2)
  have hmaj (P) (hp : P∈primeBox h d) :
      guardedPhase k t (U*(∏ i,P i)+h) ≤ expansion E β (U*(∏ i,P i)+h) := by
    let Y := U*(∏ i,P i)+h
    by_cases hy : Y.Monic ∧ Y.natDegree=k
    · rw [show guardedPhase k t Y = phaseProduct k t Y by rw [guardedPhase,ite_eq_left hy]]
      have pack := pack_upper hy.1 (opposite_gate uc hp) z u₀
        (fun _ => freqWeight_le_two ..) (phase_low k₁ t)
      rw [hy.2] at pack
      exact pack
    · rw [show guardedPhase k t Y=0 by rw [guardedPhase,ite_eq_right hy]]
      exact divisor_majorant_nonneg (h*U) Y k z u₀ (phase_low k₁ t)
  have hs := movingSingular_ge_ninth adm
  have hs₀ : 0 ≤ movingSingular h := by linarith
  have hv : 1/9 ≤ V :=
    hs.trans (le_trans (le_mul_of_one_le_right hs₀ (one_le_pow₀ (ratio_ge_one um)))
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg t)))))
  have hH : 0≤H := div_nonneg (mul_nonneg (principalCost_nonneg K) (by linarith)) k₀.le
  have principal : (∑ M∈E,β M*density U M) ≤ H := by
    apply (le_div_iff₀' k₀).mpr
    apply (phase_principal h0 adm um k₁ t).trans_eq
    unfold V
    ring
  have error : (k:ℝ)*err ≤ q*V := by
    let b := ⌈(n:ℝ)/x⌉₊
    have bab : b≤a+1 := ceil_gap (by linarith only [hx]) hl.1
    have p : q^b≤q^a*q := by rw [←pow_succ]; exact pow_le_pow_right₀ q₁ bab
    have G : 1/q^a ≤ q/q^b := by
      apply (div_le_div_iff₀ (pow_pos q₀ _) (pow_pos q₀ _)).mpr
      rw [one_mul,mul_comm q]
      exact p
    have N : (k:ℝ)≤n := by exact_mod_cast hk.2
    have ee : (n:ℝ)*(num/q^b) ≤ 1/9 := paid m r _ (by omega) hr dh
    have dn : 0≤num := by unfold num; positivity
    calc
      _ ≤ (n:ℝ)*err := mul_le_mul_of_nonneg_right N (by positivity)
      _ ≤ (n:ℝ)*(num*(q/q^b)) := by
        unfold err
        rw [div_eq_mul_one_div]
        gcongr
      _ = q*((n:ℝ)*(num/q^b)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ee.trans hv) q₀.le
  have R := common_power h0 U ha hd' hroom E β hspec w₀ hβ hmaj hH principal
  apply (mul_le_mul_of_nonneg_left R k₀.le).trans
  change (k:ℝ)*((H+err)*volume K d) ≤ _
  rw [←mul_assoc,mul_add,show (k:ℝ)*H=principalCost K*V by unfold H;field_simp]
  apply (mul_le_mul_of_nonneg_right (add_le_add le_rfl error) (volume_nonneg d)).trans_eq
  unfold V q
  ring

open MeasureTheory (Integrable integral_nonneg integral_mono_of_nonneg integral_const_mul
  integral_finsetSum ae_of_all)

def unequalBoxCost (K : Type*) [Field K] [Fintype K] : ℝ :=
  (principalCost K + (qK K:ℝ))*FourierMoment spliceSchwartz (YExp+1)

omit [CharP K 2] in
theorem unequalBoxCost_nonneg : 0≤unequalBoxCost K :=
  mul_nonneg (add_nonneg (principalCost_nonneg K) (by positivity))
    (integral_nonneg fun _ => by positivity)

theorem unequal_light_fixed_box {x : ℝ} (hx : 20000<x) {n k l : ℕ} (hn : 5000≤n)
    (hk : n-1≤k ∧ k≤n) (hl : n-1≤l ∧ l≤n) (ly : 1≤(l:ℝ)/x)
    (paid : DiscrepancyPaid K x n) {h U : K[X]} (h0 : h ≠ 0) (dh : h.natDegree≤n)
    (adm : qK K=2 → X*(X+1)∣h) (um : U.Monic) (uc : IsCoprime h U)
    (ud : 5*U.natDegree≤2*l) {r : ℕ} (hr : r ≤ ⌊x⌋₊) {d : Fin r→ℕ}
    (hd : ∀ i,(l:ℝ)/x≤d i) (he : (∑ i,d i)=l-U.natDegree) :
    boxMass h U (guardedGamma k) d ≤
      unequalBoxCost K * movingSingular h * (ratio U)^2 * volume K d := by
  let Y (P : Fin r → K[X]) := U*(∏ i,P i)+h
  let A (P : Fin r → K[X]) (t : ℝ) :=
    if (Y P).Monic ∧ (Y P).natDegree=k then
      (k:ℝ)*S86CaseTwo.spectrum spliceSchwartz k (Y P) t else 0
  let L (t : ℝ) := ‖(𝓕 spliceSchwartz : SchwartzMap ℝ ℂ) t‖
  let B (t : ℝ) := (1+|t|)^(YExp+1)*L t
  let C := (principalCost K + (qK K:ℝ))*movingSingular h*(ratio U)^2*volume K d
  have bi : Integrable B := schwartz_weighted_L1 (𝓕 spliceSchwartz) _
  have ai (P) : Integrable (A P) := by
    by_cases P0 : (Y P).Monic ∧ (Y P).natDegree=k
    · simpa only [A,ite_eq_left P0] using (spectrum_integrable spliceSchwartz k (Y P)).const_mul (k:ℝ)
    · simp only [A,ite_eq_right P0]; exact MeasureTheory.integrable_zero _ _ _
  have an (P) (t : ℝ) : 0≤A P t := by
    unfold A
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (spectrum_nonneg _ _ _ _)
    · exact le_rfl
  have M (P : Fin r → K[X]) (_ : P∈primeBox h d) :
      guardedGamma k (Y P) ≤ ∫ t : ℝ,A P t := by
    by_cases P0 : (Y P).Monic ∧ (Y P).natDegree=k
    · simp only [guardedGamma,A,ite_eq_left P0]
      rw [fixedGammaUnnormalized,abs_mul,abs_of_nonneg (Nat.cast_nonneg k),
        fixedGamma_abs,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (schwartz_mobius_majorant P0.1 spliceSchwartz k 0)
        (Nat.cast_nonneg k)
    · simp only [guardedGamma,A,ite_eq_right P0,MeasureTheory.integral_zero,le_refl]
  have point (t : ℝ) : (∑ P ∈ primeBox h d,A P t) ≤ C*B t := by
    have e : (∑ P ∈ primeBox h d,A P t) =
        (k:ℝ)*boxMass h U (guardedPhase k t) d * L t := by
      rw [boxMass,mul_sum,sum_mul]
      apply sum_congr rfl
      intro P _
      by_cases P0 : (Y P).Monic ∧ (Y P).natDegree=k
      · simp only [Y] at P0
        unfold A guardedPhase L phaseProduct phase S86CaseTwo.spectrum Y
        rw [ite_eq_left P0,ite_eq_left P0]
        ring
      · simp only [Y] at P0
        unfold A guardedPhase Y
        rw [ite_eq_right P0,ite_eq_right P0,mul_zero,zero_mul]
    rw [e]
    exact (mul_le_mul_of_nonneg_right
      (unequal_light_box_spectrum hx hn hk hl ly paid h0 dh adm um uc ud hr hd he t)
      (norm_nonneg _)).trans_eq (mul_assoc ..)
  apply (sum_le_sum M).trans
  rw [←integral_finsetSum _ (fun P _ => ai P)]
  apply (integral_mono_of_nonneg (ae_of_all _ (fun t => sum_nonneg fun P _ => an P t))
    (bi.const_mul C) (ae_of_all _ point)).trans_eq
  rw [integral_const_mul]
  change C*FourierMoment spliceSchwartz (YExp+1) = _
  unfold C unequalBoxCost
  ring

theorem unequal_light_boxes {x : ℝ} (hx : 20000<x) {n k l : ℕ} (hn : 5000≤n)
    (hk : n-1≤k ∧ k≤n) (hl : n-1≤l ∧ l≤n) (ly : 1≤(l:ℝ)/x)
    (paid : DiscrepancyPaid K x n) {h : K[X]} (h0 : h≠0) (dh : h.natDegree≤n)
    (adm : qK K=2 → X*(X+1)∣h) :
    BoxEstimate x l h (guardedGamma k) (s86MovingScale l h * unequalBoxCost K) := by
  intro U um uc ud _ r _ rr d dd de
  apply (unequal_light_fixed_box hx hn hk hl ly paid h0 dh adm um uc ud rr dd de).trans_eq
  have hdeg : U.natDegree ≤ l := by omega
  rw [volume_eq,de, ←mul_div_assoc]
  apply congrArg (fun t : ℝ => t / ∏ i,(d i:ℝ))
  unfold s86MovingScale S86.ThreeSmallest.sieve ratio size
  have hp := pow_pos (qK_cast_pos (K:=K)) U.natDegree
  rw [show (qK K:ℝ)^l = (qK K:ℝ)^(l-U.natDegree) * (qK K:ℝ)^U.natDegree from
    by rw [←pow_add,Nat.sub_add_cancel hdeg]]
  field_simp

/-- Actual rough-dominant smooth-prime tuples at either adjacent degree.
The fixed-q factor for the depth-one side will only be paid when this
full-family upper bound is restricted to its true affine hyperplane. -/
theorem unequal_light_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∃ C : ℝ, 0≤C ∧ ∀ x : ℝ, 20000<x → ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], h≠0 → h.natDegree≤n → (qK K=2 → X*(X+1)∣h) →
      ∀ k l : ℕ, n-1≤k → k≤n → n-1≤l → l≤n →
      (∑ F∈family x l h, entry x l h (guardedGamma k) F) ≤
        s86MovingScale l h * (C * smoothCollarRate x) := by
  obtain ⟨C,C₀,T⟩ := family_bound
  have D₀ : 0≤unequalBoxCost K := unequalBoxCost_nonneg
  refine ⟨unequalBoxCost K*C,mul_nonneg D₀ C₀,?_⟩
  intro x hx
  filter_upwards [paid_eventually (K:=K) hx, eventually_ge_atTop 5000,
    eventually_ge_atTop (⌈x⌉₊+1)] with n P N₀ N₁
  intro h hh hd HA k l k₁ k₂ l₁ l₂
  have ly : 1≤(l:ℝ)/x := by
    rw [le_div_iff₀ (by linarith only [hx] : 0<x),one_mul]
    exact Nat.ceil_le.mp (show ⌈x⌉₊≤l by omega)
  have pos : 0 ≤ s86MovingScale l h * unequalBoxCost K :=
    mul_nonneg (mul_nonneg (by positivity)
      ((by norm_num : (0:ℝ)≤1/9).trans (movingSingular_ge_ninth HA))) D₀
  exact (T x hx l ly h _ _ (guardedGamma_nonneg k) pos
      (unequal_light_boxes hx N₀ ⟨k₁,k₂⟩ ⟨l₁,l₂⟩ ly P hh hd HA)).trans_eq (by ring)

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.divisor_majorant_nonneg
#print axioms SuperPolyChar2.Part64.guardedGamma_nonneg
#print axioms SuperPolyChar2.Part64.unequal_light_box_spectrum
#print axioms SuperPolyChar2.Part64.unequal_light_fixed_box
#print axioms SuperPolyChar2.Part64.unequal_light_boxes
#print axioms SuperPolyChar2.Part64.unequal_light_uniform