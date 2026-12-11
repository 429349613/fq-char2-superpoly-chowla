import SuperPolyChar2.Part53GeneralBoxNormalization
import SuperPolyChar2.Part53AdmissibleU3Ratio

/-! # Binary strict fixed-u actual rough ratios from principal and off-box estimates -/
namespace SuperPolyChar2.Part53GeneralAdmissibleRatio
open Polynomial Finset Filter
open Part53HayesBinary Part53ArithmeticBoxes Part53AdmissibleError Part53BoxParseval
open Part53GeneralBoxNormalization Part53DickmanBuchstab
open Part53FixedRoughBinPrime (Population)
open Part53MixedActualAssembly (primeProfile)
open Part53AdmissibleU3Ratio (maskedRatioFailures)
open Part53AdmissibleU3Assembly (admissible_quarter tailEmbedding freeCoeffs freeCoeffs_tail)
open Part53TwinNormalizationTransfer
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2000000
abbrev F := ZMod 2

def scaledActual (u : ℝ) (s : Population) (n : ℕ) (x : Digits n) : ℝ :=
  (n:ℝ)^2*correlation (primeProfile n) (strictProfile u s n) x

/-- Total definition: inadmissibly deep boxes are assigned zero, and the
asymptotic estimates only call it where the depth fits. -/
def scaledBox (W : ℕ → F[X]) (height : ℕ → ℕ) (u : ℝ) (s : Population)
    (n : ℕ) (x : Digits n) : ℝ :=
  if kn : height n≤n then
    (n:ℝ)^2*average (boxMap (W (height n)) kn).ker
      (correlation (primeProfile n) (strictProfile u s n)) x
  else 0

theorem scaledActual_eq (u : ℝ) (s : Population) (n : ℕ) (x : Digits n) :
    scaledActual u s n x = ((n:ℝ)^2/(2:ℝ)^n)*shiftedProfile u s n (tail x) := by
  rw [scaledActual,correlation_eq_shiftedProfile]
  ring

private theorem profile_mean_square
    (W : ℕ → (ZMod 2)[X]) (height : ℕ → ℕ) (u : ℝ) (s : Population)
    (sigma : (n : ℕ) → Digits n → ℝ) (a : ℝ) (e : ℕ → ℝ)
    (v : Tendsto (fun n : ℕ => (∑ x : Digits n,
      (scaledActual u s n x-scaledBox W height u s n x)^2) /
        (Fintype.card (Digits n):ℝ)) atTop (𝓝 0))
    (e0 : Tendsto e atTop (𝓝 0))
    (err : ∀ᶠ n in atTop, ∀ x ∈ admissible n, |scaledBox W height u s n x-a*sigma n x| ≤ e n) :
    Tendsto (fun n : ℕ => (∑ x ∈ admissible n,(scaledActual u s n x-a*sigma n x)^2) /
      ((admissible n).card:ℝ)) atTop (𝓝 0) := by
  let U (n : ℕ) : Finset (ZMod 2)[X] := (univ : Finset (Digits n)).map (tailEmbedding n)
  let S (n : ℕ) : Finset (ZMod 2)[X] := (admissible n).map (tailEmbedding n)
  let A (n : ℕ) (h : (ZMod 2)[X]) := scaledActual u s n (freeCoeffs n h)
  let B (n : ℕ) (h : (ZMod 2)[X]) := scaledBox W height u s n (freeCoeffs n h)
  let C (n : ℕ) (h : (ZMod 2)[X]) := a*sigma n (freeCoeffs n h)
  have hS : ∀ᶠ n in atTop, S n ⊆ U n ∧ (1/4:ℝ)*((U n).card:ℝ) ≤ (S n).card := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    refine ⟨map_subset_map.mpr (subset_univ _),?_⟩
    dsimp only [U,S]
    rw [card_map,card_map,card_univ,admissible_quarter hn]
  have hv : Tendsto (fun n => (∑ h ∈ U n,(A n h-B n h)^2)/((U n).card:ℝ)) atTop (𝓝 0) := by
    refine v.congr ?_
    intro n
    simp only [U,sum_map,card_map,card_univ,A,B]
    change _ = (∑ x : Digits n, (scaledActual u s n (freeCoeffs n (tail x))-scaledBox W height u s n (freeCoeffs n (tail x)))^2)/(Fintype.card (Digits n):ℝ)
    simp only [freeCoeffs_tail]
  have hu : ∀ᶠ n in atTop, ∀ h∈S n, |B n h-C n h| ≤ e n := by
    filter_upwards [err] with n hn h hh
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hh
    change |scaledBox W height u s n (freeCoeffs n (tail x))-a*sigma n (freeCoeffs n (tail x))| ≤ e n
    rw [freeCoeffs_tail]
    exact hn x hx
  have H := mean_square_of_variance_and_uniform U S A B C e
    (by norm_num : (0:ℝ)<1/4) hS hv e0 hu
  refine H.congr ?_
  intro n
  simp only [S,sum_map,card_map,A,C]
  change (∑ x∈admissible n,(scaledActual u s n (freeCoeffs n (tail x))-a*sigma n (freeCoeffs n (tail x)))^2)/((admissible n).card:ℝ) = _
  simp only [freeCoeffs_tail]

private theorem ratio_of_profile_errors
    (N D N0 D0 : (n : ℕ) → Digits n → ℝ) (target c ε : ℝ) (cp : 0<c) (ep : 0<ε)
    (floor : ∀ᶠ n in atTop, ∀ x∈admissible n,c≤D0 n x)
    (model : ∀ n x, N0 n x=target*D0 n x)
    (eD : Tendsto (fun n : ℕ => (∑ x∈admissible n,(D n x-D0 n x)^2) /
      ((admissible n).card:ℝ)) atTop (𝓝 0))
    (eN : Tendsto (fun n : ℕ => (∑ x∈admissible n,(N n x-N0 n x)^2) /
      ((admissible n).card:ℝ)) atTop (𝓝 0)) :
    Tendsto (maskedRatioFailures N D target ε) atTop (𝓝 0) := by
  let AD (n : ℕ) := (∑ x∈admissible n,(D n x-D0 n x)^2)/((admissible n).card:ℝ)
  let AN (n : ℕ) := (∑ x∈admissible n,(N n x-N0 n x)^2)/((admissible n).card:ℝ)
  let E (n : ℕ) := (∑ x∈admissible n,(N n x-target*D n x)^2)/((admissible n).card:ℝ)
  have EL : Tendsto E atTop (𝓝 0) := by
    have H := (eN.add (eD.const_mul (target^2))).const_mul 2
    simp only [mul_zero,add_zero] at H
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ H
    apply Eventually.of_forall
    intro n
    have b : (∑ x∈admissible n,(N n x-target*D n x)^2) ≤
        2*((∑ x∈admissible n,(N n x-N0 n x)^2)+
          target^2*(∑ x∈admissible n,(D n x-D0 n x)^2)) := by
      rw [mul_sum,←sum_add_distrib,mul_sum]
      apply sum_le_sum
      intro x _
      rw [model n x]
      nlinarith only [sq_nonneg ((N n x-target*D0 n x)+target*(D n x-D0 n x))]
    change E n ≤ 2*(AN n+target^2*AD n)
    unfold E AN AD
    simpa only [add_div,mul_div_assoc] using
      div_le_div_of_nonneg_right b (by positivity : 0≤((admissible n).card:ℝ))
  have H := (eD.const_mul (4/c^2)).add (EL.const_mul (4/(ε*c)^2))
  simp only [mul_zero,add_zero] at H
  refine squeeze_zero' (Eventually.of_forall fun _ => by unfold maskedRatioFailures; positivity) ?_ H
  filter_upwards [floor] with n hn
  have B := Part53RatioConcentration.bad_count (admissible n) (N n) (D n) (D0 n) target c ε cp ep hn
  have b := div_le_div_of_nonneg_right B (by positivity : 0≤((admissible n).card:ℝ))
  change maskedRatioFailures N D target ε n ≤ (4/c^2)*AD n+(4/(ε*c)^2)*E n
  apply b.trans_eq
  unfold AD E
  rw [sum_add_distrib]
  have hD : (∑ x∈admissible n,4*(D n x-D0 n x)^2/c^2) =
      (4/c^2)*(∑ x∈admissible n,(D n x-D0 n x)^2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  have hN : (∑ x∈admissible n,4*(N n x-target*D n x)^2/(ε*c)^2) =
      (4/(ε*c)^2)*(∑ x∈admissible n,(N n x-target*D n x)^2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  rw [hD,hN,add_div,mul_div_assoc,mul_div_assoc]

/-- The actual μ/λ ratio converges in relative density on admissible shifts,
provided the two explicitly named off-box variances vanish and the
projected centers have the stated principal approximations. -/
theorem actual_ratio_of_box_estimates
    (W : ℕ → F[X]) (height : ℕ → ℕ) (s : Population) (hs : s ≠ .rough)
    (sigma : (n : ℕ) → Digits n → ℝ) (eR eM : ℕ → ℝ)
    {u c ε : ℝ} (hu : 1<u) (cp : 0<c) (ep : 0<ε)
    (lower : ∀ᶠ n in atTop, ∀ x∈admissible n, c ≤ sigma n x)
    (vR : Tendsto (fun n : ℕ => (∑ x : Digits n,
      (scaledActual u .rough n x-scaledBox W height u .rough n x)^2) /
        (Fintype.card (Digits n):ℝ)) atTop (𝓝 0))
    (vM : Tendsto (fun n : ℕ => (∑ x : Digits n,
      (scaledActual u s n x-scaledBox W height u s n x)^2) /
        (Fintype.card (Digits n):ℝ)) atTop (𝓝 0))
    (eR0 : Tendsto eR atTop (𝓝 0)) (eM0 : Tendsto eM atTop (𝓝 0))
    (uR : ∀ᶠ n in atTop, ∀ x∈admissible n,
      |scaledBox W height u .rough n x-classicalConstant .rough u*sigma n x|≤eR n)
    (uM : ∀ᶠ n in atTop, ∀ x∈admissible n,
      |scaledBox W height u s n x-classicalConstant s u*sigma n x|≤eM n) :
    Tendsto (maskedRatioFailures (fun n x => shiftedProfile u s n (tail x))
      (fun n x => shiftedProfile u .rough n (tail x))
      (-dickman (u-1)/(u*buchstab u)) ε) atTop (𝓝 0) := by
  let D0 (n : ℕ) (x : Digits n) := classicalConstant .rough u * sigma n x
  let N0 (n : ℕ) (x : Digits n) := classicalConstant s u * sigma n x
  let a := -dickman (u-1)/(u*buchstab u)
  have d0 : 0 < classicalConstant .rough u := by
    have p : 0<u := by linarith
    exact mul_pos p (buchstab_positive p)
  have fl : ∀ᶠ n in atTop, ∀ x∈admissible n, c*classicalConstant .rough u≤D0 n x := by
    filter_upwards [lower] with n hn x hx
    unfold D0
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (hn x hx) d0.le
  have eqs : classicalConstant s u = -dickman (u-1) := by cases s <;> simp_all [classicalConstant]
  have model (n : ℕ) (x : Digits n) : N0 n x=a*D0 n x := by
    unfold N0 D0 a
    rw [eqs,←mul_assoc]
    have X : u*buchstab u ≠ 0 := d0.ne'
    change (-dickman (u-1))*sigma n x = (-dickman (u-1)/(u*buchstab u)*(u*buchstab u))*sigma n x
    rw [div_mul_cancel₀ _ X]
  have hD := profile_mean_square W height u .rough sigma (classicalConstant .rough u) eR vR eR0 uR
  have hN := profile_mean_square W height u s sigma (classicalConstant s u) eM vM eM0 uM
  have H := ratio_of_profile_errors (scaledActual u s) (scaledActual u .rough) N0 D0
    a (c*classicalConstant .rough u) ε (mul_pos cp d0) ep fl model hD hN
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have ns : (0:ℝ)<n := by exact_mod_cast hn
  have scale : 0<(n:ℝ)^2/(2:ℝ)^n := by positivity
  have E : ((admissible n).filter (fun x =>
      scaledActual u .rough n x≤0 ∨ ε < |scaledActual u s n x/scaledActual u .rough n x-a|)) =
      ((admissible n).filter (fun x => shiftedProfile u .rough n (tail x)≤0 ∨
        ε < |shiftedProfile u s n (tail x)/shiftedProfile u .rough n (tail x)-a|)) := by
    ext x
    have eq1 : ((n:ℝ)^2/(2:ℝ)^n)*shiftedProfile u .rough n (tail x) ≤ 0 ↔
        shiftedProfile u .rough n (tail x) ≤ 0 := by
      constructor
      · intro h
        by_contra! hn'
        exact (not_lt_of_ge h) (mul_pos scale hn')
      · intro h
        exact mul_nonpos_of_nonneg_of_nonpos scale.le h
    have eq2 :
        (((n:ℝ)^2/(2:ℝ)^n)*shiftedProfile u s n (tail x)) /
          (((n:ℝ)^2/(2:ℝ)^n)*shiftedProfile u .rough n (tail x)) =
          shiftedProfile u s n (tail x)/shiftedProfile u .rough n (tail x) :=
      mul_div_mul_left _ _ scale.ne'
    simp only [mem_filter,scaledActual_eq,eq1,eq2]
  unfold maskedRatioFailures
  change _ / _ = _ / _
  rw [E]

/-- Full-layer scaled variance required in the ratio criterion. -/
def offboxVariance (W : ℕ → F[X]) (h : ℕ → ℕ) (u : ℝ) (s : Population) (n : ℕ) : ℝ :=
  (∑ x : Digits n, (scaledActual u s n x-scaledBox W h u s n x)^2) /
    (Fintype.card (Digits n):ℝ)

/-- Conversion from the n⁴-scaled variance of raw correlations. -/
theorem offboxVariance_eq (W : ℕ → F[X]) (h : ℕ → ℕ) (u : ℝ) (s : Population)
    {n : ℕ} (hn : h n≤n) :
    offboxVariance W h u s n =
      (n:ℝ)^4 * ((∑ x : Digits n,
        (correlation (primeProfile n) (strictProfile u s n) x -
         average (boxMap (W (h n)) hn).ker (correlation (primeProfile n) (strictProfile u s n)) x)^2) /
        (Fintype.card (Digits n):ℝ)) := by
  unfold offboxVariance scaledActual scaledBox
  simp only [dite_eq_left hn,←mul_sub,mul_pow,←pow_mul]
  rw [←mul_sum,mul_div_assoc]

def screenSigma (W : ℕ → F[X]) [∀ k, Fintype (AdjoinRoot (W k))]
    (h : ℕ → ℕ) (n : ℕ) (x : Digits n) : ℝ :=
  Part53ArithmeticBoxDensity.multiplier (h n) (AdjoinRoot.mk (W (h n)) (tail x))

private def supError (W : ℕ → F[X]) [∀ k, Fintype (AdjoinRoot (W k))]
    (h : ℕ → ℕ) (u : ℝ) (s : Population) (n : ℕ) : ℝ :=
  (univ : Finset (Digits n)).sup' univ_nonempty
    (fun x => |scaledBox W h u s n x-classicalConstant s u*screenSigma W h n x|)

private theorem le_error (W : ℕ → F[X]) [∀ k, Fintype (AdjoinRoot (W k))]
    (h : ℕ → ℕ) (u : ℝ) (s : Population) (n : ℕ) (x : Digits n) :
    |scaledBox W h u s n x-classicalConstant s u*screenSigma W h n x|
      ≤ supError W h u s n :=
  le_sup' (fun y => |scaledBox W h u s n y-classicalConstant s u*screenSigma W h n y|) (mem_univ x)

theorem ratio_of_uniform_centers
    (W : ℕ → F[X]) [∀ k, Fintype (AdjoinRoot (W k))]
    (h : ℕ → ℕ) (s : Population) (hs : s ≠ .rough) {u c ε : ℝ}
    (hu : 1<u) (cp : 0<c) (ep : 0<ε)
    (lower : ∀ᶠ n in atTop, ∀ x∈admissible n, c ≤ screenSigma W h n x)
    (var : ∀ t : Population, Tendsto (offboxVariance W h u t) atTop (𝓝 0))
    (centers : ∀ e > (0:ℝ), ∀ᶠ n in atTop, ∀ (x : Digits n) (t : Population),
        |scaledBox W h u t n x-classicalConstant t u*screenSigma W h n x| < e) :
    Tendsto (maskedRatioFailures (fun n x => shiftedProfile u s n (tail x))
      (fun n x => shiftedProfile u .rough n (tail x)) (-dickman (u-1)/(u*buchstab u)) ε)
      atTop (𝓝 0) := by
  have ez (t : Population) : Tendsto (supError W h u t) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    filter_upwards [centers e he] with n hn
    have nn := (abs_nonneg _).trans (le_error W h u t n (0:Digits n))
    rw [Real.dist_eq,sub_zero,abs_of_nonneg nn]
    exact (sup'_lt_iff univ_nonempty).mpr (fun x _ => hn x t)
  exact actual_ratio_of_box_estimates W h s hs (screenSigma W h)
    (supError W h u .rough) (supError W h u s) hu cp ep lower (var .rough) (var s) (ez _) (ez _)
    (Eventually.of_forall (fun n x _ => le_error W h u .rough n x))
    (Eventually.of_forall (fun n x _ => le_error W h u s n x))

/-- Select the actual principal-box schedule first. Off-box variance and
a uniform singular floor are explicit independent inputs. -/
theorem ratio_from_general_variance
    (W : ℕ → F[X]) (hm : ∀ k, (W k).Monic)
    [∀ k, Fintype (AdjoinRoot (W k))] [∀ k, Fintype (Part53RaySeries.Ray (W k) k)]
    [∀ k, Fintype (MulChar (Part53RaySeries.Ray (W k) k) ℂ)]
    (s : Population) (hs : s ≠ .rough) {u c ε : ℝ} (hu : 1<u) (cp : 0<c) (ep : 0<ε)
    (cap : ℕ → ℕ) (hcap : Tendsto cap atTop atTop)
    (extra : ℕ → ℕ → Prop) (hextra : ∀ k, ∀ᶠ n in atTop, extra k n)
    (floor : ∀ h : ℕ → ℕ, Tendsto h atTop atTop →
      ∀ᶠ n in atTop, ∀ x∈admissible n, c ≤ screenSigma W h n x)
    (var : ∀ h : ℕ → ℕ, Monotone h → Tendsto h atTop atTop →
      (∀ᶠ n in atTop, (W (h n)).natDegree+h n≤n ∧ h n≤cap n ∧ extra (h n) n) →
      ∀ t : Population, Tendsto (offboxVariance W h u t) atTop (𝓝 0)) :
    Tendsto (maskedRatioFailures (fun n x => shiftedProfile u s n (tail x))
      (fun n x => shiftedProfile u .rough n (tail x)) (-dickman (u-1)/(u*buchstab u)) ε)
      atTop (𝓝 0) := by
  obtain ⟨h,mono,hdiv,hfit,center⟩ := exists_normalized_moving_center W hm hu cap hcap extra hextra
  apply ratio_of_uniform_centers W h s hs hu cp ep (floor h hdiv) (var h mono hdiv hfit)
  intro e he
  filter_upwards [hfit,center e he] with n hn hC x t
  have kn : h n≤n := by omega
  rw [scaledBox,dite_eq_left kn]
  unfold screenSigma
  simpa only [mul_comm (classicalConstant t u)] using hC kn x t


end
end SuperPolyChar2.Part53GeneralAdmissibleRatio

#print axioms SuperPolyChar2.Part53GeneralAdmissibleRatio.actual_ratio_of_box_estimates



#print axioms SuperPolyChar2.Part53GeneralAdmissibleRatio.ratio_from_general_variance

