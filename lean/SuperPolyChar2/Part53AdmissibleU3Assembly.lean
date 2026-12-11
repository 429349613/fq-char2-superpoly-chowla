import SuperPolyChar2.Part53U3CorrelationNormalization
import SuperPolyChar2.Part53U3BoxErrors
import SuperPolyChar2.Part53TwinNormalizationTransfer

/-! # Admissible binary u=3 twin density from the two actual box estimates -/
namespace SuperPolyChar2.Part53AdmissibleU3Assembly
open Polynomial Finset Filter Char2Chowla.Part27a1
open Part53HayesBinary Part53ArithmeticBoxes Part53BoxParseval
open Part53MixedActualAssembly Part53U3CorrelationNormalization
open Part53ActualU3Twins Part53TwinNormalizationTransfer
open Part53FixedRoughBinPrime (Population)
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 850000

abbrev F := ZMod 2

def tailEmbedding (n : ℕ) : Digits n ↪ F[X] :=
  ⟨tail,fun x y h => funext (fun i => by rw [←tail_coeff x i,h,tail_coeff y i])⟩

def freeCoeffs (n : ℕ) (h : F[X]) : Digits n := fun i => h.coeff i.val

@[simp] theorem freeCoeffs_tail {n : ℕ} (x : Digits n) :
    freeCoeffs n (tail x)=x := funext (tail_coeff x)

theorem admissible_quarter {n : ℕ} (hn : 2≤n) :
    (1/4:ℝ)*(Fintype.card (Digits n):ℝ) = (admissible n).card := by
  let M : F[X] := X*(X+1)
  have mx : (X+1:F[X]).Monic := monic_X_add_C 1
  have md : M.natDegree=2 := by
    rw [show M = (X:F[X])*(X+1) from rfl,
      (monic_X (R:=F)).natDegree_mul mx,natDegree_X,←map_one (C : F →+* F[X]),natDegree_X_add_C]
  have pm : M.Monic := (monic_X (R:=F)).mul mx
  have h := Part53TypicalSingularTail.free_shift_dvd_card pm (by omega : M.natDegree≤n)
  change (admissible n).card = 2^(n-M.natDegree) at h
  have card : Fintype.card (Digits n)=2^n := by simp [Digits,ZMod.card]
  rw [h,md,card,Nat.cast_pow,Nat.cast_pow]
  norm_num only [Nat.cast_ofNat]
  rw [show (2:ℝ)^n=(2:ℝ)^(n-2)*2^2 by rw [←pow_add,Nat.sub_add_cancel hn]]
  ring

def scaledActual (s : Population) (n : ℕ) (x : Digits n) : ℝ :=
  (n:ℝ)^2 * correlation (primeProfile n) (roughProfile s n) x

def scaledBox (W : ℕ → F[X]) (height : ℕ → ℕ) (s : Population)
    (n : ℕ) (x : Digits n) : ℝ :=
  if k : height n≤n then
    (n:ℝ)^2 * average (boxMap (W n) k).ker
      (correlation (primeProfile n) (roughProfile s n)) x
  else 0

theorem scaledActual_eq (s : Population) (n : ℕ) (x : Digits n) :
    scaledActual s n x = shiftedProfile s n (tail x)/powerScale n := by
  unfold scaledActual powerScale
  rw [correlation_eq_shiftedProfile]
  rw [div_div_eq_mul_div]
  ring


theorem scaledBox_eq_pairBin (W : ℕ → F[X]) (height : ℕ → ℕ) (s : Population)
    {n : ℕ} (hn : height n≤n) (hm : (W n).Monic)
    (size : (W n).natDegree+height n≤n) (x : Digits n) :
    scaledBox W height s n x =
      (n:ℝ)^2 * Part53U3BinMain.actualPairBin (boxMap (W n) hn x) s n /
        ((2:ℝ)^n * (2:ℝ)^(n-height n-(W n).natDegree)) := by
  unfold scaledBox
  rw [dite_eq_left hn,average_correlation_eq_pairBin hm size hn,mul_div_assoc]

theorem scaled_variance_identity (W : ℕ → F[X]) (height : ℕ → ℕ) (s : Population)
    {n : ℕ} (hn : height n≤n) :
    (∑ x : Digits n,(scaledActual s n x-scaledBox W height s n x)^2) /
      (Fintype.card (Digits n):ℝ) =
    (n:ℝ)^4 * ((∑ x : Digits n,
      (correlation (primeProfile n) (roughProfile s n) x -
        average (boxMap (W n) hn).ker (correlation (primeProfile n) (roughProfile s n)) x)^2) /
      (Fintype.card (Digits n):ℝ)) := by
  unfold scaledActual scaledBox
  simp only [dite_eq_left hn]
  rw [←mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro x _
  ring
/-- Actual binary twins, normalized by a nonvanishing moving singular
factor, from mean-square variance and uniform principal errors for the two
actual Walsh profiles. The square diagonal is discharged unconditionally. -/
theorem twins_of_actual_box_estimates
    (W : ℕ → F[X]) (height : ℕ → ℕ) (sigma : (n : ℕ) → Digits n → ℝ)
    (eR eM : ℕ → ℝ) {c : ℝ} (cp : 0<c)
    (lower : ∀ᶠ n in atTop, ∀ x ∈ admissible n, c ≤ sigma n x)
    (vR : Tendsto (fun n : ℕ => (∑ x : Digits n,
        (scaledActual .rough n x-scaledBox W height .rough n x)^2) /
      (Fintype.card (Digits n):ℝ)) atTop (𝓝 0))
    (vM : Tendsto (fun n : ℕ => (∑ x : Digits n,
        (scaledActual .moebius n x-scaledBox W height .moebius n x)^2) /
      (Fintype.card (Digits n):ℝ)) atTop (𝓝 0))
    (eR0 : Tendsto eR atTop (𝓝 0)) (eM0 : Tendsto eM atTop (𝓝 0))
    (uR : ∀ᶠ n in atTop, ∀ x ∈ admissible n,
      |scaledBox W height .rough n x-(1+Real.log 2)*sigma n x| ≤ eR n)
    (uM : ∀ᶠ n in atTop, ∀ x ∈ admissible n,
      |scaledBox W height .moebius n x-(-(1-Real.log 2))*sigma n x| ≤ eM n) :
    InProbOne admissible (fun n x => twins n x/(powerScale n*sigma n x)) := by
  let U (n : ℕ) : Finset F[X] := (univ : Finset (Digits n)).map (tailEmbedding n)
  let S (n : ℕ) : Finset F[X] := (admissible n).map (tailEmbedding n)
  let Sc (n : ℕ) (h : F[X]) := powerScale n * sigma n (freeCoeffs n h)
  let d (n : ℕ) := c*powerScale n
  let boxR (n : ℕ) (h : F[X]) := scaledBox W height .rough n (freeCoeffs n h)/c
  let boxM (n : ℕ) (h : F[X]) := scaledBox W height .moebius n (freeCoeffs n h)/c
  have lo : ∀ᶠ n : ℕ in atTop, c*(qK F:ℝ)^n/(n:ℝ)^2 ≤ d n := by
    apply Eventually.of_forall
    intro n
    simp [d,powerScale,qK,F,ZMod.card,mul_div_assoc]
  have classLower : ∀ᶠ n in atTop, ∀ h ∈ S n, d n ≤ Sc n h := by
    filter_upwards [lower] with n hn h hh
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hh
    change c*powerScale n ≤ powerScale n * sigma n (freeCoeffs n (tail x))
    rw [freeCoeffs_tail]
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (hn x hx) (by unfold powerScale; positivity)
  have ok : ∀ᶠ n : ℕ in atTop, ∀ h∈S n,h=0 ∨ h.natDegree<n := by
    apply Eventually.of_forall
    intro n h hh
    obtain ⟨x,_,rfl⟩ := mem_map.mp hh
    exact freeShift_degree x
  have hS : ∀ᶠ n in atTop, S n ⊆ U n ∧ (1/4:ℝ)*((U n).card:ℝ) ≤ (S n).card := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    refine ⟨map_subset_map.mpr (subset_univ _),?_⟩
    dsimp only [U,S]
    rw [card_map,card_map,card_univ,admissible_quarter hn]
  have bR : Tendsto (fun n => (∑ h ∈ U n,
      ((roughShift n h).card/d n-boxR n h)^2)/((U n).card:ℝ)) atTop (𝓝 0) := by
    have v := vR.div_const (c^2)
    rw [zero_div] at v
    refine v.congr ?_
    intro n
    simp only [U,sum_map,card_map,card_univ,boxR,d]
    change _ = (∑ x : Digits n,
      ((roughShift n (tail x)).card/(c*powerScale n)-scaledBox W height .rough n
        (freeCoeffs n (tail x))/c)^2)/(Fintype.card (Digits n):ℝ)
    simp only [freeCoeffs_tail,scaledActual_eq,shiftedProfile_rough]
    simp only [mul_comm c (powerScale n),←div_div,←sub_div,div_pow,←sum_div]
    rw [div_div,div_div,mul_comm (c^2)]
  have bM : Tendsto (fun n => (∑ h ∈ U n,
      ((signedShift n h:ℝ)/d n-boxM n h)^2)/((U n).card:ℝ)) atTop (𝓝 0) := by
    have v := vM.div_const (c^2)
    rw [zero_div] at v
    refine v.congr ?_
    intro n
    simp only [U,sum_map,card_map,card_univ,boxM,d]
    change _ = (∑ x : Digits n,
      ((signedShift n (tail x):ℝ)/(c*powerScale n)-scaledBox W height .moebius n
        (freeCoeffs n (tail x))/c)^2)/(Fintype.card (Digits n):ℝ)
    simp only [freeCoeffs_tail,scaledActual_eq,shiftedProfile_mobius]
    simp only [mul_comm c (powerScale n),←div_div,←sub_div,div_pow,←sum_div]
    rw [div_div,div_div,mul_comm (c^2)]
  have pR : ∀ᶠ n in atTop, ∀ h ∈ S n,
      |boxR n h-(1+Real.log 2)*Sc n h/d n| ≤ eR n/c := by
    filter_upwards [uR,eventually_gt_atTop (0:ℕ)] with n hn hp h hh
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hh
    have p : powerScale n ≠ 0 := by unfold powerScale; positivity
    change |scaledBox W height .rough n (freeCoeffs n (tail x))/c-
      (1+Real.log 2)*(powerScale n*sigma n (freeCoeffs n (tail x)))/(c*powerScale n)| ≤ eR n/c
    rw [freeCoeffs_tail,show (1+Real.log 2)*(powerScale n*sigma n x)/(c*powerScale n) =
        ((1+Real.log 2)*sigma n x)/c by field_simp]
    rw [←sub_div,abs_div,abs_of_pos cp]
    exact div_le_div_of_nonneg_right (hn x hx) cp.le
  have pM : ∀ᶠ n in atTop, ∀ h ∈ S n,
      |boxM n h-(-(1-Real.log 2))*Sc n h/d n| ≤ eM n/c := by
    filter_upwards [uM,eventually_gt_atTop (0:ℕ)] with n hn hp h hh
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hh
    have p : powerScale n ≠ 0 := by unfold powerScale; positivity
    change |scaledBox W height .moebius n (freeCoeffs n (tail x))/c-
      (-(1-Real.log 2))*(powerScale n*sigma n (freeCoeffs n (tail x)))/(c*powerScale n)| ≤ eM n/c
    rw [freeCoeffs_tail,show (-(1-Real.log 2))*(powerScale n*sigma n x)/(c*powerScale n) =
        (-(1-Real.log 2))*sigma n x/c by field_simp]
    rw [←sub_div,abs_div,abs_of_pos cp]
    exact div_le_div_of_nonneg_right (hn x hx) cp.le
  intro ε hε
  have res := actual_twin_density_of_box_errors U S boxR boxM Sc d (fun n => eR n/c) (fun n => eM n/c)
    (show (0:ℝ)<1/4 by norm_num) cp hε lo classLower ok hS
    bR bM (by simpa using eR0.div_const c) (by simpa using eM0.div_const c) pR pM
  refine res.congr ?_
  intro n
  let P (h : F[X]) : Prop :=
    ε < |((twinShift n h).card:ℝ)/(powerScale n*sigma n (freeCoeffs n h))-1|
  let Q (x : Digits n) : Prop :=
    ε < |((twinShift n (tail x)).card:ℝ)/(powerScale n*sigma n x)-1|
  have E : ((admissible n).map (tailEmbedding n)).filter P =
      ((admissible n).filter Q).map (tailEmbedding n) := by
    rw [filter_map]
    apply congrArg (fun t : Finset (Digits n) => t.map (tailEmbedding n))
    apply Finset.filter_congr
    intro x _
    change (ε < |((twinShift n (tail x)).card:ℝ)/
      (powerScale n*sigma n (freeCoeffs n (tail x)))-1|) ↔
      (ε < |((twinShift n (tail x)).card:ℝ)/(powerScale n*sigma n x)-1|)
    rw [freeCoeffs_tail]
  change ((Finset.filter P ((admissible n).map (tailEmbedding n))).card:ℝ) /
        (((admissible n).map (tailEmbedding n)).card:ℝ) =
      (((admissible n).filter Q).card:ℝ)/((admissible n).card:ℝ)
  rw [E,card_map,card_map]

end
end SuperPolyChar2.Part53AdmissibleU3Assembly
#print axioms SuperPolyChar2.Part53AdmissibleU3Assembly.twins_of_actual_box_estimates
