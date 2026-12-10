import SuperPolyChar2.Part39wOutputStrata
import SuperPolyChar2.Part39wMovingLiouvilleClasses
import SuperPolyChar2.Part37kGcdRankinTail
import SuperPolyChar2.Part40dMovingBilinearClosure
import SuperPolyChar2.Part39yStratumAffineKernel
import SuperPolyChar2.Part40aAffineLiouvilleKernel

/-! # Uniform complex Type II estimates from cancellation in occupied output layers -/

namespace SuperPolyChar2.Part40e

open Polynomial Filter Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2D
open SuperPolyChar2.Part39a SuperPolyChar2.Part37h SuperPolyChar2.Part37k SuperPolyChar2.Part39w
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

/-- Input estimate over every recentered monic space of an occupied layer.
The fixed short-slope cutoff is shared by the Möbius and Liouville estimates. -/
def LayerPair (f : K[X]→ℤ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, B ≤ A/(80000*(effectiveRows K 2+1)) →
    ∀ h : K[X], h≠0 → h.natDegree ≤ A+B → ∀ s ≤ classCut K A/2, ∀ u : K, u≠0 →
      ∀ i j : MonicDegK K B, i≠j → ¬ exceptSlope h (classCut K A / 2) i.1 →
      ¬ exceptSlope h (classCut K A / 2) j.1 → ∀ a₀ : MonicDegK K A,
      inOutputLayer i.1 h A B s u a₀.1 → inOutputLayer j.1 h A B s u a₀.1 →
      |wAvg (fun G : MonicDegK K (A-s) =>
        let x := a₀.1+Polynomial.C u*(G.1-X^(A-s))
        (f (i.1*x+h):ℝ)*(f (j.1*x+h):ℝ))| ≤ Real.exp (-c*Real.sqrt A)

/-- Normalized complex sum over the two full monic sets. -/
noncomputable def layerShiftSum (f : K[X]→ℤ) (h : K[X]) (A B : ℕ) (α β : K[X]→ℂ) :=
  (∑ x : MonicDegK K A, ∑ y : MonicDegK K B, α x.1*β y.1*(f (y.1*x.1+h):ℂ)) /
      ((qK K:ℂ)^A*(qK K:ℂ)^B)

/-- Taking the square root of the diagonal and the combined non-diagonal
error keeps the short-variable decay at the exponent one half. -/
private theorem sqrt_split {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : z ≤ x^2+y^2) : Real.sqrt z ≤ x+y := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith [mul_nonneg hx hy]

/-- Uniform real and complex weight transfer, retaining the explicit short-variable
diagonal and a stretched-exponential bound for every other term. -/
theorem output_typeII_of_layer_pair (f : K[X]→ℤ) (hf : ∀ F, |f F| ≤ 1) (hp : LayerPair f)
    (M : ℝ) (hM : 0<M) (hcut : ∀ᶠ A : ℕ in atTop, let t := classCut K A/2
      A.sqrt.sqrt ≤ t ∧ Real.sqrt A ≤ M*t) :
    ∃ C : ℝ, 0<C ∧ ∃ c : ℝ, 0<c ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ,
      B≤A/(80000*(effectiveRows K 2+1)) →
      ∀ h : K[X], h≠0 → h.natDegree≤A+B → ∀ α β : K[X]→ℂ,
      (∀ x, ‖α x‖≤1) → (∀ b, ‖β b‖≤1) →
      ‖layerShiftSum f h A B α β‖ ≤ C*(1/Real.sqrt ((qK K:ℝ)^B)+Real.exp (-c*Real.sqrt A)) := by
  obtain ⟨v,hv,H⟩ := hp
  let κ := Real.log (9/8:ℝ)/2
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let z := min v (min (κ/M) (Real.log 2))
  have hz : 0 < z := lt_min hv (lt_min (div_pos hκ hM) (Real.log_pos (by norm_num)))
  let q : ℝ := qK K
  have hq : 2 ≤ q := qK_cast_ge_two (K:=K)
  have hq1 : 1 < Real.sqrt q := by nlinarith [Real.sq_sqrt (by linarith : 0≤q),Real.sqrt_nonneg q]
  let D := q/(1 - 1/Real.sqrt q)
  have hD : 0 < D := div_pos (by linarith) (sub_pos.mpr ((div_lt_one (by positivity)).mpr hq1))
  refine ⟨4*(D*(Real.sqrt 5+1)+1),by positivity,z/2,by positivity,?_⟩
  filter_upwards [H,hcut,cut_bounds (K:=K),exceptional_slope_density (K:=K),eventually_ge_atTop 64] with A hA hc hcuts hrare _h64
  intro B hB h h0 hd α β hα hβ
  let T := classCut K A/2
  let bad := fun b : MonicDegK K B => exceptSlope h T b.1
  let E := Real.exp (-v*Real.sqrt A)
  let t := Real.exp (-(z/2)*Real.sqrt A)
  let d := 1/Real.sqrt (q^B)
  have hba : B ≤ A := hB.trans (Nat.div_le_self ..)
  have htail := hrare B T hc.1 h h0 (by omega)
  have hr : z*Real.sqrt A ≤ κ*T := by
    have hzM : z*M ≤ κ := (le_div_iff₀ hM).mp ((min_le_right ..).trans (min_le_left ..))
    calc _ ≤ z*(M*T) := mul_le_mul_of_nonneg_left hc.2 hz.le
         _ = (z*M)*T := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hzM (by positivity)
  have hsmall := Real.exp_le_exp.mpr (show -κ*T ≤ -z*Real.sqrt A by linarith only [hr])
  have hvz : z ≤ v := min_le_left .. 
  have hE : E ≤ Real.exp (-z*Real.sqrt A) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hvz) (Real.sqrt_nonneg _))
  have hgram := complex_output_bilinear_transfer (show T ≤ A by dsimp only [T]; have := hcuts.1; omega) h (fun x b => (f (b*x+h):ℝ))
    (fun x b => by exact_mod_cast hf (b*x+h)) (fun x => α x.1) (fun y => β y.1)
    (fun x => hα _) (fun y => hβ _) bad E (Real.exp_nonneg _)
    (fun x i => (Polynomial.degree_add_le ..).trans (max_le (by
      rw [Polynomial.degree_mul,Polynomial.degree_eq_natDegree x.2.1.ne_zero,
        Polynomial.degree_eq_natDegree i.2.1.ne_zero,i.2.2,x.2.2]; norm_cast; omega)
      (Polynomial.degree_le_natDegree.trans (by exact_mod_cast hd))))
    (hA B hB h h0 hd)
  have hsq : t^2 = Real.exp (-z*Real.sqrt A) := by
    dsimp only [t]; rw [←Real.exp_nat_mul]; congr 1; push_cast; ring
  have hds : d^2=1/q^B := by dsimp [d]; rw [div_pow,one_pow,Real.sq_sqrt (by positivity)]
  have hbad := htail.trans (mul_le_mul_of_nonneg_left hsmall (by norm_num : (0:ℝ)≤2))
  change ((univ.filter bad).card:ℝ)/q^B ≤ 2*Real.exp (-z*Real.sqrt A) at hbad
  have harg : E+1/q^B+2*((univ.filter bad).card:ℝ)/q^B ≤ d^2+(Real.sqrt 5*t)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤5),hsq,hds,mul_div_assoc]
    linarith only [hbad,hE]
  have hroot := sqrt_split (x:=d) (y:=Real.sqrt 5*t) (by dsimp [d]; positivity) (by dsimp [t]; positivity) harg
  have hdeep : 1/q^T ≤ t := by
    have hκlog : κ ≤ Real.log q := by
      have hh := Real.log_le_log (by norm_num : (0:ℝ)<9/8) (show 9/8 ≤ q by linarith)
      dsimp only [κ]
      linarith [Real.log_nonneg (show (1:ℝ) ≤ 9/8 by norm_num)]
    have hrel := mul_le_mul_of_nonneg_right hκlog (Nat.cast_nonneg T)
    rw [one_div,←Real.exp_log (by positivity : 0<q^T),←Real.exp_neg,Real.log_pow]
    exact Real.exp_le_exp.mpr (by nlinarith only [hr,hrel,mul_nonneg hz.le (Real.sqrt_nonneg (A:ℝ))])
  have hratio : q*Real.sqrt (E+1/q^B+2*((univ.filter bad).card:ℝ)/q^B)/(1-1/Real.sqrt q) ≤ D*(d+Real.sqrt 5*t) := by
    rw [show q*Real.sqrt (E+1/q^B+2*((univ.filter bad).card:ℝ)/q^B)/(1-1/Real.sqrt q) =
        D*Real.sqrt (E+1/q^B+2*((univ.filter bad).card:ℝ)/q^B) by dsimp [D]; ring]
    exact mul_le_mul_of_nonneg_left hroot hD.le
  simp only [Complex.ofReal_intCast] at hgram
  change ‖layerShiftSum f h A B α β‖ ≤ _ at hgram
  refine hgram.trans ?_
  change 4*(q*Real.sqrt (E+1/q^B+2*((univ.filter bad).card:ℝ)/q^B)/(1-1/Real.sqrt q)+1/q^T) ≤
    4*(D*(Real.sqrt 5+1)+1)*(d+t)
  calc _ ≤ 4*(D*(d+Real.sqrt 5*t)+t) := by linarith only [hratio,hdeep]
       _ ≤ _ := by
         have hd0 : 0≤d := by dsimp [d]; positivity
         have ht0 : 0≤t := Real.exp_nonneg _
         nlinarith only [hd0,ht0,mul_nonneg hD.le hd0,mul_nonneg hD.le ht0,
           mul_nonneg (mul_nonneg hD.le (Real.sqrt_nonneg 5)) hd0]

end SuperPolyChar2.Part40e

namespace SuperPolyChar2.Part40e

open Polynomial Filter Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2D
open SuperPolyChar2.Part32d SuperPolyChar2.Part39a SuperPolyChar2.Part37h SuperPolyChar2.Part37k
open SuperPolyChar2.Part39w SuperPolyChar2.Part39s SuperPolyChar2.Part40d
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

private theorem mu_layer : LayerPair (muK (K:=K)) := by
  obtain ⟨v,hv,H⟩ := Part39y.output_layer_mobius_offdiag (K:=K)
  refine ⟨v,hv,?_⟩
  filter_upwards [H] with A hA
  intro B hb h h0 _hd
  apply hA B _ h h0
  have h₁ := (Nat.le_div_iff_mul_le (by positivity : 0<80000*(effectiveRows K 2+1))).mp hb
  apply (Nat.le_div_iff_mul_le (by positivity : 0<40000*(effectiveRows K 2+1))).mpr
  nlinarith only [h₁,Nat.zero_le (B*(effectiveRows K 2+1))]

private theorem lambda_layer : LayerPair (lambdaK (K:=K)) := by
  obtain ⟨v,hv,H⟩ := Part40a.lambda_output_layer_hoff_half_cut (K:=K)
  refine ⟨v,hv,?_⟩
  filter_upwards [H,cut_bounds (K:=K)] with A hA hc
  intro B hb h h0 _hd s hs u hu i j hij hi hj a₀ h₁ h₂
  have hB : 1 ≤ B := by
    by_contra! hn
    have hb0 : B=0 := by omega
    have hc1 : Fintype.card (MonicDegK K B)≤1 := by simp [card_monicDegK,hb0]
    exact hij ((Fintype.card_le_one_iff_subsingleton.mp hc1).elim i j)
  exact hA B hB hb h h0 s (by have := hc.1; omega) u hu i j hij (fun h => hi (Or.inr h))
    (fun h => hj (Or.inr h)) a₀ h₁ h₂

/-- All nonzero shifts through the critical output degree, uniformly in the
polynomial, short degree and complex weights. -/
def LowerShiftTypeII (f : K[X]→ℤ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∃ c : ℝ, 0<c ∧ ∀ᶠ A : ℕ in atTop, ∀ B≤A/(80000*(effectiveRows K 2+1)),
    ∀ h : K[X], h≠0 → h.natDegree≤A+B → ∀ α β : K[X]→ℂ,
    (∀ x, ‖α x‖≤1) → (∀ x, ‖β x‖≤1) →
    ‖weightedShift f h A B α β‖ ≤ C*(1/Real.sqrt ((qK K:ℝ)^B)+Real.exp (-c*Real.sqrt A))

private theorem lower_shift_of_layer (f : K[X]→ℤ) (hf : ∀ x, |f x| ≤ 1)
    (hp : LayerPair f) : LowerShiftTypeII f := by
  obtain ⟨C,hC,c,hc,H⟩ := output_typeII_of_layer_pair f hf hp
    (12000*((effectiveRows K 2:ℝ)+1)) (by positivity) (half_cut_bounds (K:=K))
  refine ⟨C,hC,c,hc,?_⟩
  filter_upwards [H] with A hA B hB h h0 hd α β hα hβ
  have hx := hA B hB h h0 hd α β hα hβ
  unfold weightedShift
  rw [complex_bilinear_eq_sum]
  simpa only [layerShiftSum,Complex.ofReal_intCast,card_monicDegK,Nat.cast_pow] using hx

theorem lower_mobius_typeII : LowerShiftTypeII (@muK K _) :=
  lower_shift_of_layer _ (fun x => abs_muK_le_one x) mu_layer

theorem lower_liouville_typeII : LowerShiftTypeII (@lambdaK K _) :=
  lower_shift_of_layer _ (fun x => by unfold lambdaK; split_ifs <;> simp [abs_pow]) lambda_layer

end SuperPolyChar2.Part40e
