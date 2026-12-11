import SuperPolyChar2.Part53MovingSingularBridge
import SuperPolyChar2.Part53ActualU3Twins
import SuperPolyChar2.Part46m2PrimeNormalization

/-! # Transfer from the moving binary twin scale to the full finite one -/
namespace SuperPolyChar2.Part53TwinNormalizationTransfer
open Filter Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part53MovingSingularBridge Part53ArithmeticBoxes Part53HayesBinary Part53MovingBoxes
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 850000

section Transfer
variable {α : ℕ → Type*} [∀ n, DecidableEq (α n)]

def failures (A : ∀ n, Finset (α n)) (f : ∀ n, α n → ℝ) (ε : ℝ) (n : ℕ) : ℝ :=
  ((A n).filter (fun x => ε < |f n x-1|)).card / ((A n).card:ℝ)

def InProbOne (A : ∀ n, Finset (α n)) (f : ∀ n, α n → ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → Tendsto (failures A f ε) atTop (𝓝 0)

private theorem close_div {u v d : ℝ} (d0 : 0≤d) (d2 : d≤1/2)
    (hu : |u-1|≤d) (hv : |v-1|≤d) : |u/v-1|≤4*d := by
  have v2 : (1/2:ℝ)≤v := by linarith [(abs_le.mp hv).1]
  have v0 : 0<v := by linarith
  rw [show u/v-1=((u-1)-(v-1))/v by field_simp; ring,abs_div,abs_of_pos v0]
  apply (div_le_iff₀ v0).mpr
  have H := (abs_sub (u-1) (v-1)).trans (add_le_add hu hv)
  nlinarith only [H,mul_le_mul_of_nonneg_left v2 d0]

/-- The finite-event quotient argument requires nonzero middle scale only
on the eventually relevant admissible set. -/
theorem inProbOne_transfer (A : ∀ n, Finset (α n))
    (F M T : ∀ n, α n → ℝ)
    (middle_ne : ∀ᶠ n in atTop, ∀ x ∈ A n, M n x≠0)
    (left : InProbOne A (fun n x => F n x/M n x))
    (right : InProbOne A (fun n x => T n x/M n x)) :
    InProbOne A (fun n x => F n x/T n x) := by
  intro ε ε0
  let d := min (1/2:ℝ) (ε/4)
  have d0 : 0<d := lt_min (by norm_num) (by positivity)
  have d2 : d≤1/2 := min_le_left _ _
  have de : 4*d≤ε := by linarith only [min_le_right (1/2:ℝ) (ε/4)]
  let b (n : ℕ) := (A n).filter (fun x => ε < |F n x/T n x-1|)
  let l (n : ℕ) := (A n).filter (fun x => d < |F n x/M n x-1|)
  let r (n : ℕ) := (A n).filter (fun x => d < |T n x/M n x-1|)
  have H := (left d d0).add (right d d0)
  simp only [add_zero] at H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) ?_
  filter_upwards [middle_ne] with n mn
  have subset : b n ⊆ l n ∪ r n := by
    intro x hx
    have A0 := (mem_filter.mp hx).1
    by_cases L : d < |F n x/M n x-1|
    · exact mem_union_left _ (mem_filter.mpr ⟨A0,L⟩)
    by_cases R : d < |T n x/M n x-1|
    · exact mem_union_right _ (mem_filter.mpr ⟨A0,R⟩)
    have mne := mn x A0
    have HC := close_div d0.le d2 (le_of_not_gt L) (le_of_not_gt R)
    have tne : T n x≠0 := by
      intro z
      rw [z,zero_div,zero_sub,abs_neg,abs_one] at R
      exact R (d2.trans_lt (by norm_num))
    have eq : (F n x/M n x)/(T n x/M n x)=F n x/T n x := by
      field_simp
    rw [eq] at HC
    exact ((not_lt_of_ge (HC.trans de)) (mem_filter.mp hx).2).elim
  have card : (b n).card≤(l n).card+(r n).card :=
    (Finset.card_le_card subset).trans (card_union_le _ _)
  change (b n).card/((A n).card:ℝ) ≤
    (l n).card/((A n).card:ℝ)+(r n).card/((A n).card:ℝ)
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card) (Nat.cast_nonneg _)

omit [∀ n, DecidableEq (α n)] in
/-- A scalar sequence tending to one is constant in the shift coordinate
and therefore tends to one in each such empirical probability space. -/
theorem scalar_inProbOne (A : ∀ n, Finset (α n)) (c : ℕ → ℝ)
    (hc : Tendsto c atTop (𝓝 1)) : InProbOne A (fun n _ => c n) := by
  intro ε ε0
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(Metric.tendsto_nhds.mp hc) ε ε0] with n hn
  rw [Real.dist_eq] at hn
  unfold failures
  have E : (A n).filter (fun _ => ε < |c n-1|)=∅ := by
    ext x
    simp [not_lt_of_ge hn.le]
  rw [E,card_empty,Nat.cast_zero,zero_div]

end Transfer

def admissible (n : ℕ) : Finset (Digits n) :=
  univ.filter (fun x => (X*(X+1):B[X]) ∣ tail x)

def twins (n : ℕ) (x : Digits n) : ℝ :=
  (Part53ActualU3Twins.twinShift n (tail x)).card

def powerScale (n : ℕ) : ℝ := (2:ℝ)^n/(n:ℝ)^2

def primeScale (n : ℕ) : ℝ := (Iq B n:ℝ)/(n:ℝ)

def movingScale (w height : ℕ → ℕ) (m : ∀ n, ↥(passed n (w n)) → ℕ)
    (n : ℕ) (x : Digits n) : ℝ :=
  powerScale n * actualMultiplier (passed n (w n)) (m n) (passed_monic n (w n)) (height n) (tail x)

def fullScale (n : ℕ) (x : Digits n) : ℝ :=
  powerScale n * singularTail (full n) (tail x)

def fullPrimeScale (n : ℕ) (x : Digits n) : ℝ :=
  primeScale n * singularTail (full n) (tail x)

/-- Actual twin count at the full truncated singular scale, conditional
only on convergence of the actual count at its moving scale. -/
theorem actual_twins_full_of_moving (w height : ℕ → ℕ)
    (wlim : Tendsto w atTop atTop) (m : ∀ n, ↥(passed n (w n)) → ℕ)
    (moving_input : InProbOne admissible
      (fun n x => twins n x/movingScale w height m n x)) :
    InProbOne admissible (fun n x => twins n x/fullScale n x) := by
  refine inProbOne_transfer admissible twins (movingScale w height m) fullScale ?_ moving_input ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    intro x hx
    have adm : (X*(X+1):B[X]) ∣ tail x := (mem_filter.mp hx).2
    have B := actualMultiplier_admissible_lower (passed n (w n)) (m n)
      (passed_monic n (w n)) (passed_irreducible n (w n)) (height n) adm
    have sp : 0<powerScale n := by unfold powerScale; positivity
    exact (mul_pos sp (by linarith)).ne'
  · intro ε ε0
    have H := binary_moving_relative_tendsto w height wlim m ε0
    apply H.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have s0 : powerScale n≠0 := by unfold powerScale; positivity
    unfold failures fullScale movingScale
    simp only [mul_div_mul_left _ _ s0,admissible]

private theorem full_positive (n : ℕ) (x : Digits n) (hx : x∈admissible n) :
    0 < singularTail (full n) (tail x) := by
  have adm : (X*(X+1):B[X]) ∣ tail x := (mem_filter.mp hx).2
  have pm (P : B[X]) (hp : P∈full n) := (Part53FixedRoughBinPrime.mem_primesUpTo.mp hp).1
  have pi (P : B[X]) (hp : P∈full n) := (Part53FixedRoughBinPrime.mem_primesUpTo.mp hp).2.1
  have B := actualMultiplier_admissible_lower (full n) (fun _ => 0) pm pi 0 adm
  rw [actualMultiplier_eq_singular _ _ pm pi] at B
  linarith

/-- The prime-normalization factor comes from the elementary Gauss
divisor identity, and is not an additional distribution hypothesis. -/
theorem primeScale_div_powerScale :
    Tendsto (fun n => primeScale n/powerScale n) atTop (𝓝 1) := by
  have H := Part46m2.prime_ratio_one B
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have n0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  unfold qK primeScale powerScale
  norm_num [ZMod.card]
  field_simp

/-- The same actual twin conclusion with Iq(n)/n in place of q^n/n². -/
theorem actual_twins_prime_normalized_of_moving (w height : ℕ → ℕ)
    (wlim : Tendsto w atTop atTop) (m : ∀ n, ↥(passed n (w n)) → ℕ)
    (moving_input : InProbOne admissible
      (fun n x => twins n x/movingScale w height m n x)) :
    InProbOne admissible (fun n x => twins n x/fullPrimeScale n x) := by
  refine inProbOne_transfer admissible twins fullScale fullPrimeScale ?_
    (actual_twins_full_of_moving w height wlim m moving_input) ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    intro x hx
    have sp : 0<powerScale n := by unfold powerScale; positivity
    exact (mul_pos sp (full_positive n x hx)).ne'
  · intro ε ε0
    have H := scalar_inProbOne admissible _ primeScale_div_powerScale ε ε0
    apply H.congr'
    filter_upwards [] with n
    unfold failures
    have E :
        (admissible n).filter (fun _ => ε < |primeScale n/powerScale n-1|) =
        (admissible n).filter (fun x => ε < |fullPrimeScale n x/fullScale n x-1|) := by
      ext x
      simp only [mem_filter]
      by_cases hx : x∈admissible n
      · unfold fullPrimeScale fullScale
        rw [mul_div_mul_right _ _ (full_positive n x hx).ne']
      · simp [hx]
    rw [E]

end
end SuperPolyChar2.Part53TwinNormalizationTransfer
#print axioms SuperPolyChar2.Part53TwinNormalizationTransfer.inProbOne_transfer
#print axioms SuperPolyChar2.Part53TwinNormalizationTransfer.actual_twins_full_of_moving
#print axioms SuperPolyChar2.Part53TwinNormalizationTransfer.actual_twins_prime_normalized_of_moving

