import SuperPolyChar2.Part52FiniteNumerator
import SuperPolyChar2.Part52StripLimit
import SuperPolyChar2.Part52DyadicSigned
import SuperPolyChar2.Part52TypeIPrimeScale

/-! # Normalized assembly of the finite signed estimate -/
namespace SuperPolyChar2.Part52SignedAssembly
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46g Part49a Part52PrimeSieveError Part52LocalDensity
open Part52DyadicBrackets Part52DyadicCoefficients Part52DyadicPrimeGap
open Part52DyadicSigned Part52DyadicDenominator Part52ActualInputRows
open Part52RealFractionalSieve Part52PrimeStripTuples
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def scale (K : Type*) [Field K] [Fintype K] (z n : ℕ) : ℝ :=
  (z:ℝ)/(Iq K n:ℝ)

set_option maxHeartbeats 1500000 in
theorem assemble {h : K[X]} (h0 : h≠0) (f : K[X]→ℝ)
    (hf : ∀ F, |f F|≤1) (u z k d b y R T : ℕ→ℕ)
    (roomPrime : ∀ᶠ n in atTop, 6*R n≤n)
    (dGrow : Tendsto d atTop atTop)
    (schedule : ∀ᶠ n in atTop,
      max 2 (h.natDegree+1)≤ z n ∧ z n≤u n ∧ z n<b n ∧
      b n≤y n ∧ n<3*(y n+1) ∧ n<4*b n ∧ 3*b n≤n ∧ 2*y n<n ∧
      0<R n ∧ 0<T n ∧ 4*(d n+2)*z n≤R n ∧
      4*(k n+2)*u n+4*(d n+2)*z n≤n-y n ∧ 6*R n≤b n ∧
      gapRate (d n)≤1)
    (budget : ∀ᶠ n in atTop, ∀ m∈Icc (b n) n,
      scaledBudget K (R n) (T n) m≤(qK K:ℝ)^m/(z n:ℝ))
    (width₂ : Tendsto (fun n => ((n/2-y n:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 0))
    (width₃ : Tendsto (fun n => ((n-3*b n+1:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 0))
    (E : ℕ→ℝ)
    (tie : let w := fun n (F : K[X]) => f (F+h)*actual h (z n) (deep (d n)) (F+h)
     ∀ᶠ n in atTop, |sieveRow (w n) n (b n) (y n) -
       (roughRow (w n) n (u n+1)-markedRow (w n) n (u n+1) (b n) (y n)-
        ∑ j∈Ico (u n+1) (b n),weightedPrimeSum (w n) n j+
        markedShort (w n) n (u n+1) (b n) (y n))|≤E n)
    (rows : let w := fun n (F : K[X]) => f (F+h)*actual h (z n) (deep (d n)) (F+h)
     Tendsto (fun n => (|replacedRow (w n) n (u n) (k n)|+
       |replacedMarkedRow (w n) n (u n) (k n) (b n) (y n)|+
       |∑ j∈Ico (u n+1) (b n),weightedPrimeSum (w n) n j|+
       |markedShort (w n) n (u n+1) (b n) (y n)|+E n+
       5*((qK K:ℝ)^n*loss h (u n) (z n) (k n) (d n)))*scale K (z n) n)
        atTop (𝓝 0)) :
    Tendsto (fun n => roughSigned f h n (z n)/(roughPrimeCount h n (z n):ℝ))
      atTop (𝓝 0) := by
  let w := fun n (F : K[X]) => f (F+h)*actual h (z n) (deep (d n)) (F+h)
  let row n := |replacedRow (w n) n (u n) (k n)|+
       |replacedMarkedRow (w n) n (u n) (k n) (b n) (y n)|+
       |∑ j∈Ico (u n+1) (b n),weightedPrimeSum (w n) n j|+
       |markedShort (w n) n (u n+1) (b n) (y n)|+E n+
       5*((qK K:ℝ)^n*loss h (u n) (z n) (k n) (d n))
  let W₂ (n : ℕ) : ℝ := (n/2-y n:ℕ)
  let W₃ (n : ℕ) : ℝ := (n-3*b n+1:ℕ)
  let S₂ n := W₂ n*(4*stripConstant h)*(qK K:ℝ)^n/((n:ℝ)^2*(z n:ℝ))
  let S₃ n := W₃ n^2*(48*stripConstant h)*(qK K:ℝ)^n/((n:ℝ)^3*(z n:ℝ))
  have Z := schedule.mono fun _ H => H.1
  have Zp : ∀ᶠ n in atTop, 0<z n := Z.mono fun _ H => by omega
  have C0 : 0≤ stripConstant h := by unfold stripConstant; positivity
  have H₂ := Part52StripLimit.normalized_strip_tendsto (K:=K) 1 (by decide) z W₂ S₂
    (4*stripConstant h) (by positivity) Zp (Eventually.of_forall fun n => by unfold W₂; positivity)
    width₂ (Eventually.of_forall fun n => by unfold S₂ W₂; positivity)
    (Eventually.of_forall fun n => by simp only [S₂,pow_one,Nat.reduceAdd,le_refl])
  have H₃ := Part52StripLimit.normalized_strip_tendsto (K:=K) 2 (by decide) z W₃ S₃
    (48*stripConstant h) (by positivity) Zp (Eventually.of_forall fun n => by unfold W₃; positivity)
    width₃ (Eventually.of_forall fun n => by unfold S₃ W₃; positivity)
    (Eventually.of_forall fun n => by simp only [S₃,Nat.reduceAdd,le_refl])
  have A : Tendsto (fun n => (row n+S₂ n+S₃ n)*scale K (z n) n) atTop (𝓝 0) := by
    change Tendsto (fun n => row n*scale K (z n) n) atTop (𝓝 0) at rows
    simpa only [scale, add_mul, mul_div_assoc, add_zero] using (rows.add H₂).add H₃
  apply normalized_of_upper h0 f hf R z d (schedule.mono fun _ H => H.2.2.2.2.2.2.2.2.1)
    roomPrime (schedule.mono fun _ H => H.2.2.2.2.2.2.2.2.2.2.1) Z
    (schedule.mono fun _ H => by have := H.2.2.1; have := H.2.2.2.2.2.2.1; omega) dGrow
  simp only [mul_div_assoc]
  change Tendsto (fun n => |upperSigned f h n (z n) (d n)| * scale K (z n) n) atTop (𝓝 0)
  apply squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (abs_nonneg _) (by unfold scale; positivity)) _ A
  filter_upwards [schedule,budget,tie] with n H B J
  obtain ⟨hz,zu,zb,by',n3,n4,b3,y2,rp,tp,sup,size,room,g⟩ := H
  have hw (F : K[X]) : |w n F|≤actual h (z n) (deep (d n)) (F+h) := by
    have nn : 0≤actual h (z n) (deep (d n)) (F+h) :=
      (show (0:ℝ)≤ ite (∀ Q∈densityPrimes h (z n),¬Q∣F+h) 1 0 from by split <;> norm_num).trans
        (actual_bracket h (z n) (d n) (F+h)).2
    exact (by
      unfold w
      rw [abs_mul,abs_of_nonneg nn]
      exact mul_le_of_le_one_left nn (hf _))
  have V := Part52FiniteNumerator.numerator n (u n) (z n) (k n) (d n) (b n) (y n)
    (R n) (T n) h0 hz zu zb by' n3 n4 b3 y2 rp tp sup size room g B (w n) hw J
  apply mul_le_mul_of_nonneg_right _ (by unfold scale; positivity)
  change |∑ P∈monicIrredFinsetK K n,w n P|≤row n+S₂ n+S₃ n
  apply V.trans_eq
  unfold row S₂ S₃ W₂ W₃
  ring

end SuperPolyChar2.Part52SignedAssembly
#print axioms SuperPolyChar2.Part52SignedAssembly.assemble

