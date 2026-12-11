import SuperPolyChar2.Part52SignedAssembly
import SuperPolyChar2.Part52JointLoss
import SuperPolyChar2.Part52ConcreteTie

/-! # Actual fractional tie and normalized joint replacement -/
namespace SuperPolyChar2.Part52ConcreteAssembly
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46g Part49a Part49c Part52PrimeSieveError Part52LocalDensity
open Part52DyadicBrackets Part52DyadicCoefficients Part52DyadicPrimeGap
open Part52DyadicSigned Part52DyadicDenominator Part52ActualInputRows
open Part52RealFractionalSieve Part52PrimeStripTuples Part52SignedAssembly
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 1700000 in
theorem assemble_concrete {h : K[X]} (h0 : h≠0) (f : K[X]→ℝ)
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
    (ties : ∀ᶠ n in atTop, R n+bvMargin (qK K) n≤u n+1 ∧ u n+1≤b n ∧ b n+y n≤n)
    (decay : Tendsto (fun n : ℕ => ((n:ℝ)/(u n:ℝ))*Part52JointBinBound.rate 4 (k n)) atTop (𝓝 0))
    (row1 : let w := fun n (F : K[X]) => f (F+h)*actual h (z n) (deep (d n)) (F+h)
     Tendsto (fun n => |replacedRow (w n) n (u n) (k n)| *scale K (z n) n) atTop (𝓝 0))
    (row2 : let w := fun n (F : K[X]) => f (F+h)*actual h (z n) (deep (d n)) (F+h)
     Tendsto (fun n => |replacedMarkedRow (w n) n (u n) (k n) (b n) (y n)| *scale K (z n) n) atTop (𝓝 0))
    (row3 : let w := fun n (F : K[X]) => f (F+h)*actual h (z n) (deep (d n)) (F+h)
     Tendsto (fun n => |∑ j∈Ico (u n+1) (b n),weightedPrimeSum (w n) n j| *scale K (z n) n) atTop (𝓝 0))
    (row4 : let w := fun n (F : K[X]) => f (F+h)*actual h (z n) (deep (d n)) (F+h)
     Tendsto (fun n => |markedShort (w n) n (u n+1) (b n) (y n)| *scale K (z n) n) atTop (𝓝 0))
    :
    Tendsto (fun n => roughSigned f h n (z n)/(roughPrimeCount h n (z n):ℝ))
      atTop (𝓝 0) := by
  let E (n : ℕ) := (qK K:ℝ)^n/(n:ℝ)^7
  have G : ∀ᶠ n in atTop, 4*(d n+2)*z n≤R n ∧ R n≤n ∧
      R n+bvMargin (qK K) n≤u n+1 ∧ u n+1≤b n ∧ 0<b n ∧ b n+y n≤n := by
    filter_upwards [schedule,ties,roomPrime] with n H ⟨M,U,S⟩ Rn
    obtain ⟨_,_,zb,_,_,_,_,_,_,_,sup,_,_,_⟩ := H
    exact ⟨sup,by omega,M,U,by omega,S⟩
  have EV : Tendsto (fun n => E n*scale K (z n) n) atTop (𝓝 0) := by
    simp only [scale,←mul_div_assoc]
    apply Part52TypeIPrimeScale.marked_power_to_rough E z (Eventually.of_forall fun _ => by unfold E; positivity)
    · filter_upwards [schedule] with n H
      obtain ⟨_,_,zb,_,_,_,b3,_,_,_,_,_,_,_⟩ := H
      omega
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with n nn
      unfold E
      have nn' : (1:ℝ)≤n := by exact_mod_cast nn
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ nn' (by decide : 5≤7))
  have J := Part52JointLoss.loss_tendsto h0 u z k d
    (schedule.mono fun _ H => by have := H.1; have := H.2.1; omega)
    (schedule.mono fun _ H => H.1) dGrow decay
  have J' := J.const_mul (5:ℝ)
  simp only [mul_zero] at J'
  apply assemble h0 f hf u z k d b y R T roomPrime dGrow schedule budget width₂ width₃ E
    (Part52ConcreteTie.actual_tie f hf h z d R u b y G)
  simpa only [scale, add_mul, mul_div_assoc, mul_assoc, add_zero] using
    (((((row1.add row2).add row3).add row4).add EV).add J')

end SuperPolyChar2.Part52ConcreteAssembly
#print axioms SuperPolyChar2.Part52ConcreteAssembly.assemble_concrete

