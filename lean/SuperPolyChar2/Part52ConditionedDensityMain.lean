import SuperPolyChar2.Part52ConditionedPrimeModel
import SuperPolyChar2.Part52MixedPrimeBV
import SuperPolyChar2.Part52DyadicPrimeError

/-! # The fixed-class relative density in the growing rough prime layer -/
namespace SuperPolyChar2.Part52ConditionedDensityMain
open Polynomial Filter Finset Real Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46l4 Part47e Part52DyadicCoefficients Part52DyadicBrackets Part52LocalDensity
open Part52ConditionedPrimeModel Part52MixedPrimeBV Part52MixedPrimeCount
open Part52ConditionedDensity Part52DyadicDenominator Part52DyadicLimit Part52DyadicPrimeError
open Part52DyadicSigned Part52DyadicPrimeGap Part52PrimeBudget Part52PrimeSieveError
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

/-- Translate the monic-scale rapid bound to the prime-over-cutoff
scale, even when the rough cutoff is increasing. -/
private theorem prime_scale (E : ℕ→ℝ) (z : ℕ→ℕ)
    (nn : ∀ᶠ n in atTop, 0≤E n) (zn : ∀ᶠ n in atTop, z n≤n)
    (L : Tendsto (fun n => E n/(qK K:ℝ)^n*(n:ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun n => E n*(z n:ℝ)/(Iq K n:ℝ)) atTop (𝓝 0) := by
  have H : Tendsto (fun n => 2*(E n/(qK K:ℝ)^n*(n:ℝ)^2)) atTop (𝓝 0) :=
    by simpa only [mul_zero] using L.const_mul 2
  apply squeeze_zero' (nn.mono (fun n En => div_nonneg (mul_nonneg En (by positivity)) (by positivity))) _ H
  filter_upwards [nn,zn,eventually_ge_atTop (1:ℕ)] with n E0 zn hn
  have qn : 0<(qK K:ℝ)^n := pow_pos (qK_cast_pos (K:=K)) _
  have lc : (qK K:ℝ)^n≤2*((n:ℝ)*(Iq K n:ℝ)) := by exact_mod_cast Iq_lower_bound (K:=K) hn
  have ip : 0<(Iq K n:ℝ) := by
    by_contra! bad
    have T := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) n) bad
    linarith only [qn,lc,T]
  have cZ : (z n:ℝ)≤n := by exact_mod_cast zn
  have B := mul_le_mul_of_nonneg_left lc (show 0≤E n*(z n:ℝ) by positivity)
  have C := mul_le_mul_of_nonneg_left cZ (show 0≤2*E n*(n:ℝ)*(Iq K n:ℝ) by positivity)
  apply (div_le_iff₀ ip).mpr
  rw [show 2*(E n/(qK K:ℝ)^n*(n:ℝ)^2)*(Iq K n:ℝ) =
    (2*E n*(n:ℝ)^2*(Iq K n:ℝ))/(qK K:ℝ)^n by ring]
  apply (le_div_iff₀ qn).mpr
  nlinarith only [B,C]

set_option maxHeartbeats 2200000 in
/-- A fixed reduced class modulo a modulus coprime to all eligible
sieve primes has relative density 1/phi(g) on the rough-prime layer. -/
theorem conditional_density {g a h : K[X]} (gm : g.Monic)
    (ha : IsCoprime a g) (h0 : h≠0) (R z k : ℕ→ℕ)
    (rp : ∀ᶠ n in atTop, 0<R n) (room : ∀ᶠ n in atTop, 6*(R n+g.natDegree)≤n)
    (sup : ∀ᶠ n in atTop, 4*(k n+2)*z n≤R n)
    (hz : ∀ᶠ n in atTop, max 2 (h.natDegree+1)≤z n) (zn : ∀ᶠ n in atTop,z n≤n)
    (kg : Tendsto k atTop atTop)
    (unit : ∀ n P, P∈densityPrimes h (z n) → IsCoprime g P) :
    Tendsto (fun n => (conditionedCount h (fun P => g∣P-a) n (z n):ℝ)/
      (roughPrimeCount h n (z n):ℝ)) atTop (𝓝 ((residueUnitCount g:ℝ)⁻¹)) := by
  let : Fintype (AdjoinRoot g) := residueFintype gm
  let : Fintype (MulChar (AdjoinRoot g) ℂ) := Fintype.ofFinite _
  let W := (residueUnitCount g:ℝ)⁻¹
  let U (n : ℕ) := conditionedUpper h (fun P => g∣P-a) n (z n) (k n)
  let V (n : ℕ) := conditionedUpper h (fun _ => True) n (z n) (k n)
  let M (n : ℕ) := (Iq K n:ℝ)*model h (z n) (deep (k n))
  have W0 : 0≤W := by positivity
  have hr : ∀ᶠ n in atTop,6*R n≤n := room.mono fun _ hh => by omega
  have zp : ∀ᶠ n in atTop,0<z n := hz.mono fun _ hh => by omega
  have small : ∀ᶠ n in atTop, gapRate (k n)≤1/2 :=
    ((tendsto_order.mp (gapRate_tendsto.comp kg)).2 (1/2) (by norm_num)).mono (fun _ h => h.le)
  obtain ⟨b,bp,den⟩ := actual_denominator_eventually h0 R z k rp hr sup hz zn small
  have Eg := mixed_bv 2 gm ha R rp room
    (fun _ _ m => safeResidue h m.1.1)
    (fun _ _ m => by
      unfold safeResidue
      split_ifs with e
      · exact e.neg_left
      · exact isCoprime_one_left)
  have cond : Tendsto (fun n => |U n-W*M n| /(qK K:ℝ)^n*(n:ℝ)^2) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ Eg
    filter_upwards [sup] with n hn
    have E := conditioned_model_error (n:=n) hn g a h (unit n)
    have G : |U n-W*M n| ≤ 
        ∑ j : Fin (R n+1), ∑ m∈(univ : Finset (Part48b.SquarefreeModuli K j.val)).filter
          (fun m => IsCoprime g m.1.1), mixedError n g m.1.1 a (safeResidue h m.1.1) := by
      rw [show W*M n = (Iq K n:ℝ)*(residueUnitCount g:ℝ)⁻¹*model h (z n) (deep (k n)) by
        unfold W M
        ring]
      exact E
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right G (by positivity)) (by positivity)
  have plain : Tendsto (fun n => |V n-M n| /(qK K:ℝ)^n*(n:ℝ)^2) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _
      (budget_vanishes (K:=K) 2 R hr)
    have cut : Tendsto cubeCut atTop atTop := by
      unfold cubeCut
      exact (tendsto_nat_floor_atTop (α:=ℝ)).comp
        ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop)
    filter_upwards [rp,hr,sup,cut.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with n rn rr sn tn n1
    have E := prime_model_error rn tn rr sn h (deep (k n)) (fun _ _ => le_rfl)
    have H : |V n-M n| ≤ scaledBudget K (R n) (cubeCut n) n := by
      have F : |V n-M n| ≤ (n:ℝ)*|V n-M n| := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1:ℝ)≤n by exact_mod_cast n1)
          (abs_nonneg _)
      apply F.trans
      have e : V n = ∑ P∈monicIrredFinsetK K n, actual h (z n) (deep (k n)) (P+h) := by
        unfold V conditionedUpper
        apply sum_congr (by ext P; simp)
        intro P _
        rfl
      rw [e]
      exact E
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right H (by positivity)) (by positivity)
  have full : Tendsto (fun n => |U n-W*V n| /(qK K:ℝ)^n*(n:ℝ)^2) atTop (𝓝 0) := by
    have H := cond.add (plain.const_mul W)
    simp only [mul_zero,add_zero] at H
    apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ H
    apply Eventually.of_forall
    intro n
    have H : |U n-W*V n| ≤ |U n-W*M n|+W*|V n-M n| := by
      rw [show U n-W*V n=(U n-W*M n)-W*(V n-M n) by ring]
      exact (abs_sub ..).trans_eq (by rw [abs_mul,abs_of_nonneg W0])
    apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right H (by positivity))
      (by positivity)).trans_eq
    ring
  exact conditioned_ratio_of_upper (fun P => g∣P-a) z k W0 bp zp den
    (actualGap_tendsto h0 R z k rp hr sup hz zn kg)
    (prime_scale (fun n => |U n-W*V n|) z (Eventually.of_forall fun _ => abs_nonneg _) zn full)

end SuperPolyChar2.Part52ConditionedDensityMain
#print axioms SuperPolyChar2.Part52ConditionedDensityMain.conditional_density
