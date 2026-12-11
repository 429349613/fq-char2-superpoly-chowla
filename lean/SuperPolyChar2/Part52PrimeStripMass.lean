import SuperPolyChar2.Part52PrimeMultiplier
import SuperPolyChar2.Part52DyadicPrimeGap

/-! # Uniform upper-envelope mass for the last prime in a strip -/
namespace SuperPolyChar2.Part52PrimeStripMass

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part52ProductEnvelope Part52BinMoments Part52LocalDensity Part52DyadicModel
open Part52DyadicCoefficients Part52DyadicBrackets Part52DyadicPrimeGap
open Part52PrimeSieveError Part52PrimeMultiplier
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem upper_model_le (h : K[X]) (z k : ℕ) :
    model h z (deep k) ≤ densityProduct h z*(1+gapRate k) := by
  let J := range (z+1)
  let L j := expect (bin h z j) badProbability (fun v => binLower v (k+j))
  let U j := expect (bin h z j) badProbability (fun v => binUpper v (k+j))
  let V j := ∏ P∈bin h z j, (1-badProbability P)
  have p0 (P : K[X]) : 0≤badProbability P := by
    unfold badProbability
    apply div_nonneg (by norm_num)
    exact sub_nonneg.mpr (one_le_pow₀ (by linarith [qK_cast_ge_two (K:=K)]))
  have p1 (j : ℕ) (P : K[X]) (hp : P∈bin h z j) : badProbability P≤1 := by
    have big : (4:ℝ)≤(qK K:ℝ)^P.natDegree := by
      exact_mod_cast (mem_filter.mp (mem_inter.mp hp).1).2.2
    unfold badProbability
    exact (div_le_iff₀ (by linarith : 0<(qK K:ℝ)^P.natDegree-1)).mpr (by linarith)
  have H (j : ℕ) := bin_model_spec (bin h z j) badProbability (k+j) p0 (p1 j)
  have V0 (j : ℕ) : 0≤V j := prod_nonneg (fun P hp => sub_nonneg.mpr (p1 j P hp))
  have B := (bracket J L V U (fun j _ => V0 j)
    (fun j _ => (H j).2.1) (fun j _ => (H j).1)).1
  have VD : (∏ j∈J,V j) = densityProduct h z := by
    unfold V J
    rw [←prod_biUnion (fun i _ j _ hne => bins_disjoint h z hne), bins_partition]
    rfl
  rw [VD] at B
  have g : gap J L U ≤ densityProduct h z * gapRate k := by
    simpa only [gapRate,mul_assoc] using (bin_model_gap h z k).2
  change upper J U ≤ _
  rw [mul_add,mul_one]
  linarith only [B,g]

/-- The local model and squarefree BV error bound the actual sum over the
last prime, uniformly in the fixed product of the preceding factors. -/
theorem last_prime_weight_le {R T n z k : ℕ}
    (rp : 0<R) (tp : 0<T) (np : 0<n) (room : 6*R≤n)
    (support : 4*(k+2)*z≤R) (U h : K[X])
    (unit : ∀ P∈densityPrimes h z, IsCoprime U P) :
    (∑ P∈monicIrredFinsetK K n, actual h z (deep k) (U*P+h)) ≤
      (Iq K n:ℝ)*(densityProduct h z*(1+gapRate k)) + scaledBudget K R T n/(n:ℝ) := by
  have H := multiplier_model_error rp tp room support U h unit (deep k) (fun _ _ => le_rfl)
  have npos : (0:ℝ)<n := by exact_mod_cast np
  have D : |(∑ P∈monicIrredFinsetK K n, actual h z (deep k) (U*P+h)) -
      (Iq K n:ℝ)*model h z (deep k)| ≤ scaledBudget K R T n/(n:ℝ) :=
    (le_div_iff₀ npos).mpr (by rw [mul_comm]; exact H)
  have M := mul_le_mul_of_nonneg_left (upper_model_le h z k)
    (show (0:ℝ)≤(Iq K n:ℝ) by positivity)
  linarith only [le_trans (le_abs_self _) D,M]

end SuperPolyChar2.Part52PrimeStripMass
#print axioms SuperPolyChar2.Part52PrimeStripMass.last_prime_weight_le
