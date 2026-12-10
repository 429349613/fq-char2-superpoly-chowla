import SuperPolyChar2.Part46m2PrimeNormalization
import SuperPolyChar2.Part46nElementaryRough
import SuperPolyChar2.Part46o2FilteredPairMass
import SuperPolyChar2.Part46pSignProportions
import SuperPolyChar2.Part46l4FourierAP

/-! # The sign bound from the elementary rough-layer estimate -/

namespace SuperPolyChar2.Part46q
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46b Part46h Part46k Part46o Part47f
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The finite local tests are evaluated through fixed-modulus prime
equidistribution. The signed rough-layer and triple errors tend to zero. -/
theorem eventual_mobius_sign_bound (h : K[X]) (hh : h≠0)
    (ap : ∀ a : K[X], FixedPrimeAP K a) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      |((∑ P ∈ monicIrredFinsetK K n, muK (P+h):ℤ):ℝ)|/(Iq K n:ℝ) ≤
        squarefreeConstant K h * Real.log 2 + ε := by
  classical
  let c := squarefreeConstant K h
  have hc : 0<c := squarefreeConstant_pos h
  let δ := min 1 (ε/(c+5))
  have hd : 0<δ := lt_min one_pos (div_pos he (by linarith))
  have hd1 : δ ≤ 1 := min_le_left ..
  have hpay : δ*(c+5)≤ε := (le_div_iff₀ (by linarith)).mp (min_le_right ..)
  obtain ⟨Z,hZ⟩ := Part46o2.marked_pairs_eventually h ap hd
  have rough := Metric.tendsto_nhds.mp (Part46n.mobius_rough_zero (K:=K) hh) δ hd
  have triple := (Part46m2.ordered_triprime_ratio_zero K).eventually_lt_const hd
  filter_upwards [rough,triple,Part46m2.semiprime_mass_le_log_two K hd,
    cutoff_geometry (C:=0) le_rfl,eventually_ge_atTop (4*Z)] with n hr ht hs geom large
  let z := roughCut n
  let g := n-3*z
  have hz : 1≤z := geom.1
  have hn : n=3*z+g := geom.2.2.2.1
  have h4 : n<4*z := geom.2.2.2.2.1
  have hcount := rough_prime_bound muK abs_muK_le_one h (fun F => Squarefree (F+h))
    (fun F H => by by_contra nh; exact H (muK_of_not_squarefree nh)) hz hn h4
  have iqnn : (0:ℝ) ≤ Iq K n := Nat.cast_nonneg _
  have hr' : |(baseRough muK h n z:ℝ)|/(Iq K n:ℝ) ≤ δ := by
    simpa only [Real.dist_eq,sub_zero, abs_div,abs_of_nonneg iqnn] using hr.le
  have pair0 := hZ n z (by omega) (by omega)
  have pairs : (markedPairs K n z (fun F => Squarefree (F+h)):ℝ)/(Iq K n:ℝ) ≤
      (c+δ)*(Real.log 2+δ) := by
    apply (div_le_div_of_nonneg_right pair0 iqnn).trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hs (by linarith)
  have hcount' : |((∑ P ∈ monicIrredFinsetK K n, muK (P+h):ℤ):ℝ)| ≤
      |(baseRough muK h n z:ℝ)| + (markedPairs K n z (fun F => Squarefree (F+h)):ℝ) +
        (orderedTriprimes K z g:ℝ) := by exact_mod_cast hcount
  have div := div_le_div_of_nonneg_right hcount' iqnn
  rw [add_div,add_div] at div
  have htr : (orderedTriprimes K z g:ℝ)/(Iq K n:ℝ) ≤ δ := ht.le
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  change _ ≤ c*Real.log 2 + ε
  nlinarith only [div,hr',pairs,htr,hpay,mul_le_mul_of_nonneg_left hl hd.le,
    mul_le_mul_of_nonneg_left hd1 hd.le]

/-- For each nonzero fixed shift, the signed prime average has limsup at
most log(2) times the squarefree density. Each sign occurs on at least
(1−log(2))/2 of the squarefree shifts in lower relative density. -/
theorem mobius_prime_signs (h : K[X]) (hh : h≠0) :
    limsup (fun n => |Part46p.signedMean h n|) atTop ≤ squarefreeConstant K h * Real.log 2 ∧
    limsup (fun n => |Part46p.signedMean h n|/squarefreeConstant K h) atTop ≤ Real.log 2 ∧
    ∀ s : ℤ, (s=1 ∨ s= -1) →
      (1-Real.log 2)/2 ≤ liminf (Part46p.conditionalSign s h) atTop := by
  apply Part46p.sign_proportions_of_prime_bound h (Part46l4.fixed_prime_AP h)
  exact fun ε he => eventual_mobius_sign_bound h hh Part46l4.fixed_prime_AP he

end SuperPolyChar2.Part46q
