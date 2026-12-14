import SuperPolyChar2.Part63CompactBrunMass
import SuperPolyChar2.Part63S94SmoothVariation
import SuperPolyChar2.Part63MovingSingular
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log

/-! S94 compact seam, branch five only. The real margin δ is fixed before
the degree tends to infinity, and the shift is quantified afterwards. -/
namespace SuperPolyChar2.Part63
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section

theorem compactBrun_clog_atTop : Tendsto (Nat.clog 2) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (2^b)] with n hn
  exact (Nat.le_log_of_pow_le (by decide) hn).trans (Nat.log_le_clog _ _)

theorem compactBrun_clog_div (k : ℕ) :
    Tendsto (fun n : ℕ => (Nat.clog 2 n : ℝ)^k / (n:ℝ)) atTop (𝓝 0) := by
  have ht := (tendsto_pow_const_mul_const_pow_of_abs_lt_one k
    (by norm_num : |(1/2:ℝ)| < 1)).comp compactBrun_clog_atTop
  have hs := ht.const_mul 2
  rw [mul_zero] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [eventually_gt_atTop 1] with n hn
  let u := Nat.clog 2 n
  have hu : 0 < u := Nat.clog_pos (by decide) hn
  have hp : (2:ℝ)^u ≤ 2*n := by
    have hpred : 2^(u-1) < n := Nat.pow_pred_clog_lt_self 2 hn
    have h : 2^u ≤ 2*n := calc
      _ = 2^(u-1+1) := by rw [Nat.sub_add_cancel hu]
      _ = 2 * 2^(u-1) := pow_succ' _ _
      _ ≤ _ := by omega
    exact_mod_cast h
  change (u:ℝ)^k / n ≤ 2 * ((u:ℝ)^k * (1/2:ℝ)^u)
  rw [one_div_pow, mul_one_div, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ (u:ℝ)^k)).trans
    (le_of_eq (by ring))

theorem compactBrun_clog_budget :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 22 ≤ Nat.clog 2 n ∧ n ≤ 2^(Nat.clog 2 n) ∧
      30*(Nat.clog 2 n)^7 ≤ n := by
  have ht := (compactBrun_clog_div 7).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/30))
  filter_upwards [eventually_ge_atTop 1, compactBrun_clog_atTop.eventually
    (eventually_ge_atTop 22), ht] with n hn hu ht'
  refine ⟨hn, hu, Nat.le_pow_clog (by decide) _, ?_⟩
  have h := (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp ht'
  exact_mod_cast (show 30*(Nat.clog 2 n:ℝ)^7 ≤ n by linarith)

/-- The complete near-diagonal region in the compact square. -/
def compactBrunThinSeam (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter fun p =>
    n ≤ 10*p.1 ∧ n ≤ 10*p.2 ∧ (p.1:ℝ) ≤ (1/2-δ)*n ∧ (p.2:ℝ) ≤ (1/2-δ)*n ∧
    p.1 ≤ p.2 + 6*(Nat.clog 2 n)^4 ∧ p.2 ≤ p.1 + 6*(Nat.clog 2 n)^4

theorem compactBrunThinSeam_budget {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ compactBrunThinSeam δ n,
      n ≤ 10*p.1 ∧ n ≤ 10*p.2 ∧ p.1+p.2 ≤ n ∧
      p.1 ≤ p.2 + 6*(Nat.clog 2 n)^4 ∧ p.2 ≤ p.1 + 6*(Nat.clog 2 n)^4 ∧
      48*n ≤ (Nat.clog 2 n)^2*(n-p.1-p.2) := by
  obtain ⟨b,hb⟩ := exists_nat_gt (24/δ)
  filter_upwards [compactBrun_clog_budget, compactBrun_clog_atTop.eventually
    (eventually_ge_atTop b)] with n hn hb'
  intro p hp
  obtain ⟨hi,hj,hi',hj',hij,hji⟩ := (mem_filter.mp hp).2
  have hm : 2*δ*n ≤ (n:ℝ)-p.1-p.2 := by linarith
  have hm' : p.1+p.2 ≤ n := by
    have hx : (0:ℝ) ≤ 2*δ*n := by positivity
    exact_mod_cast (show (p.1:ℝ)+p.2 ≤ n by linarith)
  refine ⟨hi,hj,hm',hij,hji,?_⟩
  have hu : 1 ≤ Nat.clog 2 n := le_trans (by decide : 1 ≤ 22) hn.2.1
  have he : (b:ℝ) ≤ (Nat.clog 2 n:ℝ)^2 := by
    exact_mod_cast (show b ≤ (Nat.clog 2 n)^2 from
      hb'.trans (le_self_pow₀ hu (by decide)))
  have hr := (div_lt_iff₀ hδ).mp (hb.trans_le he)
  have h : 48*(n:ℝ) ≤ (Nat.clog 2 n:ℝ)^2 * ((n-p.1-p.2:ℕ):ℝ) := by
    rw [Nat.sub_sub, Nat.cast_sub hm', Nat.cast_add]
    calc
      _ ≤ ((Nat.clog 2 n:ℝ)^2 * (2*δ))*n :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (Nat.clog 2 n:ℝ)^2 * (2*δ*n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  exact_mod_cast h

/-- Branch five is o(n⁻²) on the entire thin seam, uniformly in the moving
target and in every subfamily of the seam. -/
theorem compactBrunFifth_uniform {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h ≠ 0 → h.degree < n →
      ∀ S ⊆ compactBrunThinSeam δ n,
        (n:ℝ)^2 * (∑ p ∈ S, |compactBrunFifth n p.1 p.2 (Nat.clog 2 n)
          (30*(Nat.clog 2 n)^4) (n/(Nat.clog 2 n)^3) h / (qK K:ℝ)^n|) < ε := by
  have ht := (compactBrun_clog_div 32).const_mul (26 * compactBrunFifthConstant)
  rw [mul_zero] at ht
  filter_upwards [compactBrun_clog_budget, compactBrunThinSeam_budget hδ,
    ht.eventually (gt_mem_nhds hε)] with n hn hs hlim
  intro h hh hd S hS
  obtain ⟨hn,hu,ht',hy⟩ := hn
  rw [degree_eq_natDegree hh] at hd
  have hd' : h.natDegree ≤ n := (WithBot.coe_lt_coe.mp hd).le
  have hb := compactBrunFifth_normalized_seam hh hd' hn hu ht' hy S
    (fun p hp => hs p (hS hp))
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) ?_
  apply lt_of_eq_of_lt _ hlim
  have hn' : (0:ℝ) < n := by positivity
  field_simp

/-- For the actual smooth degree weights, normalized by the actual singular
product, the contribution of branch five tends to zero uniformly. -/
theorem compactBrunFifth_smooth_uniform {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
      ∀ S ⊆ compactBrunThinSeam δ n, ∀ x : ℝ,
      |(∑ p ∈ S, s86SmoothDegreeWeight x n p.1 * s86SmoothDegreeWeight x n p.2 *
        compactBrunFifth n p.1 p.2 (Nat.clog 2 n) (30*(Nat.clog 2 n)^4)
          (n/(Nat.clog 2 n)^3) h) / ((qK K:ℝ)^n * movingSingular h)| < ε := by
  filter_upwards [compactBrunFifth_uniform (K := K) hδ (by positivity : 0 < ε/9)]
    with n hn
  intro h hh S hS x
  have hb := hn h hh.1 hh.2.1 S hS
  have hl := movingSingular_ge_ninth hh.2.2
  have hp : 0 < movingSingular h := lt_of_lt_of_le (by norm_num) hl
  let A (p : ℕ × ℕ) := compactBrunFifth n p.1 p.2 (Nat.clog 2 n)
    (30*(Nat.clog 2 n)^4) (n/(Nat.clog 2 n)^3) h / (qK K:ℝ)^n
  let w := s86SmoothDegreeWeight x n
  rw [← div_div, abs_div, abs_of_pos hp, div_lt_iff₀ hp, sum_div]
  simp only [mul_div_assoc (_ * _ : ℝ)]
  calc
    _ ≤ ∑ p ∈ S, |w p.1 * w p.2 * A p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, (n:ℝ)^2 * |A p| := by
      apply sum_le_sum
      intro p _
      have hw (d : ℕ) : w d ≤ n :=
        (s94_smooth_weight_le_half x n d).trans (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [abs_mul, abs_of_nonneg (mul_nonneg (s94_smooth_weight_nonneg x n p.1)
        (s94_smooth_weight_nonneg x n p.2)), pow_two]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hw _) (hw _)
        (s94_smooth_weight_nonneg x n p.2) (by positivity)) (abs_nonneg _)
    _ = (n:ℝ)^2 * ∑ p ∈ S, |A p| := (mul_sum ..).symm
    _ < ε/9 := hb
    _ ≤ ε * movingSingular h := by nlinarith

end
end SuperPolyChar2.Part63
