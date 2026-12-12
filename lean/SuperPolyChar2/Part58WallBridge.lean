import SuperPolyChar2.Part58WallPowers
import SuperPolyChar2.Part58CRT
import SuperPolyChar2.Part58CRTMixed
import SuperPolyChar2.Part58Euler

/-! # CRT evaluates both short-divisor regions; only the strict wall is left -/
namespace SuperPolyChar2.Part58
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part36b1b Part46f Part46h1 Part53AdditiveVaughanArithmetic
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 800000

open Part58Euler

private theorem transported_card {K : Type} [Field K] [Fintype K]
    {n : ℕ} {a b g l : K[X]} (am : a.Monic) (bm : b.Monic) (z : K[X])
    (hab : a.natDegree + b.natDegree ≤ n)
    (ga : g ∣ a) (gb : g ∣ b) (gg : ∀ d, d ∣ a → d ∣ b → d ∣ g)
    (la : a ∣ l) (lb : b ∣ l) (ll : ∀ d, a ∣ d → b ∣ d → l ∣ d) :
    (((monics K n).filter (fun f => a ∣ f ∧ b ∣ f+z)).card : ℝ) =
      (qK K:ℝ)^n * (if g ∣ z then 1 / (qK K:ℝ)^l.natDegree else 0) := by
  have eq : gcd a b ∣ z ↔ g ∣ z :=
    ⟨fun h => (dvd_gcd ga gb).trans h,fun h =>
      (gg _ (gcd_dvd_left a b) (gcd_dvd_right a b)).trans h⟩
  have nz := (am.mul bm).ne_zero
  have ed : (lcm a b).natDegree = l.natDegree :=
    le_antisymm (natDegree_le_of_dvd (_root_.lcm_dvd la lb)
      (ne_zero_of_dvd_ne_zero nz (ll _ (dvd_mul_right ..) (dvd_mul_left ..))))
      (natDegree_le_of_dvd (ll _ (dvd_lcm_left a b) (dvd_lcm_right a b))
        (ne_zero_of_dvd_ne_zero nz (lcm_dvd_mul a b)))
  rw [Part58CRT.real_card_pair_eq am bm z hab,ed,if_congr eq rfl rfl]

theorem block_crt {n i j : ℕ} (hij : i+j ≤ n) :
    block n i j / (2:ℝ)^n = ((n:ℝ)-i)*((n:ℝ)-j)*pairKernel i j := by
  rw [block_count,pairKernel,sum_div,mul_sum]
  apply sum_congr rfl
  intro a ha
  obtain ⟨am,ad⟩ := mem_monic_layer.mp ha
  rw [sum_div,mul_sum]
  apply sum_congr rfl
  intro b hb
  obtain ⟨bm,bd⟩ := mem_monic_layer.mp hb
  have q : (qK (ZMod 2) : ℝ) = 2 := by norm_num [qK]
  rw [transported_card (g:=gcd a b) (l:=lcm a b) am bm h
    (by omega : a.natDegree+b.natDegree≤n)
    (gcd_dvd_left a b) (gcd_dvd_right a b) (fun _ u v => dvd_gcd u v)
    (dvd_lcm_left a b) (dvd_lcm_right a b) (fun _ u v => _root_.lcm_dvd u v),
    q,w,w,ad,bd]
  split_ifs <;> field_simp; ring

theorem UU_crt {n : ℕ} (hn : 2 < n) :
    bracket n (U n) (U n) / (2:ℝ)^n = rect n pairKernel := by
  rw [UU_blocks hn,rect,sum_div]
  apply sum_congr rfl
  intro i hi
  rw [sum_div]
  apply sum_congr rfl
  intro j hj
  apply block_crt
  rw [mem_range,L] at hi hj
  omega

theorem Tle_crt (n : ℕ) :
    Tle n / (2:ℝ)^n = tri n pairKernel := by
  rw [Tle,tri,sum_div]
  apply sum_congr rfl
  intro i _
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  split_ifs with h
  · exact block_crt h.2.2
  · exact zero_div _

theorem mixed_main (hm : MixedEuler mixedKernel) :
    Tendsto (fun n : ℕ => bracket n (U n) Lambda / (2:ℝ)^n) atTop (𝓝 S) := by
  have h0 := Part58CRT.mixed_asymptotic.add (mixed_tendsto hm)
  simpa only [mixed,sub_add_cancel,zero_add] using h0

theorem mixed_flip_main (hm : MixedEuler mixedKernel) :
    Tendsto (fun n : ℕ => bracket n Lambda (U n) / (2:ℝ)^n) atTop (𝓝 S) := by
  apply (mixed_main hm).congr'
  filter_upwards [eventually_gt_atTop (2:ℕ)] with n hn
  rw [bracket_comm hn]

theorem UU_main (hp : PairEuler pairKernel) :
    Tendsto (fun n : ℕ => bracket n (U n) (U n) / (2:ℝ)^n) atTop (𝓝 S) := by
  apply (rect_tendsto hp).congr'
  filter_upwards [eventually_gt_atTop (2:ℕ)] with n hn
  exact (UU_crt hn).symm

theorem Tle_small (hp : PairEuler pairKernel) :
    Tendsto (fun n : ℕ => Tle n / (2:ℝ)^n) atTop (𝓝 0) :=
  (tri_tendsto hp).congr (fun n => (Tle_crt n).symm)

/-- The unweighted Euler coefficient estimates here refer to explicit
polynomial degree layers; no prime-distribution input is a premise. -/
theorem normalized_remainder_of_euler (hm : MixedEuler mixedKernel)
    (hp : PairEuler pairKernel) :
    Tendsto (fun n : ℕ => (bracket n Lambda Lambda - Tgt n) / (2:ℝ)^n) atTop (𝓝 S) := by
  have H := (((mixed_main hm).add (mixed_flip_main hm)).sub (UU_main hp)).add (Tle_small hp)
  rw [show S+S-S+0=S by ring] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (2:ℕ)] with n hn
  rw [four_brackets n,VV_split hn]
  ring

end
end SuperPolyChar2.Part58
#print axioms SuperPolyChar2.Part58.block_crt
#print axioms SuperPolyChar2.Part58.UU_crt
#print axioms SuperPolyChar2.Part58.Tle_crt
#print axioms SuperPolyChar2.Part58.normalized_remainder_of_euler
