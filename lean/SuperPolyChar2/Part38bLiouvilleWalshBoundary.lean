import SuperPolyChar2.Part34cSuperPolyLiouvilleClosure
import SuperPolyChar2.Part39kUniformityConsequences

/-! # Liouville Walsh and Gowers bounds from the square-divisor identity -/

namespace SuperPolyChar2.Part38b

open Polynomial Filter Finset
open Char2Chowla.Part25d1 Char2Chowla.Part27a1 Char2Chowla.Part27b2D
open Char2Chowla.Part30a SuperPolyChar2.Part34 SuperPolyChar2.Part35 SuperPolyChar2.Part38
open scoped Classical

attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private theorem single_mu_eq (n : ℕ) (γ : K[X] →+ ZMod 2) :
    singleMuWalshCorrK K n γ = fullSpaceWalshCorrK K (fun _ : Fin 1 => 0) n γ := by
  have he (z : ZMod 2) : walshSign z = (Char2Chowla.Part1.signZ2 z : ℝ) := by
    unfold walshSign Char2Chowla.Part1.signZ2
    split_ifs <;> norm_num
  simp [singleMuWalshCorrK, fullSpaceWalshCorrK, fullSpacePhaseCorrK, he, mul_comm]

/-- Changing the degree by a bounded factor costs only a constant times its logarithm. -/
private theorem critical_shift {a t L : ℝ} (ha : 1 ≤ a) (ht : Real.exp 1 ≤ t)
    (h3 : 3 ≤ t) (hle : t ≤ L) (hclose : L ≤ t+3) :
    criticalExponent a t ≤ criticalExponent a L + 7*L/Real.log 2 := by
  have htp : 0 < t := (Real.exp_pos _).trans_le ht
  have hLt : L ≤ 2*t := by linarith
  have hlogt : 1 ≤ Real.log t := (Real.le_log_iff_exp_le htp).mpr ht
  have hlu : Real.log L ≤ Real.log t + Real.log 2 := by
    simpa [Real.log_mul (by norm_num : (2:ℝ)≠0) htp.ne', add_comm] using
      Real.log_le_log (htp.trans_le hle) hLt
  have hUU := Real.log_le_log (by linarith : 0 < Real.log t) (Real.log_le_log htp hle)
  have hfirst := mul_le_mul hclose hlu (le_trans hlogt (Real.log_le_log htp hle) |>.trans'
      (by norm_num)) (by linarith : 0 ≤ t+3)
  have hsecond := mul_le_mul hle hUU (Real.log_nonneg hlogt) (htp.le.trans hle)
  have hc : 0 ≤ 2+Real.log a+Real.log 2 := by linarith [Real.log_nonneg ha, Real.log_two_gt_d9]
  have hthird := mul_le_mul_of_nonneg_left hle hc
  have h4 := Real.log_le_sub_one_of_pos htp
  have h5 := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9]) htp.le
  unfold criticalExponent
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  nlinarith only [hfirst,hsecond,hthird,h4,h5,hle,h3,Real.log_two_lt_d9]

private theorem u2_of_walsh (n : ℕ) {B : ℝ} (hB : 0 < B)
    (hw : ∀ γ, |liouvilleWalshCorrK K n γ| ≤ B) :
    liouvilleU2Pow4K K n ^ (1/4 : ℝ) ≤ B ^ (1/2 : ℝ) := by
  have h2 (x : degreeLT K n) : x + x = 0 := Subtype.ext (add_self_polyK x.1)
  have hU := u2_parseval_linfty_bound h2 (liouvilleOnVnK K n)
  have hG : (0 : ℝ) < Fintype.card (degreeLT K n) := by exact_mod_cast Fintype.card_pos
  have hL : (1 / (Fintype.card (degreeLT K n) : ℝ)) *
      ∑ x : degreeLT K n, (liouvilleOnVnK K n x)^2 ≤ 1 := by
    calc _ ≤ (1 / (Fintype.card (degreeLT K n) : ℝ)) * ∑ _x : degreeLT K n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => by
          have hz : |lamK (SuperPolyChar2.Part32d.monicOfDegLT (K := K) n x).1| ≤ 1 := by
            unfold lamK; split_ifs <;> simp [abs_pow]
          have hr : |liouvilleOnVnK K n x| ≤ 1 := by unfold liouvilleOnVnK; exact_mod_cast hz
          rw [← sq_abs]; simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hr 2) (by positivity)
         _ = 1 := by simp [nsmul_eq_mul,hG.ne']
  have hW : walshLinfty (liouvilleOnVnK K n) ≤ B := by
    unfold walshLinfty
    exact Finset.sup'_le _ _ (fun γ _ => (walshHat_liouvilleOnVnK_eq n γ).symm ▸ hw _)
  have hW0 := (abs_nonneg _).trans (abs_walshHat_le_walshLinfty (liouvilleOnVnK K n) 0)
  have hp : liouvilleU2Pow4K K n ≤ B^2 :=
    hU.trans ((mul_le_of_le_one_right (sq_nonneg _) hL).trans (pow_le_pow_left₀ hW0 hW 2))
  have h := Real.rpow_le_rpow (liouvilleU2Pow4K_nonneg n) hp (by norm_num : (0:ℝ) ≤ 1/4)
  rwa [← Real.rpow_natCast B 2, ← Real.rpow_mul hB.le, show ((2:ℕ):ℝ)*(1/4:ℝ) = 1/2 by norm_num] at h

/-- Retain the two leading logarithmic orders under the square-divisor truncation. -/
noncomputable def lambdaEndpoint (n : ℕ) : ℝ :=
  criticalExponent (16 * Real.log 2) (Real.log n) + 7*Real.log n/Real.log 2

private theorem log_comparison {n s : ℕ} (hs : ⌈Real.exp (Real.exp 3)⌉₊ ≤ s)
    (hsn : s ≤ n) (hn : n ≤ 8*s) :
    Real.exp 1 ≤ Real.log s ∧ 3 ≤ Real.log s ∧
      Real.log (s:ℝ) ≤ Real.log n ∧ Real.log n ≤ Real.log s+3 := by
  have hsp : 0 < (s:ℝ) := (Real.exp_pos (Real.exp 3)).trans_le
    ((Nat.le_ceil _).trans (by exact_mod_cast hs))
  have ht : Real.exp 3 ≤ Real.log (s:ℝ) := (Real.le_log_iff_exp_le hsp).mpr
    ((Nat.le_ceil _).trans (by exact_mod_cast hs))
  have hnr : (n:ℝ) ≤ 8*(s:ℝ) := by exact_mod_cast hn
  have hsnr : (s:ℝ) ≤ n := by exact_mod_cast hsn
  refine ⟨(Real.exp_le_exp.mpr (by norm_num)).trans ht, ?_,Real.log_le_log hsp hsnr,?_⟩
  · linarith [Real.add_one_le_exp (3:ℝ)]
  · have h := Real.log_le_log (hsp.trans_le hsnr) hnr
    rw [Real.log_mul (by norm_num : (8:ℝ) ≠ 0) hsp.ne',
      show (8:ℝ) = 2^3 by norm_num, Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [Real.log_two_lt_d9]

theorem critical_liouville_walsh :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ γ : K[X] →+ ZMod 2,
      |liouvilleWalshCorrK K n γ| ≤ C * Real.exp (lambdaEndpoint n) := by
  obtain ⟨N,hW⟩ := uniform_walsh_critical_eventually (K := K) (k := 1) (by decide)
  obtain ⟨A,hA,hdiag⟩ := inv_qpow_le_exp_superpoly_35 (ZMod 2) (1/Real.log 2)
  let S := max (max N 3) ⌈Real.exp (Real.exp 3)⌉₊
  have hS3 : 3 ≤ S := (le_max_right ..).trans (le_max_left ..)
  refine ⟨6+2*A, by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (8*(S+1))] with n hn γ
  have ha : 1 ≤ 16*Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcmp (s : ℕ) (hs : S ≤ s) (hsn : s ≤ n) (hn8 : n ≤ 8*s) :
      criticalExponent (16*Real.log 2) (Real.log s) ≤ lambdaEndpoint n := by
    obtain ⟨h1,h2,h3,h4⟩ := log_comparison ((le_max_right ..).trans hs) hsn hn8
    exact critical_shift ha h1 h2 h3 h4
  have hmain (δ : ℕ) (hd : δ < n/4) (η : K[X] →+ ZMod 2) :
      |singleMuWalshCorrK K (n-2*δ) η| ≤ 3*Real.exp (lambdaEndpoint n) := by
    let s := n-2*δ
    have hs : S ≤ s := by dsimp [s]; omega
    have hN : N ≤ s := (le_max_left ..).trans ((le_max_left ..).trans hs)
    have h1 := hW s hN (fun _ : Fin 1 => (0:K[X])) (fun i j _ => Subsingleton.elim _ _)
      (fun _ => by rw [Polynomial.natDegree_zero]; omega) η
    rw [single_mu_eq]
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    simpa using hcmp s hs (Nat.sub_le ..) (by dsimp [s]; omega)
  have hb := abs_liouvilleWalshCorrK_le_two_region (Kcut := n/4) (by omega)
    (by positivity) hmain γ
  let s := n/4
  have hs : S ≤ s := by dsimp [s]; omega
  obtain ⟨h1, _, _, _⟩ := log_comparison ((le_max_right ..).trans hs) (Nat.div_le_self n 4)
    (by dsimp [s] at *; omega)
  have hLp := (Real.exp_pos _).trans_le h1
  have hU := (Real.le_log_iff_exp_le hLp).mpr h1
  have ht : -(1/Real.log 2) * Real.log s * Real.log (Real.log s) ≤
      criticalExponent (16*Real.log 2) (Real.log s) := by
    unfold criticalExponent
    rw [show -(1/Real.log 2) * Real.log s * Real.log (Real.log s) =
      -(Real.log s * Real.log (Real.log s)) / Real.log 2 by ring]
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    nlinarith only [mul_nonneg hLp.le (Real.log_nonneg hU), mul_nonneg hLp.le
      (show 0 ≤ 2+Real.log (16*Real.log 2)+Real.log 2 by linarith [Real.log_nonneg ha,Real.log_two_gt_d9])]
  have hq : qK (ZMod 2) = 2 := by norm_num [qK, ZMod.card]
  have htail := (hdiag s (hS3.trans hs)).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (ht.trans (hcmp s hs (Nat.div_le_self ..) (by dsimp [s]; omega)))) hA.le)
  rw [hq,Nat.cast_ofNat,← one_div_pow] at htail
  calc
    _ ≤ _ := hb
    _ ≤ 2 * (3 * Real.exp (lambdaEndpoint n)) + 2 * (A * Real.exp (lambdaEndpoint n)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left htail (by norm_num : (0:ℝ) ≤ 2))
    _ = _ := by ring

theorem critical_liouville_U2 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, liouvilleU2Pow4K K n ^ (1/4 : ℝ) ≤
      C * Real.exp (lambdaEndpoint n / 2) := by
  obtain ⟨C,hC,hw⟩ := critical_liouville_walsh (K := K)
  refine ⟨C^(1/2:ℝ), Real.rpow_pos_of_pos hC _,?_⟩
  filter_upwards [hw] with n hn
  have hu := u2_of_walsh n (mul_pos hC (Real.exp_pos _)) hn
  rw [Real.mul_rpow hC.le (Real.exp_pos _).le, ← Real.exp_mul] at hu
  convert hu using 2; congr 1; ring

/-- Binary single-point Liouville Walsh correlations have square-root exponential decay. -/
theorem sqrt_liouville_walsh :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ γ : (ZMod 2)[X] →+ ZMod 2,
      |liouvilleWalshCorrK (ZMod 2) n γ| ≤ 4 * Real.exp (-c*Real.sqrt n) := by
  obtain ⟨a,ha,hW⟩ := SuperPolyChar2.Part39n.moving_walsh_sqrt_F2 (k := 1) (by decide)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hW
  let c := min (a/2) (Real.log 2/8)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (8*(N+1))] with n hn γ
  have hmain (δ : ℕ) (hd : δ < n/4) (η : (ZMod 2)[X] →+ ZMod 2) :
      |singleMuWalshCorrK (ZMod 2) (n-2*δ) η| ≤ Real.exp (-c*Real.sqrt n) := by
    let s := n-2*δ
    have hs : N ≤ s := by dsimp [s]; omega
    have hprime := hN s hs (fun _ : Fin 1 => 0) (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ => by rw [Polynomial.natDegree_zero]; dsimp [s]; omega) η
    have hnb : (n:ℝ) ≤ 4*(s:ℝ) := by exact_mod_cast (show n ≤ 4*s by dsimp [s]; omega)
    have hsr : Real.sqrt n ≤ 2*Real.sqrt s := Real.sqrt_le_iff.mpr ⟨by positivity, by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) s)]⟩
    rw [single_mu_eq]
    refine hprime.trans (Real.exp_le_exp.mpr ?_)
    have he := mul_le_mul (min_le_left (a/2) (Real.log 2/8)) hsr (Real.sqrt_nonneg _) (by positivity)
    change -a*Real.sqrt s ≤ -c*Real.sqrt n
    dsimp [c] at *
    linarith
  have hb := abs_liouvilleWalshCorrK_le_two_region (Kcut := n/4) (by omega)
    (Real.exp_pos _).le hmain γ
  have hcuts : (n:ℝ) ≤ 8*((n/4:ℕ):ℝ) := by exact_mod_cast (by omega : n ≤ 8*(n/4))
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hs : Real.sqrt (n:ℝ) ≤ n := Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hn1)]⟩
  have ht : (1/2:ℝ)^(n/4) ≤ Real.exp (-c*Real.sqrt n) := by
    rw [one_div_pow, one_div, ← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_nat_mul,
      ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul (min_le_right (a/2) (Real.log 2/8)) (hs.trans hcuts)
      (Real.sqrt_nonneg _) (by positivity)
    dsimp [c]
    linarith
  exact hb.trans (by linarith)

/-- Square-root exponential bound for the actual U² norm, via the Walsh fourth-moment identity. -/
theorem sqrt_liouville_U2 : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    liouvilleU2Pow4K (ZMod 2) n ^ (1/4:ℝ) ≤ 2 * Real.exp (-c*Real.sqrt n) := by
  obtain ⟨c,hc,hw⟩ := sqrt_liouville_walsh
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [hw] with n hn
  have hu := u2_of_walsh n (K := ZMod 2) (show 0 < 4*Real.exp (-c*Real.sqrt n) by positivity) hn
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.sqrt_eq_rpow, show Real.sqrt 4 = 2 by norm_num] at hu
  convert hu using 2
  congr 1
  ring

end SuperPolyChar2.Part38b
