import SuperPolyChar2.Part41n6DilatedSchedule
import SuperPolyChar2.Part41iLinearSchedule

/-! # Uniform moving Liouville correlations from unequal-square Möbius correlations -/

namespace SuperPolyChar2.Part41n

open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2D
open SuperPolyChar2.Part32a SuperPolyChar2.Part32d SuperPolyChar2.Part34 SuperPolyChar2.Part37
open SuperPolyChar2.Part37f SuperPolyChar2.Part39a SuperPolyChar2.Part39j
open scoped Classical Topology
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def lambdaRate (k : ℕ) (δ : ℝ) : ℝ :=
  min (δ/2) (1/(2*((8*(1000*(k+1)^2)*k:ℕ):ℝ)))

theorem lambdaRate_pos {k : ℕ} (hk : 0<k) {δ : ℝ} (hδ : 0<δ) : 0<lambdaRate k δ := by
  unfold lambdaRate; exact lt_min (by positivity) (by positivity)

/-- Uniformity in the different square slopes is sufficient for the entire
Liouville product, including shifts of degree n−1. -/
theorem lambda_from_dilated (k : ℕ) (hk : 1 ≤ k) {δ : ℝ} (hδ : 0<δ)
    (H : ∀ᶠ s : ℕ in atTop, ∀ c z : Fin k → K[X],
      (∀ i, (c i).Monic) → (∀ i, (c i).natDegree ≤ Part41i.unitWidth k s) →
      (∀ i, (z i).natDegree<s+2*(c i).natDegree) → (∀ i j, i≠j → rowCore c z i j≠0) →
      |wAvg (dilCorrIntegrandK c z s)| ≤ (qK K:ℝ)^(-δ*s)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ h : Fin k → K[X],
      Function.Injective h → (∀ i, (h i).natDegree<n) →
      |(∑ F : MonicDegK K n, ((∏ i, lambdaK (F.1+h i):ℤ):ℝ))/(qK K:ℝ)^n| ≤
        C*(qK K:ℝ)^(-(lambdaRate k δ)*n) := by
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.mp H
  let D := 1000*(k+1)^2
  let N := 8*D*k
  have hD : 1≤D := by change 0 < D; dsimp [D]; positivity
  have hN : 0<N := by dsimp [N]; positivity
  let κ : ℝ := 1/(2*(N:ℝ))
  let q : ℝ := qK K
  have hq : 1<q := (by norm_num : (1:ℝ)<2).trans_le (qK_cast_ge_two (K:=K))
  let a := δ*Real.log q/2
  obtain ⟨M,hM,ht⟩ := Part41j.multiliouville_of_affine_classes (K:=K) k hk
  refine ⟨M+8*k,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max (max (2*N) (2*s₀+1)) 4)] with n hn h hi hd
  have h4 : 4 ≤ n := (le_max_right ..).trans hn
  have hnN : 2*N ≤ n := (le_max_left ..).trans ((le_max_left ..).trans hn)
  have hns : 2*s₀+1 ≤ n := (le_max_right ..).trans ((le_max_left ..).trans hn)
  let J := n/N
  have hJ : 1 ≤ J := (Nat.le_div_iff_mul_le hN).mpr (by simp;omega)
  have hcap : 8*D*(k*J) ≤ n := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_div_le n N
  have hfit : (D+2)*(k*J) ≤ n := (Nat.mul_le_mul_right _ (by omega : D+2 ≤ 8*D)).trans hcap
  have hquarter : 4*(k*J) ≤ n := (Nat.mul_le_mul_right _ (by omega : 4≤8*D)).trans hcap
  have hcut : κ*(n:ℝ) ≤ J := by
    have h1 := Nat.lt_mul_div_succ n hN
    have h2 : n ≤ 2*N*J := by
      calc n ≤ N*(J+1) := h1.le
           _ ≤ N*(2*J) := Nat.mul_le_mul_left N (by omega)
           _ = _ := by ring
    have h2r : (n:ℝ) ≤ (2*(N:ℝ))*(J:ℝ) := by exact_mod_cast h2
    dsimp only [κ]; rw [one_div_mul_eq_div,div_le_iff₀ (by positivity)]
    linarith
  have htransfer := ht (n:=n) (J:=J) h4 (by omega) h hd (C:=1) (a:=a) (κ:=κ) zero_le_one hcut
  simp only [one_mul] at htransfer
  have hrate : (qK K:ℝ)^(-(lambdaRate k δ)*n) = Real.exp (-(min a (κ*Real.log q))*n) := by
    rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hq)]
    change Real.exp (Real.log q*(-(min (δ/2) κ)*n)) = _
    rw [show a=(δ/2)*Real.log q by dsimp only [a]; ring,←min_mul_of_nonneg _ _ (Real.log_nonneg hq.le)]
    congr 1;ring
  rw [hrate]
  apply htransfer
  intro d hmem
  have hm i := Part36b1b.mem_monicDegLeFinsetK.mp (Fintype.mem_piFinset.mp hmem i)
  let L := tupleLcmK d
  have hL : L.natDegree ≤ k*J :=
    (natDegree_lcmModK_le_sum (fun i => (hm i).1)).trans ((Finset.sum_le_sum
      (fun i _ => (hm i).2)).trans_eq (by simp))
  have hhalf : 2*L.natDegree<n := by omega
  unfold affineHeadClass
  split_ifs with sol
  · let r := sol.choose
    have hsol (i) : (d i)^2 ∣ r+h i := by simpa [r] using sol.choose_spec i
    let c i := L /ₘ d i
    let z i := (r %ₘ L^2+h i) /ₘ (d i)^2
    let s := n-2*L.natDegree
    obtain ⟨hcs,hdet⟩ := square_head_rows hi hd (fun i => (hm i).1) hsol hhalf
    have hw : L.natDegree ≤ Part41i.unitWidth k s := by
      apply (Nat.le_div_iff_mul_le hD).mpr
      have hbound := Nat.mul_le_mul_left D hL
      rw [Nat.add_mul] at hfit
      dsimp [s]; rw [Nat.mul_comm L.natDegree]; omega
    have nle : n ≤ 2*s := by dsimp [s];omega
    have hh := hs₀ s (by omega) c z (fun i => (hcs i).1)
      (fun i => ((hcs i).2.1).trans hw) (fun i => (hcs i).2.2) hdet
    change |affineMuCorrK (fun i => 1*(c i)^2) (fun i => (1*(r %ₘ L^2)+h i) /ₘ (d i)^2) s| ≤ _
    simp only [one_mul]
    rw [show affineMuCorrK (fun i => (c i)^2) z s = dilatedCorrK c z s by rfl]
    rw [dilatedCorrK_eq_avg_degLT]
    apply hh.trans
    rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hq)]
    apply Real.exp_le_exp.mpr
    have hh' : (n:ℝ) ≤ 2*(s:ℝ) := by exact_mod_cast nle
    have he := mul_le_mul_of_nonneg_left hh' (mul_nonneg hδ.le (Real.log_pos hq).le)
    dsimp only [a]
    linarith
  · simpa only [abs_zero] using (Real.exp_pos (-a*(n:ℝ))).le

/-- Uniform exponential cancellation of the true k-point Liouville correlation
over every finite field of characteristic two, for distinct moving shifts below n. -/
theorem moving_liouville_exponential (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ h : Fin k → K[X],
      Function.Injective h → (∀ i, (h i).natDegree<n) →
      |(∑ F : MonicDegK K n, ((∏ i, lambdaK (F.1+h i):ℤ):ℝ))/(qK K:ℝ)^n| ≤
        C*(qK K:ℝ)^(-(lambdaRate k (Part41n6.rate k/2))*n) :=
  lambda_from_dilated k hk (half_pos (Part41n6.rate_pos k))
    (Part41n6.dilated_rows_exponential (K:=K) k hk)

/-- The same estimate in the full-space correlation normalization. -/
theorem liouvilleFullSpaceCorrK_exponential (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ h : Fin k → K[X], Function.Injective h →
      (∀ i, (h i).natDegree<n) → |liouvilleFullSpaceCorrK K h n| ≤
        C*(qK K:ℝ)^(-(lambdaRate k (Part41n6.rate k/2))*n) := by
  obtain ⟨C,hC,H⟩ := moving_liouville_exponential (K:=K) k hk
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with n hn h hi hd
  simpa only [liouvilleFullSpaceCorrK,Int.cast_sum,one_div_mul_eq_div,
    show lamK (K:=K) = lambdaK (K:=K) by rfl] using hn h hi hd

/-- Fixed distinct shifts have the same exponent and entry constant as the
moving-shift statement. Their degrees only affect the lower threshold. -/
theorem fixed_liouville_exponential (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0<C ∧ ∀ h : Fin k → K[X], Function.Injective h → ∀ᶠ n : ℕ in atTop,
      |liouvilleFullSpaceCorrK K h n| ≤ C*(qK K:ℝ)^(-(lambdaRate k (Part41n6.rate k/2))*n) := by
  obtain ⟨C,hC,H⟩ := liouvilleFullSpaceCorrK_exponential (K:=K) k hk
  refine ⟨C,hC,fun h hi => ?_⟩
  filter_upwards [H,eventually_gt_atTop (shiftMaxPolyDegK h)] with n hn hdeg
  exact hn h hi (fun i => (natDegree_le_shiftMaxPolyDegK h i).trans_lt hdeg)

end SuperPolyChar2.Part41n
