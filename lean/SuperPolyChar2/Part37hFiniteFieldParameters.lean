import SuperPolyChar2.Part39lLinearParameters

/-! # Positive-linear dilation parameters over any fixed binary-characteristic field -/

namespace SuperPolyChar2.Part37h

open Filter Finset
open Char2Chowla.Part27a1 Char2Chowla.Part29c1
open SuperPolyChar2.Part39c SuperPolyChar2.Part39d SuperPolyChar2.Part39j SuperPolyChar2.Part39l
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Effective multiplicity used to reserve room for the larger smooth-factor cutoff. -/
def effectiveRows (K : Type*) [Fintype K] (k : ℕ) := (k+1)*(qK K+1)

private theorem pack_small {m J d k : ℕ} (hm: 48 ≤ m)
    (hsl : 2*d+6*J < 3*m) : 2*k*d < (4*k+1)*(m-J+1) := by
  have h : 2*d ≤ 4*(m-J+1) := by omega
  have h' := Nat.mul_le_mul_left k h
  have h'' : 2*k*d ≤ 4*k*(m-J+1) := by nlinarith only [h']
  exact h''.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))

private theorem convert_budget {k n r d m δ a : ℕ} (hk : 1 ≤ k) (hr : 0 < r)
    (b : DilatedBudget (ZMod 2) (effectiveRows K k) n r d m δ (16*r) (4*r) (128*r^2)
        (5*r+δ) (m/3) a (vdcExpThreshold (4*effectiveRows K k) a)) :
    DilatedBudget K k n r d m δ (16*r) (4*r) (128*(qK K+1)*r^2)
      (5*r+δ) (m/3) a (vdcExpThreshold (4*k) a) := by
  let s := effectiveRows K k
  let q := qK K
  have hkq : k*(q+1) ≤ s := by dsimp [s,effectiveRows,q]; nlinarith
  have hks : k ≤ s := by nlinarith [Nat.le_mul_of_pos_right k (show 0<q+1 by omega)]
  have hqs : q+1 ≤ s := by dsimp [s,effectiveRows,q]; nlinarith
  have hres : k*(16*r+3*δ+128*(q+1)*r^2) ≤ s*(16*r+3*δ+128*r^2) := by
    nlinarith only [Nat.mul_le_mul_right (16*r+3*δ) hks, Nat.mul_le_mul_right (128*r^2) hkq]
  have hsz : 16*r+3*δ+128*(q+1)*r^2 ≤ s*(16*r+3*δ+128*r^2) :=
    (Nat.le_mul_of_pos_left _ hk).trans hres
  have hmass : r+s*(16*r+3*δ+128*r^2) ≤ m/2 := b.bad_modulus
  have hth : vdcExpThreshold (4*k) a ≤ vdcExpThreshold (4*s) a := by
    unfold vdcExpThreshold
    gcongr
  have hm1 : (1:ℝ) ≤ m := by have := b.m_large; exact_mod_cast (by omega : 1 ≤ m)
  have hh : (m:ℝ)^(-(vdcExpThreshold (4*s) a:ℤ)) ≤ (m:ℝ)^(-(vdcExpThreshold (4*k) a:ℤ)) :=
    zpow_le_zpow_right₀ hm1 (neg_le_neg (by exact_mod_cast hth))
  have hq : (2:ℝ) ≤ qK K := by exact_mod_cast two_le_qK (K:=K)
  have hf : (qK (ZMod 2):ℝ) = 2 := by simp [qK,ZMod.card]
  have hmono (j:ℕ) : (qK K:ℝ)^(-(j:ℤ)) ≤ (2:ℝ)^(-(j:ℤ)) := by
    simp only [zpow_neg, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hq j)
  have hR := b.R_err
  have hR' : m - 2*(r+s*(16*r+3*δ+128*r^2)) ≤ m - 2*(r+k*(16*r+3*δ+128*(q+1)*r^2)) := by omega
  have hRcmp := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (neg_le_neg (show
    ((m - 2*(r+s*(16*r+3*δ+128*r^2)):ℕ):ℤ) ≤ ((m - 2*(r+k*(16*r+3*δ+128*(q+1)*r^2)):ℕ):ℤ)
      by exact_mod_cast hR'))
  rw [hf] at hR
  have hJ := b.J_err
  have hbox := b.box_err
  rw [hf] at hJ hbox
  have ho := b.odd
  have hsp := b.split
  have hre : (m+1)/2 + (16*r+3*δ) + 128*(q+1)*r^2+1 ≤ m := by omega
  have base : FibreBudget K k n r d m (16*r+3*δ) (4*r) (128*(q+1)*r^2) (5*r+δ)
      (m/3) a (vdcExpThreshold (4*k) a) :=
    ⟨hk,ho,hsp,b.m_large,b.J_pos,b.r_le,hre,b.slack,b.quarter,b.cofactor,b.y_le,b.y_hi,
      by omega,pack_small b.m_large b.slack,b.d_le,le_rfl,
      by have h : 16*(3*(4*s)+3) ≤ 4*r := b.gap; omega,
      (hmono _).trans (hJ.trans hh),(hmono _).trans (hRcmp.trans (hR.trans hh)),
      (hmono _).trans (hbox.trans hh)⟩
  exact ⟨base,b.dilSlack,b.dilCofactor,pack_small b.m_large b.dilSlack,
    b.dilSize,b.slopeSize,by change 128*(q+1)*r^2 + 4*r ≤ d; omega⟩

end SuperPolyChar2.Part37h

namespace SuperPolyChar2.Part37h

open Filter Finset
open Char2Chowla.Part27a1 Char2Chowla.Part29c1
open SuperPolyChar2.Part39c SuperPolyChar2.Part39d SuperPolyChar2.Part39j SuperPolyChar2.Part39l
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private theorem smooth_tail_comparison (r : ℕ) (hr : 0 < r) :
    (qK K:ℝ)^(-((128*(qK K+1)*r^2:ℕ):ℝ)/((4*r:ℕ):ℝ))*Real.exp (((4*r:ℕ):ℝ)*(qK K:ℝ)) ≤
    (2:ℝ)^(-((128*r^2:ℕ):ℝ)/((4*r:ℕ):ℝ))*Real.exp (((4*r:ℕ):ℝ)*2) := by
  let q : ℝ := qK K
  have hq : (2:ℝ) ≤ q := by dsimp only [q]; exact_mod_cast two_le_qK (K:=K)
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  have hlo : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    norm_num at h ⊢
    linarith
  push_cast
  change q ^ (-(128*(q+1)*(r:ℝ)^2)/(4*r)) * _ ≤ _
  have hz : -(128*(q+1)*(r:ℝ)^2)/(4*r) = -(32*(q+1)*(r:ℝ)) := by field_simp; ring
  have hz' : -(128*(r:ℝ)^2)/(4*r) = -(32*(r:ℝ)) := by field_simp; ring
  rw [hz,hz']
  have hc : q^(-(32*(q+1)*(r:ℝ))) ≤ (2:ℝ)^(-(32*(q+1)*(r:ℝ))) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hq (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hr'.le))
  refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  change _ + (4*(r:ℝ))*q ≤ _
  have hmult := mul_le_mul_of_nonneg_right hlo (show 0 ≤ q*(r:ℝ) by have h := hq; positivity)
  nlinarith only [hmult,hr',mul_nonneg (by linarith : 0 ≤ q) hr'.le]

private theorem compare_error {k r d m δ a : ℕ} (hr : 0 < r)
    : dilAxisError K k d m δ (16*r) (4*r) (128*(qK K+1)*r^2) a ≤
      dilAxisError (ZMod 2) (effectiveRows K k) d m δ (16*r) (4*r) (128*r^2) a := by
  let s := effectiveRows K k
  have hks : k ≤ s := by dsimp [s,effectiveRows]; nlinarith
  have hq : (2:ℝ) ≤ qK K := by exact_mod_cast two_le_qK (K:=K)
  have hf : (qK (ZMod 2):ℝ) = 2 := by simp [qK,ZMod.card]
  have hv : vdcPowConst (4*k) 1 (2*k) ≤ vdcPowConst (4*s) 1 (2*s) := by
    unfold vdcPowConst vdcTailConst vdcWalshConst
    gcongr <;> norm_num
  have hpow (x : ℝ) (hx : 0 ≤ x) : (qK K:ℝ)^(-x/2) ≤ (2:ℝ)^(-x/2) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hq (by linarith)
  have hinner := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hpow ((16*r:ℕ):ℝ) (by positivity))
      (show (0:ℝ)≤12 by norm_num)) (mul_le_mul_of_nonneg_left (hpow ((d-δ:ℕ):ℝ) (by positivity))
      (show (0:ℝ) ≤ 12*(δ:ℝ) by positivity))) (smooth_tail_comparison (K:=K) r hr)
  unfold dilAxisError
  rw [hf]
  refine add_le_add (div_le_div_of_nonneg_right hv (by positivity)) ?_
  apply mul_le_mul (by exact_mod_cast hks) hinner (by positivity) (by positivity)

/-- First `k` of the marker degrees from the enlarged row budget. -/
def fieldMarker {K : Type*} [Fintype K] {k : ℕ} (n : ℕ) (i : Fin k) : ℕ :=
  n/(100*(effectiveRows K k+1)) + i.val + 1

end SuperPolyChar2.Part37h

namespace SuperPolyChar2.Part37h

open Filter Finset
open Char2Chowla.Part27a1 Char2Chowla.Part29c1
open SuperPolyChar2.Part39d SuperPolyChar2.Part39j SuperPolyChar2.Part39l
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Quantitative positive-linear parameter selection over a fixed finite field.
The two constants depend on its size and the number of shifted forms. -/
theorem finite_field_linear_certificate (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, ∀ᶠ n : ℕ in atTop,
      let s := effectiveRows K k
      let r := witnessRadius s n
      let d := (n+r)/2
      let m := n-d
      R ≤ r ∧ Real.sqrt n ≤ (2000*((s:ℝ)+1))*r ∧
      ∃ a : ℕ, ∀ δ : ℕ, δ ≤ n/(10000*(s+1)) →
        Function.Injective (fieldMarker (K:=K) (k:=k) n) ∧
        (∀ i : Fin k, 2*r < fieldMarker (K:=K) n i ∧ 5*r+δ < fieldMarker (K:=K) n i ∧
          fieldMarker (K:=K) n i < m/3) ∧
        (∑ i : Fin k, fieldMarker (K:=K) n i) ≤ m ∧ r+4*δ ≤ d ∧
        DilatedBudget K k n r d m δ (16*r) (4*r) (128*(qK K+1)*r^2) (5*r+δ)
          (m/3) a (vdcExpThreshold (4*k) a) ∧
        dilAxisError K k d m δ (16*r) (4*r) (128*(qK K+1)*r^2) a ≤
          C*Real.exp (-c*Real.sqrt n) := by
  let s := effectiveRows K k
  have hks : k ≤ s := by dsimp [s,effectiveRows]; nlinarith
  obtain ⟨c,hc,C,hC,ht⟩ := linear_tuple_certificate s (by omega)
  refine ⟨c,hc,C,hC,fun R => ?_⟩
  filter_upwards [ht (max R 1)] with n hn
  let r := witnessRadius s n
  let d := (n+r)/2
  let m := n-d
  obtain ⟨hr,hsqrt,a,ha⟩ := hn
  have hr' : 0 < r := by change max R 1 ≤ r at hr; omega
  refine ⟨(le_max_left ..).trans hr,hsqrt,a,fun δ hδ => ?_⟩
  obtain ⟨hinj,hrange,hsum,hmargin,b,he⟩ := ha δ hδ
  let f (i : Fin k) := i.castLE hks
  have hf : Function.Injective f := fun i j hij => Fin.ext (congrArg (fun x : Fin s => x.val) hij)
  have hsize : (∑ i : Fin k, fieldMarker (K:=K) n i) ≤ m := by
    calc _ = ∑ i : Fin k, tupleMarker n (f i) := rfl
         _ = ∑ j ∈ (Finset.univ.image f), tupleMarker n j :=
             (Finset.sum_image (fun _ _ _ _ h => hf h)).symm
         _ ≤ ∑ j : Fin s, tupleMarker n j :=
             Finset.sum_le_sum_of_subset (Finset.subset_univ _)
         _ ≤ _ := hsum
  exact ⟨hinj.comp hf,fun i => hrange (f i),hsize,hmargin,convert_budget hk hr' b,
    (compare_error (K:=K) hr').trans he⟩

end SuperPolyChar2.Part37h
