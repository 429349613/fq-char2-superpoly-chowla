import SuperPolyChar2.Part38bLiouvilleWalshBoundary
import SuperPolyChar2.Part37fAffineHeadCRT

/-! # Exponential consequences of uniform moving-shift correlations -/

namespace SuperPolyChar2.Part41j

open Polynomial Filter Finset
open Char2Chowla.Part25b1 Char2Chowla.Part25d1 Char2Chowla.Part25d3 Char2Chowla.Part27a1
open Char2Chowla.Part30a SuperPolyChar2.Part34 SuperPolyChar2.Part35
open scoped Classical

attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Uniformity includes all distinct moving shifts below n and all polynomial additive characters. -/
def WalshEstimate (K : Type*) [Field K] [Fintype K] [CharP K 2] (k n : ℕ) (E : ℝ) : Prop :=
  ∀ h : Fin k → K[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
    ∀ χ : K[X] →+ ZMod 2, |fullSpaceWalshCorrK K h n χ| ≤ E

theorem singleMu_eq (n : ℕ) (χ : K[X] →+ ZMod 2) :
    singleMuWalshCorrK K n χ = fullSpaceWalshCorrK K (fun _ : Fin 1 => 0) n χ := by
  have he (z : ZMod 2) : walshSign z = (Char2Chowla.Part1.signZ2 z : ℝ) := by
    unfold walshSign Char2Chowla.Part1.signZ2; split_ifs <;> norm_num
  simp [singleMuWalshCorrK,fullSpaceWalshCorrK,fullSpacePhaseCorrK,he,mul_comm]

private theorem inv_pow_eq (x : ℝ) (hx : 0 < x) (n : ℕ) :
    1/x^n = Real.exp (-(Real.log x)*(n:ℝ)) := by
  rw [neg_mul,mul_comm (Real.log x),Real.exp_neg,Real.exp_nat_mul,Real.exp_log hx,one_div]

/-- Single-point Liouville needs only single-point Möbius Walsh bounds. -/
theorem liouville_walsh_of_mu {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (h : ∀ᶠ n : ℕ in atTop, WalshEstimate K 1 n (C*Real.exp (-a*n))) :
    ∀ᶠ n : ℕ in atTop, ∀ χ : K[X] →+ ZMod 2,
      |liouvilleWalshCorrK K n χ| ≤ (2*C+2)*Real.exp (-(min (a/2) (Real.log 2/8))*n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (8*(N+1))] with n hn χ
  let c := min (a/2) (Real.log 2/8)
  have hmain (d : ℕ) (hd : d < n/4) (η : K[X] →+ ZMod 2) :
      |singleMuWalshCorrK K (n-2*d) η| ≤ C*Real.exp (-c*n) := by
    let s := n-2*d
    have hsr : (n:ℝ) ≤ 2*(s:ℝ) := by exact_mod_cast (by dsimp [s]; omega : n ≤ 2*s)
    have hw := hN s (by dsimp [s]; omega) (fun _ : Fin 1 => 0)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ => by simp; dsimp [s]; omega) η
    rw [singleMu_eq]
    apply hw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC)
    have h₁ := mul_le_mul_of_nonneg_right (min_le_left (a/2) (Real.log 2/8)) (Nat.cast_nonneg (α:=ℝ) n)
    have h₂ := mul_le_mul_of_nonneg_left hsr (by positivity : 0 ≤ a/2)
    dsimp only [c,s] at *
    linarith
  have hhead := abs_liouvilleWalshCorrK_le_two_region (Kcut:=n/4) (by omega)
    (mul_nonneg hC (Real.exp_pos _).le) hmain χ
  have hcut : (n:ℝ) ≤ 8*((n/4:ℕ):ℝ) := by exact_mod_cast (by omega : n ≤ 8*(n/4))
  have htail : (1/2:ℝ)^(n/4) ≤ Real.exp (-c*n) := by
    rw [one_div_pow,inv_pow_eq 2 (by norm_num)]
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_right (min_le_right (a/2) (Real.log 2/8)) (Nat.cast_nonneg (α:=ℝ) n)
    have h₂ := mul_le_mul_of_nonneg_left hcut (by positivity : 0 ≤ Real.log 2/8)
    dsimp only [c]; linarith
  exact hhead.trans (by dsimp only [c] at *; nlinarith only [htail])

/-- The collision contribution costs q⁻ⁿ and the remaining Gowers moment
is bounded by the square of the moving Walsh estimate. -/
theorem gowers_of_mu {s L n : ℕ} (hs : 2 ≤ s) (hn : 1 ≤ n)
    {C a : ℝ} (hC : 0 ≤ C)
    (hw : WalshEstimate K (L*2^(s-2)) n (C*Real.exp (-a*n)))
    {h : Fin L → K[X]} (hi : Function.Injective h) (hd : ∀ i, (h i).natDegree < n) :
    (gowersNormPow s (prodMuOnVnK K h n))^((1:ℝ)/(2:ℝ)^s) ≤
      (((L*L*2^(s-2):ℕ):ℝ)+C^2)^((1:ℝ)/(2:ℝ)^s) *
      Real.exp (-(min (Real.log (qK K)) (2*a)/(2:ℝ)^s)*n) := by
  let c := min (Real.log (qK K)) (2*a)
  let M := ((L*L*2^(s-2):ℕ):ℝ)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hraw := gowersNormPow_le_of_walsh_bound_K hs hn hi hd
    (mul_nonneg hC (Real.exp_pos _).le) hw
  have hq : 1/(qK K:ℝ)^n ≤ Real.exp (-c*n) := by
    rw [inv_pow_eq _ (qK_cast_pos (K:=K))]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (Nat.cast_nonneg _))
  have he : (Real.exp (-a*(n:ℝ)))^2 ≤ Real.exp (-c*n) := by
    rw [sq,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right (min_le_right (Real.log (qK K)) (2*a)) (Nat.cast_nonneg (α:=ℝ) n)
    dsimp only [c]; linarith
  have hm : gowersNormPow s (prodMuOnVnK K h n) ≤ (M+C^2)*Real.exp (-c*n) := by
    apply hraw.trans
    rw [div_eq_mul_one_div,mul_pow,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hq hM) (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  have hp := Real.rpow_le_rpow (gowersNormPow_nonneg s (by omega) _) hm
    (by positivity : 0 ≤ (1:ℝ)/(2:ℝ)^s)
  rw [Real.mul_rpow (add_nonneg hM (sq_nonneg _)) (Real.exp_pos _).le,←Real.exp_mul] at hp
  convert hp using 2
  congr 1
  ring

/-- At every level below n the diagonal and the exponential error remain separate. -/
theorem bdh_of_mu {L n D : ℕ} (hL : 1 ≤ L) (hD : 1 ≤ D) (hDn : D < n)
    {C a : ℝ} (hC : 0 ≤ C) (hw : WalshEstimate K (L*2) n (C*Real.exp (-a*n)))
    {h : Fin L → K[X]} (hi : Function.Injective h) (hd : ∀ i, (h i).natDegree < n) :
    bdhVarianceK K h n D ≤ (1+(L:ℝ)^2)*(qK K:ℝ)^((D:ℤ)-n) + C*Real.exp (-a*n) :=
  bdh_variance_le_of_walsh_bound_K hL hD hDn hi hd (mul_nonneg hC (Real.exp_pos _).le)
    (fun u hui hud => hw u hui hud 0)

theorem bdh_single_of_mu {n D : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D) (hDn : D < n)
    {C a : ℝ} (hC : 0 ≤ C) (hw : WalshEstimate K 2 n (C*Real.exp (-a*n))) :
    |bdhVarianceK K (fun _ : Fin 1 => (0:K[X])) n D -
      (1-1/(qK K:ℝ))*(qK K:ℝ)^((D:ℤ)-n)| ≤ C*Real.exp (-a*n) :=
  bdh_variance_single_abs_sub_le_of_walsh_bound_K hn hD hDn (mul_nonneg hC (Real.exp_pos _).le)
    (fun u hui hud => hw u hui hud 0)

open SuperPolyChar2.Part37 SuperPolyChar2.Part32c SuperPolyChar2.Part36b1b

/-- For simultaneous Liouville shifts the Möbius input is needed on the
compatible square-divisor classes. The slopes on those classes are
(lcm(d)/dᵢ)². A linear cutoff gives a linear exponential saving. -/
theorem multiliouville_of_affine_classes (k : ℕ) (hk : 0 < k) :
    ∃ M : ℝ, 0 < M ∧ ∀ {n J : ℕ} (_ : 4 ≤ n) (_ : 2*(k*J) ≤ n)
      (h : Fin k → K[X]) (_ : ∀ i, (h i).natDegree < n)
      {C a κ : ℝ} (_ : 0 ≤ C) (_ : κ*n ≤ J)
      (_ : ∀ d ∈ Fintype.piFinset (fun _ : Fin k => monicDegLeFinsetK K J),
        |affineHeadClass (fun _ => 1) h d n| ≤ C*Real.exp (-a*n)),
      |(∑ F : MonicDegK K n, ((∏ i, lambdaK (F.1+h i):ℤ):ℝ))/(qK K:ℝ)^n| ≤
        (C*M + 8*k)*Real.exp (-(min a (κ*Real.log (qK K)))*n) := by
  obtain ⟨M,hM,htransfer⟩ := affine_liouville_mass_transfer (K:=K) k 0 hk
  refine ⟨M,hM,?_⟩
  intro n J hn hfit h hdeg C a κ hC hJ hclasses
  have hb := htransfer (n:=n) (J:=J) (B:=0) (fun _ => 1) h (C*Real.exp (-a*n))
    (mul_nonneg hC (Real.exp_pos _).le) hn (by omega) (fun _ => monic_one)
    (fun _ => by simp) (fun _ => isCoprime_one_left)
    (fun i => by have := hdeg i; omega) hfit (by simpa only [pow_zero,mul_one] using hclasses)
  simp only [one_mul,Nat.add_zero] at hb
  let q : ℝ := qK K
  let c := min a (κ*Real.log q)
  have hq : 1 ≤ q := (by norm_num : (1:ℝ)≤2).trans (qK_cast_ge_two (K:=K))
  have hqpos : 0 < q := qK_cast_pos (K:=K)
  have hjk : J ≤ k*J := Nat.le_mul_of_pos_left J hk
  have hd : (n+1)/2+J ≤ n := by omega
  have hp : q^((((n+1)/2:ℕ)):ℝ)/q^n ≤ (q^J)⁻¹ := by
    rw [Real.rpow_natCast,←one_div,div_le_div_iff₀ (pow_pos hqpos _) (pow_pos hqpos _),one_mul,←pow_add]
    exact pow_le_pow_right₀ hq hd
  have h₁ : (q^J)⁻¹ ≤ Real.exp (-c*n) := by
    rw [←one_div,inv_pow_eq q hqpos]
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_right (min_le_right a (κ*Real.log q)) (Nat.cast_nonneg (α:=ℝ) n)
    have h₂ := mul_le_mul_of_nonneg_left hJ (Real.log_nonneg hq)
    dsimp only [c]; linarith
  have h₂ : Real.exp (-a*(n:ℝ)) ≤ Real.exp (-c*n) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (Nat.cast_nonneg _))
  apply hb.trans
  calc
    _ ≤ C*Real.exp (-c*n)*M + 2*k*(2*Real.exp (-c*n)+2*Real.exp (-c*n)) :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hC) hM.le)
        (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
          (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hp.trans h₁) (by norm_num))) (by positivity))
    _ = _ := by ring

end SuperPolyChar2.Part41j
