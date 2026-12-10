import SuperPolyChar2.Part38aCriticalBoundary
import SuperPolyChar2.Part35cGowersSarnakGvNBdhSuperPoly
import SuperPolyChar2.Part39nUniformWalshSqrt

/-! # Endpoint estimates for Gowers norms, ANF phases, finite-complexity systems and BDH -/

namespace SuperPolyChar2.Part39k

open Polynomial Filter
open Char2Chowla.Part1 Char2Chowla.Part25b1 Char2Chowla.Part25d1
open Char2Chowla.Part25d2 Char2Chowla.Part25d3 Char2Chowla.Part27a1
open Char2Chowla.Part30a Char2Chowla.Part30c
open SuperPolyChar2.Part35 SuperPolyChar2.Part38
open scoped Classical

attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The exponent of the uniform Walsh endpoint at multiplicity `k`. -/
noncomputable def endpoint (k n : ℕ) : ℝ :=
  criticalExponent (16 * (k : ℝ) * Real.log 2) (Real.log n)

private theorem diagonal_endpoint {k p : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      1 / (qK K : ℝ)^n ≤ C * Real.exp ((p : ℝ)*endpoint k n) := by
  let l := Real.log 2
  have hl : 0 < l := Real.log_pos (by norm_num)
  have ha : 1 ≤ 16 * (k : ℝ) * l := by
    have hkr : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    have hhalf : 1/2 ≤ l := by dsimp [l]; linarith [Real.log_two_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_left hhalf (by positivity : (0:ℝ) ≤ k)]
  obtain ⟨C,hC,he⟩ := inv_qpow_le_exp_superpoly_35 K ((p : ℝ)/l)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    eventually_ge_atTop ⌈Real.exp (Real.exp 1)⌉₊] with n hn hr
  have hx : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL : Real.exp 1 ≤ Real.log n :=
    (Real.le_log_iff_exp_le hx).mpr ((Nat.le_ceil _).trans (by exact_mod_cast hr))
  have hLp : 0 < Real.log (n : ℝ) := (Real.exp_pos _).trans_le hL
  have hU : 1 ≤ Real.log (Real.log (n : ℝ)) := (Real.le_log_iff_exp_le hLp).mpr hL
  have hUU := Real.log_nonneg hU
  have hLa := Real.log_nonneg ha
  refine (he n hn).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
  have hraw : -(Real.log n * Real.log (Real.log n))/l ≤ endpoint k n := by
    unfold endpoint criticalExponent
    change _ ≤ _ / l
    apply div_le_div_of_nonneg_right _ hl.le
    nlinarith only [mul_nonneg hLp.le hUU, mul_nonneg hLp.le (show 0 ≤
      2 + Real.log (16 * (k : ℝ) * l) + l by linarith)]
  convert mul_le_mul_of_nonneg_left hraw (Nat.cast_nonneg p) using 1
  ring

/-- Critical bound for the actual Gowers norm, with the loss from the norm root explicit. -/
theorem critical_gowers {s L : ℕ} (hs : 2 ≤ s) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ h : Fin L → K[X],
      Function.Injective h → (∀ i, (h i).natDegree < n) →
      (gowersNormPow s (prodMuOnVnK K h n))^((1 : ℝ)/(2:ℝ)^s) ≤
        C * Real.exp (endpoint (L*2^(s-2)) n / (2:ℝ)^(s-1)) := by
  let k := L*2^(s-2)
  have hk : 1 ≤ k := Nat.mul_pos hL (by positivity)
  obtain ⟨A,hA,hdiag⟩ := diagonal_endpoint (K := K) (p := 2) hk
  obtain ⟨N,hW⟩ := uniform_walsh_critical_eventually (K := K) hk
  let B : ℝ := ((L*L*2^(s-2) : ℕ) : ℝ) * A + 9
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B^((1:ℝ)/(2:ℝ)^s), Real.rpow_pos_of_pos hB _,?_⟩
  filter_upwards [hdiag, eventually_ge_atTop N, eventually_ge_atTop (1:ℕ)]
    with n hd hn hn1 h hinj hdeg
  let E := endpoint k n
  have hraw := gowersNormPow_le_of_walsh_bound_K hs hn1 hinj hdeg
    (B := 3*Real.exp E) (by positivity) (hW n hn)
  have hb : gowersNormPow s (prodMuOnVnK K h n) ≤ B * Real.exp (2*E) := by
    refine hraw.trans ?_
    have hw2 : (3 * Real.exp E)^2 = 9 * Real.exp (2*E) := by
      rw [mul_pow, ← Real.exp_nat_mul]; norm_num
    rw [hw2]
    have hd' : 1/(qK K : ℝ)^n ≤ A * Real.exp (2*E) := hd
    calc _ ≤ ((L*L*2^(s-2) : ℕ) : ℝ) * (A*Real.exp (2*E)) + 9*Real.exp (2*E) := by
              rw [div_eq_mul_one_div]; gcongr
         _ = _ := by dsimp [B]; ring
  have hpow := Real.rpow_le_rpow (gowersNormPow_nonneg s (by omega) _) hb
    (by positivity : 0 ≤ (1:ℝ)/(2:ℝ)^s)
  rw [Real.mul_rpow hB.le (Real.exp_pos _).le, ← Real.exp_mul] at hpow
  convert hpow using 2
  congr 1
  have heq : s = (s-1)+1 := by omega
  rw [show (2:ℝ)^s = (2:ℝ)^(s-1)*2 from by conv_lhs => rw [heq, pow_succ]]
  dsimp [E,k]
  ring

/-- Endpoint for correlation with an ANF phase of degree at most `D`. -/
theorem critical_anf {D L : ℕ} (hD : 1 ≤ D) (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ h : Fin L → K[X],
      Function.Injective h → (∀ i, (h i).natDegree < n) →
      ∀ Φ : K[X] → ZMod 2, ANFDegreeLe D Φ →
        |fullSpacePhaseCorrK K h n Φ| ≤
          C * Real.exp (endpoint (L*2^(D-1)) n / (2:ℝ)^(D-1)) := by
  let k := L*2^(D-1)
  have hk : 1 ≤ k := Nat.mul_pos hL (by positivity)
  obtain ⟨A,hA,hdiag⟩ := diagonal_endpoint (K := K) (p := 1) hk
  obtain ⟨N,hW⟩ := uniform_walsh_critical_eventually (K := K) hk
  let B : ℝ := ((L*L*2^(D-1) : ℕ) : ℝ)*A+3
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B^((1:ℝ)/(2:ℝ)^(D-1)), Real.rpow_pos_of_pos hB _,?_⟩
  filter_upwards [hdiag,eventually_ge_atTop N,eventually_ge_atTop (1:ℕ)]
    with n hd hn hn1 h hinj hdeg Φ hΦ
  let E := endpoint k n
  have hraw := abs_fullSpacePhaseCorrK_pow_le_of_walsh_bound hD hn1 hinj hdeg hΦ
    (B := 3*Real.exp E) (by positivity) (hW n hn)
  have hb : |fullSpacePhaseCorrK K h n Φ|^(2^(D-1)) ≤ B * Real.exp E := by
    have hd' : 1/(qK K : ℝ)^n ≤ A * Real.exp E := by simpa [E] using hd
    refine hraw.trans ?_
    calc _ ≤ ((L*L*2^(D-1) : ℕ) : ℝ) * (A*Real.exp E) + 3*Real.exp E := by
                rw [div_eq_mul_one_div]; gcongr
         _ = _ := by dsimp [B]; ring
  have hpow := Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) hb
    (by positivity : 0 ≤ (1:ℝ)/(2:ℝ)^(D-1))
  rw [← Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel (by positivity), Real.rpow_one,
    Real.mul_rpow hB.le (Real.exp_pos _).le, ← Real.exp_mul] at hpow
  simpa [div_eq_mul_inv, E,k] using hpow

/-- The exponent for a system of complexity `s` is evaluated at its polynomial
input degree `n + sysDegShift Ψ`. The degree shift depends only on the system. -/
theorem critical_gvn {t d s : ℕ} (hs : 1 ≤ s) (Ψ : PolyAffineSystem t d)
    (hcomp : HasCSComplexityLe Ψ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |linearConfigAvg Ψ n (fun _ x => (Char2Chowla.Part5.muZMod2 x : ℝ))| ≤
        C * Real.exp (endpoint (2^(s-1)) (n+sysDegShift Ψ) / (2:ℝ)^s) := by
  obtain ⟨N,V,hV,hgvn⟩ := thm_poly_generalized_von_neumann hs Ψ hcomp
  obtain ⟨C,hC,hU⟩ := critical_gowers (K := ZMod 2) (s := s+1) (L := 1) (by omega) (by decide)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hU
  refine ⟨V*C, mul_pos hV hC,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M,eventually_ge_atTop (1:ℕ)]
    with n hn hm hn1
  let m := n+sysDegShift Ψ
  have h := hgvn n hn (fun _ x => (Char2Chowla.Part5.muZMod2 x : ℝ))
    (fun _ x => by exact_mod_cast Char2Chowla.Part17a.abs_muZMod2_le_one x)
  have hu := hM m (by dsimp [m]; omega) (fun _ : Fin 1 => (0 : (ZMod 2)[X]))
    (fun i j _ => Subsingleton.elim i j) (fun _ => by simp [m]; omega)
  rw [prodMuOnVnK_ZMod2_eq_prodMuOnVn] at hu
  have heq : (fun g : degreeLT (ZMod 2) m =>
      (Char2Chowla.Part5.muZMod2 (X^m + g.1) : ℝ)) =
      prodMuOnVn (fun _ : Fin 1 => (0 : (ZMod 2)[X])) m := by
    funext g; simp [prodMuOnVn]
  rw [heq] at h
  have hinst (i j : Fintype (degreeLT (ZMod 2) m)) (g : degreeLT (ZMod 2) m → ℝ) :
      @gowersNormPow _ _ i (s+1) g = @gowersNormPow _ _ j (s+1) g := by rw [Subsingleton.elim i j]
  rw [hinst _ (fintypeDegreeLTK (ZMod 2) m)] at h
  have hh := h.trans (mul_le_mul_of_nonneg_left hu hV.le)
  simpa only [Nat.add_sub_cancel, one_mul, show s+1-2 = s-1 by omega, mul_assoc,m] using hh

/-- Endpoint for level-one BDH variance, uniform in the modulus degree. -/
theorem critical_bdh {L : ℕ} (hL : 1 ≤ L) :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, 1 ≤ D → D < n → ∀ h : Fin L → K[X],
      Function.Injective h → (∀ i, (h i).natDegree < n) →
        bdhVarianceK K h n D ≤ (1+(L:ℝ)^2)*(qK K : ℝ)^((D:ℤ)-n) +
          3*Real.exp (endpoint (L*2) n) := by
  obtain ⟨N,hW⟩ := uniform_walsh_critical_eventually (K := K) (k := L*2) (by omega)
  filter_upwards [eventually_ge_atTop N] with n hn D hD hDn h hi hh
  exact bdh_variance_le_of_walsh_bound_K hL hD hDn hi hh (by positivity)
    (fun shifts hinj hdeg => hW n hn shifts hinj hdeg 0)

/-- Absolute error in the single-function level-one BDH asymptotic. -/
theorem critical_bdh_single :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, 1 ≤ D → D < n →
      |bdhVarianceK K (fun _ : Fin 1 => (0 : K[X])) n D -
        (1-1/(qK K : ℝ))*(qK K : ℝ)^((D:ℤ)-n)| ≤ 3*Real.exp (endpoint 2 n) := by
  obtain ⟨N,hW⟩ := uniform_walsh_critical_eventually (K := K) (k := 2) (by decide)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2:ℕ)] with n hn hn2 D hD hDn
  exact bdh_variance_single_abs_sub_le_of_walsh_bound_K hn2 hD hDn (by positivity)
    (fun shifts hi hh => hW n hn shifts hi hh 0)

/-- A margin `v` inside the critical BDH range gives relative error at most
`6 exp(-v)`, uniformly in both the margin and the level. -/
theorem critical_bdh_relative :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, 1 ≤ D → D < n → ∀ v : ℝ,
      ((n-D : ℕ) : ℝ)*Real.log (qK K : ℝ) ≤ -endpoint 2 n - v →
        |bdhVarianceK K (fun _ : Fin 1 => (0 : K[X])) n D /
          ((1-1/(qK K : ℝ))*(qK K : ℝ)^((D:ℤ)-n)) - 1| ≤ 6*Real.exp (-v) := by
  filter_upwards [critical_bdh_single (K := K)] with n h D hD hDn v hv
  have hq := qK_cast_ge_two (K := K)
  have hp : 0 < (qK K : ℝ) := by linarith
  have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hq
  have hf : 0 < 1-1/(qK K : ℝ) := by linarith
  let V := bdhVarianceK K (fun _ : Fin 1 => (0 : K[X])) n D
  let M := (1-1/(qK K : ℝ))*(qK K : ℝ)^((D:ℤ)-n)
  have hm : 0 < M := by dsimp [M]; positivity
  change |V/M-1| ≤ _
  rw [show V/M-1 = (V-M)/M by field_simp, abs_div, abs_of_pos hm]
  have he : ((qK K : ℝ)^((D:ℤ)-n))⁻¹ = Real.exp (((n-D : ℕ) : ℝ)*Real.log (qK K : ℝ)) := by
    rw [← zpow_neg, show -((D:ℤ)-n) = ((n-D : ℕ) : ℤ) by omega, zpow_natCast,
      mul_comm, Real.exp_mul, Real.exp_log hp, Real.rpow_natCast]
  have hc : 3 / (1-1/(qK K : ℝ)) ≤ 6 := (div_le_iff₀ hf).mpr (by linarith)
  calc
    _ ≤ 3*Real.exp (endpoint 2 n)/M := div_le_div_of_nonneg_right (h D hD hDn) hm.le
    _ = 3/(1-1/(qK K : ℝ)) * Real.exp (endpoint 2 n + ((n-D : ℕ) : ℝ)*Real.log (qK K : ℝ)) := by
      rw [Real.exp_add, ← he]; dsimp [M]; rw [div_mul_eq_div_div]; ring
    _ ≤ _ := mul_le_mul hc (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by norm_num)

private theorem sqrt_input {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      1 / (qK (ZMod 2) : ℝ)^n ≤ Real.exp (-c*Real.sqrt n) ∧
      ∀ h : Fin k → (ZMod 2)[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
        ∀ γ : (ZMod 2)[X] →+ ZMod 2,
          |fullSpaceWalshCorrK (ZMod 2) h n γ| ≤ Real.exp (-c*Real.sqrt n) := by
  obtain ⟨a,ha,hw⟩ := SuperPolyChar2.Part39n.moving_walsh_sqrt_F2 hk
  let c := min a (Real.log 2)
  have hc : 0 < c := lt_min ha (Real.log_pos (by norm_num))
  refine ⟨c,hc,?_⟩
  filter_upwards [hw,eventually_ge_atTop (1:ℕ)] with n h hn
  have hs := Real.sqrt_nonneg (n:ℝ)
  have ht : Real.sqrt (n:ℝ) ≤ n := by
    have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hn1)]⟩
  constructor
  · have hq : qK (ZMod 2) = 2 := by norm_num [qK, ZMod.card]
    rw [hq, Nat.cast_ofNat, one_div, ← Real.exp_log (by norm_num : (0:ℝ)<2),
      ← Real.exp_nat_mul, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul (min_le_right a (Real.log 2)) ht hs (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
    linarith
  · intro shifts hi hd γ
    exact (h shifts hi hd γ).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left a _)) hs))

/-- Square-root exponential Gowers uniformity over the binary field, at every fixed order. -/
theorem sqrt_gowers {s L : ℕ} (hs : 2 ≤ s) (hL : 1 ≤ L) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ h : Fin L → (ZMod 2)[X],
      Function.Injective h → (∀ i, (h i).natDegree < n) →
      (@gowersNormPow _ _ (fintypeDegreeLTK (ZMod 2) n) s (prodMuOnVnK (ZMod 2) h n))^((1:ℝ)/(2:ℝ)^s) ≤
        C*Real.exp (-c*Real.sqrt n) := by
  obtain ⟨c,hc,hw⟩ := sqrt_input (k := L*2^(s-2)) (Nat.mul_pos hL (by positivity))
  let A : ℝ := ((L*L*2^(s-2) : ℕ) : ℝ)+1
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨c/(2:ℝ)^s, A^((1:ℝ)/(2:ℝ)^s), by positivity, by positivity,?_⟩
  filter_upwards [hw,eventually_ge_atTop (1:ℕ)] with n hw hn h hi hd
  let E := Real.exp (-c*Real.sqrt n)
  have hE : E ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _))
  have hraw := gowersNormPow_le_of_walsh_bound_K hs hn hi hd (B := E) (Real.exp_pos _).le hw.2
  have hb : @gowersNormPow _ _ (fintypeDegreeLTK (ZMod 2) n) s (prodMuOnVnK (ZMod 2) h n) ≤ A*E := by
    refine hraw.trans ?_
    rw [div_eq_mul_one_div]
    calc _ ≤ ((L*L*2^(s-2):ℕ):ℝ)*E + E :=
           add_le_add (mul_le_mul_of_nonneg_left hw.1 (Nat.cast_nonneg (L*L*2^(s-2))))
             (by rw [sq]; exact mul_le_of_le_one_right (Real.exp_pos _).le hE)
         _ = _ := by dsimp only [A]; ring
  have hp := Real.rpow_le_rpow (@gowersNormPow_nonneg _ _ (fintypeDegreeLTK (ZMod 2) n) s (by omega) _) hb
    (by positivity : 0 ≤ (1:ℝ)/(2:ℝ)^s)
  rw [Real.mul_rpow hA.le (Real.exp_pos _).le, ← Real.exp_mul] at hp
  convert hp using 2
  congr 1
  ring

/-- Square-root exponential orthogonality to bounded-degree ANF phases. -/
theorem sqrt_anf {D L : ℕ} (hD : 1 ≤ D) (hL : 1 ≤ L) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ h : Fin L → (ZMod 2)[X],
      Function.Injective h → (∀ i, (h i).natDegree < n) →
      ∀ Φ : (ZMod 2)[X] → ZMod 2, ANFDegreeLe D Φ →
        |fullSpacePhaseCorrK (ZMod 2) h n Φ| ≤ C*Real.exp (-c*Real.sqrt n) := by
  obtain ⟨c,hc,hw⟩ := sqrt_input (k := L*2^(D-1)) (Nat.mul_pos hL (by positivity))
  let A : ℝ := ((L*L*2^(D-1) : ℕ) : ℝ)+1
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨c/(2:ℝ)^(D-1), A^((1:ℝ)/(2:ℝ)^(D-1)), by positivity, by positivity,?_⟩
  filter_upwards [hw,eventually_ge_atTop (1:ℕ)] with n hw hn h hi hd Φ hΦ
  let E := Real.exp (-c*Real.sqrt n)
  have hraw := abs_fullSpacePhaseCorrK_pow_le_of_walsh_bound hD hn hi hd hΦ
    (B := E) (Real.exp_pos _).le hw.2
  have hb : |fullSpacePhaseCorrK (ZMod 2) h n Φ|^(2^(D-1)) ≤ A*E := by
    refine hraw.trans ?_
    rw [div_eq_mul_one_div]
    calc _ ≤ ((L*L*2^(D-1):ℕ):ℝ)*E + E :=
            add_le_add (mul_le_mul_of_nonneg_left hw.1 (Nat.cast_nonneg (L*L*2^(D-1)))) le_rfl
         _ = _ := by dsimp only [A]; ring
  have hp := Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) hb
    (by positivity : 0 ≤ (1:ℝ)/(2:ℝ)^(D-1))
  rw [← Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_mul (abs_nonneg _),
    mul_one_div_cancel (by positivity), Real.rpow_one, Real.mul_rpow hA.le (Real.exp_pos _).le,
    ← Real.exp_mul] at hp
  convert hp using 2
  congr 1
  ring

/-- Square-root exponential cancellation in every fixed finite-complexity
binary polynomial affine system. -/
theorem sqrt_gvn {t d s : ℕ} (hs : 1 ≤ s) (Ψ : PolyAffineSystem t d)
    (hcomp : HasCSComplexityLe Ψ s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |linearConfigAvg Ψ n (fun _ x => (Char2Chowla.Part5.muZMod2 x : ℝ))| ≤
        C * Real.exp (-c*Real.sqrt n) := by
  obtain ⟨N,V,hV,hgvn⟩ := thm_poly_generalized_von_neumann hs Ψ hcomp
  obtain ⟨c,C,hc,hC,hU⟩ := sqrt_gowers (s := s+1) (L := 1) (by omega) (by decide)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hU
  refine ⟨c,V*C,hc,mul_pos hV hC,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M,eventually_ge_atTop (1:ℕ)]
    with n hn hm hn1
  let m := n+sysDegShift Ψ
  have h := hgvn n hn (fun _ x => (Char2Chowla.Part5.muZMod2 x : ℝ))
    (fun _ x => by exact_mod_cast Char2Chowla.Part17a.abs_muZMod2_le_one x)
  have hu := hM m (by dsimp [m]; omega) (fun _ : Fin 1 => (0 : (ZMod 2)[X]))
    (fun i j _ => Subsingleton.elim i j) (fun _ => by simp [m]; omega)
  rw [prodMuOnVnK_ZMod2_eq_prodMuOnVn] at hu
  have heq : (fun g : degreeLT (ZMod 2) m =>
      (Char2Chowla.Part5.muZMod2 (X^m + g.1) : ℝ)) =
      prodMuOnVn (fun _ : Fin 1 => (0 : (ZMod 2)[X])) m := by
    funext g; simp [prodMuOnVn]
  rw [heq] at h
  have hinst (i j : Fintype (degreeLT (ZMod 2) m)) (g : degreeLT (ZMod 2) m → ℝ) :
      @gowersNormPow _ _ i (s+1) g = @gowersNormPow _ _ j (s+1) g := by rw [Subsingleton.elim i j]
  rw [hinst _ (fintypeDegreeLTK (ZMod 2) m)] at h
  have hmn : (n:ℝ) ≤ m := by exact_mod_cast (Nat.le_add_right n (sysDegShift Ψ))
  have he := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hmn) (neg_nonpos.mpr hc.le))
  exact (h.trans (mul_le_mul_of_nonneg_left hu hV.le)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left he (mul_pos hV hC).le)

/-- Square-root exponential error in the binary level-one variance. -/
theorem sqrt_bdh {L : ℕ} (hL : 1 ≤ L) : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, 1 ≤ D → D < n → ∀ h : Fin L → (ZMod 2)[X],
      Function.Injective h → (∀ i, (h i).natDegree < n) →
        bdhVarianceK (ZMod 2) h n D ≤ (1+(L:ℝ)^2)*(qK (ZMod 2) : ℝ)^((D:ℤ)-n) +
          Real.exp (-c*Real.sqrt n) := by
  obtain ⟨c,hc,hw⟩ := sqrt_input (k := L*2) (by omega)
  refine ⟨c,hc,?_⟩
  filter_upwards [hw] with n hw D hD hDn h hi hh
  exact bdh_variance_le_of_walsh_bound_K hL hD hDn hi hh (Real.exp_pos _).le
    (fun shifts hinj hdeg => hw.2 shifts hinj hdeg 0)

/-- Square-root exponential absolute error in the binary single-function BDH asymptotic. -/
theorem sqrt_bdh_single : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, 1 ≤ D → D < n →
      |bdhVarianceK (ZMod 2) (fun _ : Fin 1 => (0 : (ZMod 2)[X])) n D -
        (1-1/(qK (ZMod 2) : ℝ))*(qK (ZMod 2) : ℝ)^((D:ℤ)-n)| ≤ Real.exp (-c*Real.sqrt n) := by
  obtain ⟨c,hc,hw⟩ := sqrt_input (k := 2) (by decide)
  refine ⟨c,hc,?_⟩
  filter_upwards [hw,eventually_ge_atTop (2:ℕ)] with n hw hn D hD hDn
  exact bdh_variance_single_abs_sub_le_of_walsh_bound_K hn hD hDn (Real.exp_pos _).le
    (fun shifts hi hh => hw.2 shifts hi hh 0)

end SuperPolyChar2.Part39k
