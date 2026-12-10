import SuperPolyChar2.Part39iMovingWitness
import SuperPolyChar2.Part39hChowlaSqrt

/-! # Uniform square-root exponential Walsh decay with moving shifts over the binary field -/

namespace SuperPolyChar2.Part39n

open Filter Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27b2D Char2Chowla.Part30a
open SuperPolyChar2.Part39d SuperPolyChar2.Part39g SuperPolyChar2.Part39i
open scoped Topology Classical

private theorem surviving_axes {A k n : ℕ} (hA : 1 < A) (hn : 2*k^2+4 ≤ n)
    (hsmall : (n : ℝ)^2 * (1/Real.sqrt A) ≤ 1) :
    1 < A-k^2*n ∧ 1/Real.sqrt ((A-k^2*n : ℕ) : ℝ) ≤ 2*(1/Real.sqrt A) := by
  have ha : (0 : ℝ) < A := by exact_mod_cast (Nat.zero_lt_of_lt hA)
  have hden := Real.sqrt_pos.mpr ha
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hns : (n : ℝ)^2 ≤ Real.sqrt A := by
    have hv := mul_le_mul_of_nonneg_right hsmall hden.le
    rwa [mul_assoc, one_div_mul_cancel hden.ne', mul_one, one_mul] at hv
  have hl : (n : ℝ) ≤ Real.sqrt A := le_trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hn1)]) hns
  have haN : n*n ≤ A := by
    have hsq := mul_self_le_mul_self (Nat.cast_nonneg n) hl
    rw [← sq (Real.sqrt (A : ℝ)), Real.sq_sqrt ha.le] at hsq
    exact_mod_cast hsq
  have h2 := Nat.mul_le_mul_right n hn
  have hn0 : n ≥ 1 := by omega
  have hbound : 2*(k^2*n)+2 ≤ A := by
    rw [Nat.add_mul,Nat.mul_assoc] at h2
    omega
  have hb0 : 1 < A-k^2*n := by omega
  refine ⟨hb0,?_⟩
  have hpos : 0 < Real.sqrt ((A-k^2*n : ℕ) : ℝ) := Real.sqrt_pos.mpr
    (by exact_mod_cast (Nat.zero_lt_of_lt hb0))
  have hfour : (A : ℝ) ≤ 4*((A-k^2*n : ℕ) : ℝ) := by
    exact_mod_cast (show A ≤ 4*(A-k^2*n) by omega)
  have hden' := Real.sqrt_le_sqrt hfour
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)] at hden'
  norm_num at hden'
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hpos hden, one_mul]
  exact hden'

/-- Both the degree threshold and the saving are uniform over distinct shifts whose
degrees are below the summation degree, as well as over all additive characters. -/
theorem moving_walsh_sqrt_F2 {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ h : Fin k → (ZMod 2)[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
      ∀ γ : (ZMod 2)[X] →+ ZMod 2,
        |fullSpaceWalshCorrK (ZMod 2) h n γ| ≤ Real.exp (-c * Real.sqrt n) := by
  obtain ⟨c,hc,C,hC,hcert⟩ := witness_certificate_eventually k hk
  let L : ℝ := 2000*((k:ℝ)+1)
  have hL : 0 < L := by dsimp [L]; positivity
  let b := (Real.log 2/8)/L
  have hb : 0 < b := div_pos (by positivity) hL
  let v := min c b
  have hv : 0 < v := lt_min hc hb
  let D : ℝ := C+2+(k:ℝ)^2
  obtain ⟨N,hN⟩ := exists_nat_gt ((2:ℝ)^k*D)
  refine ⟨v/2,by positivity,?_⟩
  filter_upwards [hcert 10, eventually_ge_atTop (2*k^2+4), eventually_ge_atTop N,
    absorb_polynomial (P := 2) hv, absorb_polynomial (P := 2*k+2) hv] with n hn hnK hnN hpoly2 habs
  intro h hinj hhlt γ
  let r := witnessRadius k n
  let d := (n+r)/2
  let m := n-d
  let X := Real.exp (-v * Real.sqrt n)
  have hX : 0 < X := Real.exp_pos _
  have hq : qK (ZMod 2) = 2 := by decide
  obtain ⟨hr,_,hroot,hdeg,hsum,a,budget,haxis⟩ := hn
  have hr10 : 10 ≤ r := hr.le
  obtain ⟨hA,hIq⟩ := iq_sqrt_error (K := ZMod 2) hr10 (by decide)
  have hExp : Real.exp (-c*Real.sqrt n) ≤ X :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (Real.sqrt_nonneg _))
  have hIqX : Real.exp (-(Real.log 2/8)*r) ≤ X := by
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left hroot hb.le
    change b*Real.sqrt n ≤ b*(L*r) at h1
    have he : b*(L*r) = (Real.log 2/8)*r := by dsimp [b]; field_simp
    rw [he] at h1
    have h2 := mul_le_mul_of_nonneg_right (show v ≤ b from min_le_right ..) (Real.sqrt_nonneg n)
    linarith
  have hsmall : (n:ℝ)^2 * (1 / Real.sqrt (Iq (ZMod 2) r : ℝ)) ≤ 1 :=
    ((mul_le_mul_of_nonneg_left (hIq.trans hIqX) (sq_nonneg _)).trans hpoly2).trans
      (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hv.le (Real.sqrt_nonneg n)]))
  obtain ⟨haxes,hrec⟩ := surviving_axes hA hnK hsmall
  have hbound := fullSpaceWalshCorrK_prime_witness_bound budget (by omega) h hinj hhlt γ
    (markerDegree r) (markerDegree_injective r) (fun i => (hdeg i).1) (fun i => (hdeg i).2) hsum haxes
  have hrow : axisError (ZMod 2) k m (16*r) (4*r) (128*r^2) a ≤ C*X := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hExp hC.le)
    simpa [axisError,hq,m,d,r] using haxis
  have hqexp : (qK (ZMod 2) : ℝ)^(-((4*r : ℕ) : ℤ)) ≤ X := by
    rw [hq]
    change (2:ℝ)^(-((4*r : ℕ) : ℤ)) ≤ X
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    refine le_trans (Real.exp_le_exp.mpr ?_) hIqX
    push_cast
    nlinarith [mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) (Nat.cast_nonneg r)]
  have hdR : (d:ℝ) ≤ n := by exact_mod_cast (show d ≤ n by have := budget.split; omega)
  have hcol : (k:ℝ)^2*d*(qK (ZMod 2):ℝ)^(-((4*r : ℕ) : ℤ)) ≤ (k:ℝ)^2*n*X :=
    mul_le_mul (mul_le_mul_of_nonneg_left hdR (sq_nonneg _)) hqexp (by positivity) (by positivity)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlast := hrec.trans (mul_le_mul_of_nonneg_left (hIq.trans hIqX) (by norm_num : (0:ℝ)≤2))
  have hcombined : axisError (ZMod 2) k m (16*r) (4*r) (128*r^2) a +
      (k:ℝ)^2*d*(qK (ZMod 2):ℝ)^(-((4*r : ℕ) : ℤ)) +
      1/Real.sqrt ((Iq (ZMod 2) r-k^2*n : ℕ):ℝ) ≤ D*n*X := by
    refine (add_le_add (add_le_add hrow hcol) hlast).trans ?_
    dsimp only [D]
    have hscale := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn1 (show 0 ≤ C+2 by linarith)) hX.le
    linarith only [hscale]
  have hcN : (2:ℝ)^k*D ≤ n := hN.le.trans (by exact_mod_cast hnN)
  calc _ ≤ _ := hbound
    _ ≤ (n:ℝ)^k*(2*n:ℝ)^k*(D*n*X) := mul_le_mul_of_nonneg_left hcombined (by positivity)
    _ = (n:ℝ)^(2*k+1)*((2:ℝ)^k*D)*X := by rw [mul_pow, pow_succ, two_mul, pow_add]; ring
    _ ≤ (n:ℝ)^(2*k+1)*(n:ℝ)*X := by gcongr
    _ = (n:ℝ)^(2*k+2)*X := by rw [← pow_succ]
    _ ≤ _ := habs

end SuperPolyChar2.Part39n
