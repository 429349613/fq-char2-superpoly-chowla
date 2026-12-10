import SuperPolyChar2.Part39dWitnessParameters
import SuperPolyChar2.Part39gWitnessClosure

/-! # Square-root exponential decay for fixed-shift Chowla correlations over the binary field -/

namespace SuperPolyChar2.Part39h

open Filter Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27b2D
open SuperPolyChar2.Part39d SuperPolyChar2.Part39g
open scoped Topology Classical

/-- The decay constant depends only on the number of shifts. The threshold may
depend on the shifts. The average is over all monic polynomials of degree `n`. -/
theorem chowla_sqrt_F2 {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ h : Fin k → (ZMod 2)[X], Function.Injective h →
      ∀ᶠ n : ℕ in atTop,
        |fullSpaceCorrK (ZMod 2) h n| ≤ Real.exp (-c * Real.sqrt n) := by
  classical
  obtain ⟨c, hc, C, hC, hcert⟩ := witness_certificate_eventually k hk
  let L : ℝ := 2000 * ((k : ℝ) + 1)
  have hL : 0 < L := by dsimp [L]; positivity
  let b : ℝ := (Real.log 2 / 8) / L
  have hb : 0 < b := div_pos (by positivity) hL
  let v := min c b
  have hv : 0 < v := lt_min hc hb
  refine ⟨v/2, by positivity, fun h hinj => ?_⟩
  let R := max 10 (Finset.univ.sup fun i => (h i).natDegree)
  have hh (i : Fin k) : (h i).natDegree ≤ R := (Finset.le_sup
    (f := fun i => (h i).natDegree) (Finset.mem_univ i)).trans (le_max_right ..)
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ)^k * (C+1))
  filter_upwards [hcert R, eventually_ge_atTop (R+1), eventually_ge_atTop N,
    absorb_polynomial (P := 2*k+1) hv] with n hn hnR hnN habs
  let r := witnessRadius k n
  let d := (n+r)/2
  let m := n-d
  obtain ⟨hr,hRJ,hroot,hdeg,hsum,a,budget,haxis⟩ := hn
  have hrl : 10 ≤ r := le_trans (le_max_left ..) hr.le
  obtain ⟨haxes, hiq⟩ := iq_sqrt_error (K := ZMod 2) hrl (by decide)
  have hbound := fullSpaceCorrK_prime_witness_bound budget h hinj hh
    (fun i => (hh i).trans_lt (by omega)) hr hRJ (markerDegree r)
    (markerDegree_injective r) (fun i => (hdeg i).1) (fun i => (hdeg i).2) hsum haxes
  have hq : qK (ZMod 2) = 2 := by decide
  have ha : axisError (ZMod 2) k m (16*r) (4*r) (128*r^2) a ≤
      C * Real.exp (-c * Real.sqrt n) := by simpa [axisError,hq,m,d,r] using haxis
  have hvc : v ≤ c := min_le_left .. 
  have hvb : v ≤ b := min_le_right ..
  have hExp : Real.exp (-c * Real.sqrt n) ≤ Real.exp (-v * Real.sqrt n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hvc) (Real.sqrt_nonneg _))
  have hIqExp : Real.exp (-(Real.log 2 / 8) * r) ≤ Real.exp (-v * Real.sqrt n) := by
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left hroot hb.le
    have h2 := mul_le_mul_of_nonneg_right hvb (Real.sqrt_nonneg n)
    have he : b * (L * r) = (Real.log 2 / 8) * r := by dsimp [b]; field_simp
    change b * Real.sqrt n ≤ b * (L * r) at h1
    rw [he] at h1
    linarith
  have hper : axisError (ZMod 2) k m (16*r) (4*r) (128*r^2) a +
      1 / Real.sqrt (Iq (ZMod 2) r : ℝ) ≤ (C+1) * Real.exp (-v * Real.sqrt n) := by
    simpa [add_mul] using add_le_add (ha.trans (mul_le_mul_of_nonneg_left hExp hC.le))
      (hiq.trans hIqExp)
  have hscale : (2:ℝ)^k * (C+1) ≤ n := hN.le.trans (by exact_mod_cast hnN)
  calc
    _ ≤ _ := hbound
    _ ≤ (n : ℝ)^k * (2*n : ℝ)^k * ((C+1) * Real.exp (-v * Real.sqrt n)) :=
      mul_le_mul_of_nonneg_left hper (by positivity)
    _ = (n:ℝ)^(2*k) * ((2:ℝ)^k * (C+1)) * Real.exp (-v * Real.sqrt n) := by
      rw [mul_pow, two_mul, pow_add]; ring
    _ ≤ (n:ℝ)^(2*k+1) * Real.exp (-v * Real.sqrt n) := by
      rw [pow_succ]
      gcongr
    _ ≤ _ := habs

end SuperPolyChar2.Part39h
