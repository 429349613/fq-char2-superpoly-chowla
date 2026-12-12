import SuperPolyChar2.Part62Schedule

/-!
# Unmarked small sieve at logarithmic-square cutoff

The elementary progression bound applies to every small modulus. We
count the distinct moduli and absorb their total cost in its exponential
saving, leaving any prescribed inverse power of the degree.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter UniqueFactorizationMonoid
open Part46a Part46b Part46d Part46f Part46h1 Part47d Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section
open Part46i Part46j2 Part47a Part47e

private theorem unmarked_rows {f : Pol → ℤ} {n z k : ℕ} {h : Pol}
    (hh : h.natDegree < n) {L : ℝ} (hL : 0 ≤ L)
    (rows : ∀ M : Pol, M.Monic → |(classSum f n M 0 h:ℝ)| ≤ L) :
    |∑ F ∈ monics K n, roughWeight K z k F * (f (F+h):ℝ)| ≤
      2*(2:ℝ)^(k*z)*L := by
  let S := supports K z k
  let m := fun U : Finset Pol => ∏ P ∈ U, P
  let w := fun U : Finset Pol => (-1:ℝ)^U.card
  have hm (U) (hU : U ∈ S) : (m U).Monic ∧ (m U).natDegree ≤ k*z := by
    obtain ⟨a,b,_⟩ := modulus_spec K hU
    exact ⟨a,b.trans (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..))⟩
  have prog (M : Pol) (hM : M.Monic) : |(progressionSum n M h f:ℝ)| ≤ L := by
    rw [← shifted_divisor_row f M h hh]
    simpa [classSum] using rows M hM
  have main := small_typeI_weight_bound f h hh S m (modulus_injective K) hm w
    (fun i _ => by simp [w,abs_pow]) hL (fun M hM _ => prog M hM)
  have he (F : Pol) : divisorWeight S m w F = roughWeight K z k F :=
    (rough_weight_eq_moduli K z k F).symm
  simpa only [he, show qK K = 2 by decide, Nat.cast_ofNat] using main

private theorem unmarked_saving {δ : ℝ} (hd : 0 < δ) (T : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      2*(2:ℝ)^(depth n * cut n)*((2:ℝ)^n*(2:ℝ)^(-δ*n)) ≤
        (2:ℝ)^n/(n:ℝ)^T := by
  obtain ⟨c,hc⟩ := exists_nat_ge (3/δ)
  have hcδ : 3 ≤ δ*((c:ℝ)+1) := by
    have h := (div_le_iff₀ hd).mp hc
    linarith
  filter_upwards [range_data,lg_pow_small 4 ((c+1)*3),exp_pay T c,
    eventually_ge_atTop (c+1)] with n hr hlog hexp hn
  let D := depth n * cut n
  let r := n/(c+1)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : 1 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hn)
  have hD : D ≤ r := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    calc
      _ = (c+1)*D := mul_comm _ _
      _ ≤ (c+1)*(3*(lg n)^4) := Nat.mul_le_mul_left _ hr.weight
      _ ≤ _ := by simpa only [mul_assoc] using hlog
  have hrn : ((c:ℝ)+1)*(r:ℝ) ≤ n := by
    exact_mod_cast Nat.mul_div_le n (c+1)
  have hpow : (((1+D+r:ℕ):ℝ)) + -δ*n ≤ 0 := by
    have hle : ((1+D+r:ℕ):ℝ) ≤ 3*r := by exact_mod_cast (by omega : 1+D+r ≤ 3*r)
    have hs := mul_le_mul_of_nonneg_left hrn hd.le
    have hc' := mul_le_mul_of_nonneg_right hcδ (Nat.cast_nonneg r)
    linarith only [hs,hc',hle]
  have hsave : (2:ℝ)^(1+D+r)*(2:ℝ)^(-δ*n) ≤ 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hpow
  have hT : (n:ℝ)^T ≤ (2:ℝ)^r := by
    apply le_trans _ hexp
    gcongr
    linarith
  apply (le_div_iff₀ (pow_pos hn0 T)).mpr
  calc
    _ ≤ 2*(2:ℝ)^D*((2:ℝ)^n*(2:ℝ)^(-δ*n))*(2:ℝ)^r := by
      exact mul_le_mul_of_nonneg_left hT (by positivity)
    _ = (2:ℝ)^n*((2:ℝ)^(1+D+r)*(2:ℝ)^(-δ*n)) := by
      rw [pow_add, pow_add, pow_one]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hsave

/-- Arbitrary polynomial saving on the unmarked Bonferroni sum for a
fixed translate. The bound requires no coprimality of the small modulus
and the translate. -/
theorem outer_unmarked {f : Pol → ℤ} (ap : ElementaryAP f) (h : Pol) (T : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      |∑ F ∈ monics K n, roughWeight K (cut n) (depth n) F * (f (F+h):ℝ)| ≤
        (2:ℝ)^n/(n:ℝ)^T := by
  obtain ⟨δ, hd, rows⟩ := ap
  filter_upwards [rows, unmarked_saving hd T, eventually_ge_atTop (h.natDegree+1)]
    with n hrows hsave hn
  have hh : h.natDegree < n := hn
  apply le_trans _ hsave
  refine unmarked_rows hh (by positivity) ?_
  intro M hM
  simpa only [show qK K = 2 by decide, Nat.cast_ofNat] using hrows M 0 h hM hh

end
end SuperPolyChar2.Part62
