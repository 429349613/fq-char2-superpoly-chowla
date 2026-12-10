import SuperPolyChar2.Part40fChangeVariable

/-! # The inverse-density cost of sampling a bilinear sum on prime pairs -/

namespace SuperPolyChar2.Part42o
open Polynomial Finset Char2Chowla.Part27a1 SuperPolyChar2.Part40f
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

noncomputable def primeMask (P : K[X]) : ℝ := if Irreducible P then 1 else 0

omit [Fintype K] in
private theorem mask_bound (P : K[X]) : |primeMask P| ≤ 1 := by
  unfold primeMask; split_ifs <;> norm_num

private theorem prime_sum (n : ℕ) (f : K[X] → ℝ) :
    (∑ x : MonicDegK K n, primeMask x.1*f x.1) =
      ∑ P ∈ monicIrredFinsetK K n, f P := by
  unfold monicIrredFinsetK
  rw [Finset.sum_filter, Finset.sum_image (by exact fun a _ b _ e => Subtype.ext e)]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : Irreducible p.1 <;> simp [primeMask,h]

/-- The ordered prime-pair average in the normalization by the two prime counts. -/
noncomputable def primePairMean (f : K[X] → ℤ) (h : K[X]) (A B : ℕ) : ℝ :=
  (∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ monicIrredFinsetK K B, (f (Q*P+h) : ℝ)) /
    ((Iq K A:ℝ) * (Iq K B:ℝ))

variable [CharP K 2]

theorem primePairMean_exact (f : K[X] → ℤ) (h : K[X]) (A B : ℕ) :
    primePairMean f h A B =
      (((qK K:ℝ)^A/(Iq K A:ℝ))*((qK K:ℝ)^B/(Iq K B:ℝ))) *
        realWeightedShift f h A B primeMask primeMask := by
  have hs : (∑ x : MonicDegK K A, ∑ y : MonicDegK K B,
      primeMask x.1*primeMask y.1*(f (y.1*x.1+h):ℝ)) =
      ∑ P ∈ monicIrredFinsetK K A, ∑ Q ∈ monicIrredFinsetK K B, (f (Q*P+h):ℝ) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    calc
      _ = ∑ P ∈ monicIrredFinsetK K A, ∑ y : MonicDegK K B,
        primeMask y.1 * (f (y.1*P+h):ℝ) := prime_sum A _
      _ = _ := Finset.sum_congr rfl fun P _ => prime_sum B (fun Q => (f (Q*P+h):ℝ))
  have hq : (0:ℝ) < qK K := by exact_mod_cast (lt_of_lt_of_le (by decide : 0<2) (two_le_qK (K:=K)))
  rw [realWeightedShift, hs,primePairMean]
  field_simp [ne_of_gt hq]

private theorem inverse_density_le {n : ℕ} (hn : 1 ≤ n) : (qK K:ℝ)^n/(Iq K n:ℝ) ≤ 2*n := by
  have hq := two_le_qK (K:=K)
  have h := Iq_lower_bound (K:=K) hn
  have hpos : 0 < Iq K n := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, mul_zero,mul_zero] at h
    have := Nat.pow_pos (by omega : 0<qK K) (n:=n)
    omega
  apply (div_le_iff₀ (by exact_mod_cast hpos : (0:ℝ)<Iq K n)).mpr
  simpa only [mul_assoc] using (show (qK K:ℝ)^n ≤ 2*(n*(Iq K n:ℝ)) by exact_mod_cast h)

/-- A bound on arbitrary bounded real weights transfers to primes with an explicit cost. -/
theorem primePairMean_of_weighted {f : K[X] → ℤ} {h : K[X]} {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    {err : ℝ}
    (H : ∀ α β : K[X] → ℝ, (∀ x, |α x| ≤ 1) → (∀ x, |β x| ≤ 1) →
      |realWeightedShift f h A B α β| ≤ err) :
    |primePairMean f h A B| ≤ (4*A*B)*err := by
  rw [primePairMean_exact, abs_mul, abs_of_nonneg (by positivity)]
  have hb := H primeMask primeMask mask_bound mask_bound
  have hp := mul_le_mul (inverse_density_le (K:=K) hA) (inverse_density_le (K:=K) hB)
    (by positivity) (by positivity)
  calc
    _ ≤ ((2*A:ℝ)*(2*B:ℝ))*err := mul_le_mul hp hb (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- On a positive linear short-side interval the sampling cost is absorbed into a
smaller exponential rate. The constants and the lower endpoint are explicit. -/
theorem primePairMean_linear_band {f : K[X] → ℤ} {h : K[X]} {A B : ℕ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) {C b c θ : ℝ}
    (hC : 0 ≤ C) (hb : 0 < b) (hc : 0 < c) (hθ : 0 < θ) (hband : θ*(A+B:ℝ) ≤ B)
    (H : ∀ α β : K[X] → ℝ, (∀ x, |α x| ≤ 1) → (∀ x, |β x| ≤ 1) →
      |realWeightedShift f h A B α β| ≤ C*(Real.exp (-b*B)+Real.exp (-c*(A+B)))) :
    let r := min (b*θ) c / 2
    |primePairMean f h A B| ≤ (16*C/r^2)*Real.exp (-r*(A+B)) := by
  let n := (A:ℝ)+B
  let r := min (b*θ) c / 2
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hrb : 2*r ≤ b*θ := by dsimp [r]; linarith [min_le_left (b*θ) c]
  have hrc : 2*r ≤ c := by dsimp [r]; linarith [min_le_right (b*θ) c]
  have h1 : Real.exp (-b*B) ≤ Real.exp (-(2*r*n)) := by
    apply Real.exp_le_exp.mpr
    have hh : θ*n ≤ B := hband
    nlinarith [mul_le_mul_of_nonneg_right hrb hn, mul_le_mul_of_nonneg_left hh hb.le]
  have h2 : Real.exp (-c*n) ≤ Real.exp (-(2*r*n)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hrc hn]
  have hAB : (A:ℝ)*B ≤ n^2 := by
    rw [sq]
    exact mul_le_mul (by dsimp [n]; linarith [Nat.cast_nonneg (α:=ℝ) B] : (A:ℝ) ≤ n)
      (by dsimp [n]; linarith [Nat.cast_nonneg (α:=ℝ) A] : (B:ℝ) ≤ n) (by positivity) hn
  have hpow : n^2 ≤ (2/r^2)*Real.exp (r*n) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    nlinarith [Real.quadratic_le_exp_of_nonneg (mul_nonneg hr.le hn)]
  have ht := primePairMean_of_weighted hA hB H
  change _ ≤ 16*C/r^2*Real.exp (-r*n)
  calc
    _ ≤ (4*A*B)*(C*(Real.exp (-b*B)+Real.exp (-c*n))) := ht
    _ ≤ (4*n^2)*(C*(Real.exp (-(2*r*n))+Real.exp (-(2*r*n)))) :=
      mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC) (by positivity) (by positivity)
    _ ≤ (4*((2/r^2)*Real.exp (r*n)))*(C*(Real.exp (-(2*r*n))+Real.exp (-(2*r*n)))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity)
    _ = 16*C/r^2*Real.exp (-r*n) := by
      rw [show -r*n = r*n + (-(2*r*n)) by ring, Real.exp_add]
      ring

end SuperPolyChar2.Part42o
