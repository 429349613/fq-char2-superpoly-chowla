import SuperPolyChar2.Part42oPrimeSampling

/-! # Sampling on prime pairs above a logarithmic short-side cutoff -/

namespace SuperPolyChar2.Part42o

open Finset Polynomial Char2Chowla.Part27a1 SuperPolyChar2.Part40f
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The q-power Type II hypothesis, in the real normalization of the arithmetic kernel. -/
def qWeightBound (f : K[X] → ℤ) (h : K[X]) (A B : ℕ) (C c : ℝ) : Prop :=
  ∀ α β : K[X] → ℝ, (∀ x, |α x| ≤ 1) → (∀ x, |β x| ≤ 1) →
    |realWeightedShift f h A B α β| ≤
      C*((qK K:ℝ)^(-(B:ℝ)/2)+(qK K:ℝ)^(-c*((A:ℝ)+B)))

theorem primePairMean_all_degrees {f : K[X] → ℤ} {h : K[X]} {A B : ℕ} (hA : 1 ≤ A)
    (hB : 1 ≤ B) {C c : ℝ} (hw : qWeightBound f h A B C c) :
    |primePairMean f h A B| ≤ (4*A*B)*
      (C*((qK K:ℝ)^(-(B:ℝ)/2)+(qK K:ℝ)^(-c*((A:ℝ)+B)))) :=
  primePairMean_of_weighted hA hB hw

/-- The short-side threshold can be any fixed multiple strictly larger than
two of the logarithm to base q of the total degree. -/
theorem primePairMean_logarithmic_cut {f : K[X] → ℤ} {h : K[X]} {A B : ℕ} (hA : 1 ≤ A)
    (hB : 1 ≤ B) {C c θ : ℝ} (hC : 0 ≤ C) (hc : 0<c) (hθ : θ < 1/2)
    (hlog : Real.log ((A:ℝ)+B) ≤ θ*Real.log (qK K)*B)
    (hw : qWeightBound f h A B C c) :
    let e := (1/2-θ)/2
    |primePairMean f h A B| ≤ (4*C/(e*Real.log (qK K)))*(qK K:ℝ)^(-e*B) +
      (32*C/(c*Real.log (qK K))^2)*(qK K:ℝ)^(-(c/2)*((A:ℝ)+B)) := by
  let q := (qK K:ℝ)
  let n := (A:ℝ)+B
  let e := (1/2-θ)/2
  let l := Real.log q
  have hq : 1<q := by dsimp [q];exact_mod_cast two_le_qK (K:=K)
  have hq0 : 0<q := zero_lt_one.trans hq
  have hl : 0<l := Real.log_pos hq
  have hn : 0<n := by dsimp [n]; positivity
  have he : 0<e := by dsimp [e]; linarith
  have hA' : (A:ℝ)≤n := by dsimp [n];linarith [Nat.cast_nonneg (α:=ℝ) B]
  have hB' : (B:ℝ)≤n := by dsimp [n];linarith [Nat.cast_nonneg (α:=ℝ) A]
  have hnExp : n ≤ Real.exp (θ*l*B) := (Real.log_le_iff_le_exp hn).mp hlog
  have hBExp : (B:ℝ) ≤ (1/(e*l))*Real.exp (e*l*B) := by
    rw [one_div_mul_eq_div]
    apply (le_div_iff₀ (mul_pos he hl)).mpr
    linarith only [Real.add_one_le_exp (e*l*B)]
  have hAB : (A:ℝ)*B ≤ (1/(e*l))*Real.exp ((θ+e)*l*B) := by
    refine (mul_le_mul (hA'.trans hnExp) hBExp (Nat.cast_nonneg _) (Real.exp_nonneg _)).trans_eq ?_
    rw [show (θ+e)*l*B=θ*l*B+e*l*B by ring,Real.exp_add];ring
  have hAB2 : (A:ℝ)*B ≤ (8/(c*l)^2)*Real.exp ((c*l/2)*n) := by
    have hnn : (A:ℝ)*B ≤ n^2 := by rw [sq];exact mul_le_mul hA' hB' (by positivity) hn.le
    apply hnn.trans
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos (mul_pos hc hl))).mpr
    nlinarith only [Real.quadratic_le_exp_of_nonneg (show 0≤(c*l/2)*n by positivity),
      show 0≤c*l*n by positivity]
  have hmain := primePairMean_all_degrees hA hB hw
  change _ ≤ 4*C/(e*l)*q^(-e*B) + 32*C/(c*l)^2*q^(-(c/2)*n)
  change _ ≤ (4*A*B)*(C*(q^(-(B:ℝ)/2)+q^(-c*n))) at hmain
  simp only [Real.rpow_def_of_pos hq0] at hmain ⊢
  apply hmain.trans
  have h₁ := mul_le_mul_of_nonneg_right hAB
    (show 0 ≤ 4*C*Real.exp (l*(-(B:ℝ)/2)) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hAB2 (show 0 ≤ 4*C*Real.exp (l*(-c*n)) by positivity)
  have he₁ : Real.exp ((θ+e)*l*B)*Real.exp (l*(-(B:ℝ)/2))=Real.exp (l*(-e*B)) := by
    rw [←Real.exp_add];congr 1;dsimp [e];ring
  have he₂ : Real.exp (c*l/2*n)*Real.exp (l*(-c*n))=Real.exp (l*(-(c/2)*n)) := by
    rw [←Real.exp_add];congr 1;ring
  change _ ≤ 4*C/(e*l)*Real.exp (l*(-e*B)) + 32*C/(c*l)^2*Real.exp (l*(-(c/2)*n))
  rw [←he₁,←he₂]
  change 4*(A:ℝ)*B*(C*(Real.exp (l*(-(B:ℝ)/2))+Real.exp (l*(-c*n)))) ≤ _
  convert! add_le_add h₁ h₂ using 1 <;> ring

/-- At five base-q logarithms, the diagonal term has an explicit remaining exponent. -/
theorem primePairMean_five_log {f : K[X] → ℤ} {h : K[X]} {A B : ℕ} (hA : 1≤A) (hB : 1≤B)
    {C c : ℝ} (hC : 0≤C) (hc : 0<c)
    (hlog : 5*Real.log ((A:ℝ)+B) ≤ Real.log (qK K)*B)
    (hw : qWeightBound f h A B C c) :
    |primePairMean f h A B| ≤ (4*C/((3/20)*Real.log (qK K)))*(qK K:ℝ)^(-(3/20)*(B:ℝ)) +
      (32*C/(c*Real.log (qK K))^2)*(qK K:ℝ)^(-(c/2)*((A:ℝ)+B)) := by
  have hh := primePairMean_logarithmic_cut hA hB hC hc (θ:=1/5) (by norm_num)
    (by linarith only [hlog]) hw
  norm_num only [show ((1:ℝ)/2-1/5)/2=3/20 by norm_num] at hh
  exact hh

/-- Number of ordered prime pairs with the specified shifted Möbius value. -/
noncomputable def primeSignCount (h : K[X]) (A B : ℕ) (s : ℤ) : ℕ :=
  ((monicIrredFinsetK K A ×ˢ monicIrredFinsetK K B).filter
    (fun x => muK (x.2*x.1+h) = s)).card

omit [CharP K 2] in
theorem primePairMean_sign_density (h : K[X]) (A B : ℕ) :
    primePairMean muK h A B =
      ((primeSignCount h A B 1:ℝ)-(primeSignCount h A B (-1):ℝ))/((Iq K A:ℝ)*(Iq K B:ℝ)) := by
  unfold primePairMean primeSignCount
  congr 1
  rw [←Finset.sum_product']
  have he (x : K[X] × K[X]) : (muK (x.2*x.1+h):ℝ) =
      (if muK (x.2*x.1+h)=1 then (1:ℝ) else 0) -
      (if muK (x.2*x.1+h)= -1 then (1:ℝ) else 0) := by
    have hb := abs_muK_le_one (x.2*x.1+h)
    obtain hm | hm | hm : muK (x.2*x.1+h)= -1 ∨ muK (x.2*x.1+h)=0 ∨ muK (x.2*x.1+h)=1 := by
      rw [abs_le] at hb;omega
    all_goals rw [hm];norm_num
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_boole]

/-- On a fixed positive short-side proportion the difference between the positive and
negative prime-pair densities is exponentially small, at the true arithmetic shift. -/
theorem prime_sign_density_linear {h : K[X]} {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    {C c θ : ℝ} (hC : 0 ≤ C) (hc : 0<c) (hθ : 0<θ) (hband : θ*((A:ℝ)+B) ≤ B)
    (hw : qWeightBound muK h A B C c) :
    let r := min ((Real.log (qK K)/2)*θ) (c*Real.log (qK K))/2
    |((primeSignCount h A B 1:ℝ)-(primeSignCount h A B (-1):ℝ))/((Iq K A:ℝ)*(Iq K B:ℝ))| ≤
      (16*C/r^2)*Real.exp (-r*((A:ℝ)+B)) := by
  rw [←primePairMean_sign_density]
  have hq : 1<(qK K:ℝ) := by exact_mod_cast two_le_qK (K:=K)
  have hl := Real.log_pos hq
  apply primePairMean_linear_band hA hB hC (half_pos hl) (mul_pos hc hl) hθ hband
  intro α β hα hβ
  have h := hw α β hα hβ
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hq),Real.rpow_def_of_pos (zero_lt_one.trans hq)] at h
  convert! h using 3 <;> ring

end SuperPolyChar2.Part42o
