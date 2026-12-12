import SuperPolyChar2.Part62MidSigns

/-!
# A Gram bound with an exceptional coefficient

The scalar coefficient depends only on the long variable. A second
Cauchy inequality pays for the discrepancy on repeated prime factors
using the same joint diagonal as the main term.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter UniqueFactorizationMonoid
open Part46a Part46f Part46h1 Part36b1b Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section


section Gram

variable {ι κ : Type*} (P : Finset ι) (A : Finset κ) (W : ι → κ → ℝ)
  (α : κ → ℝ) (v : ι → κ → ℝ)

/-- Off-diagonal entries are taken after summation over the common variable. -/
private theorem mid_energy {T : ℝ} (ht : 0 ≤ T)
    (hcross : ∀ D ∈ P, ∀ E ∈ P, D ≠ E → |∑ a ∈ A, W D a * W E a| ≤ T) :
    (∑ a ∈ A, (∑ D ∈ P, W D a)^2) ≤
      (∑ D ∈ P, ∑ a ∈ A, (W D a)^2) + (P.card:ℝ)^2*T := by
  calc
    _ = ∑ D ∈ P, ∑ E ∈ P, ∑ a ∈ A, W D a * W E a := by
      simp_rw [sq, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ D ∈ P, ((∑ a ∈ A, (W D a)^2) + (P.card:ℝ)*T) := by
      apply sum_le_sum
      intro D hD
      calc
        _ ≤ ∑ E ∈ P, ((if D=E then ∑ a ∈ A, (W E a)^2 else 0) + T) := by
          apply sum_le_sum
          intro E hE
          by_cases he : D = E
          · subst E
            rw [ite_eq_left rfl]
            simpa only [sq] using (le_add_of_nonneg_right ht :
              (∑ a ∈ A, (W D a)^2) ≤ (∑ a ∈ A, (W D a)^2) + T)
          · rw [ite_eq_right he, zero_add]
            exact (le_abs_self _).trans (hcross D hD E hE he)
        _ = _ := by
          rw [sum_add_distrib, sum_ite_eq, ite_eq_left hD, sum_const, nsmul_eq_mul]
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, sq, mul_assoc]

private theorem mid_main_sq {T : ℝ} (ht : 0 ≤ T)
    (hcross : ∀ D ∈ P, ∀ E ∈ P, D ≠ E → |∑ a ∈ A, W D a * W E a| ≤ T)
    (ha : ∀ a, |α a| ≤ 1) :
    (∑ D ∈ P, ∑ a ∈ A, α a * W D a)^2 ≤
      (A.card:ℝ)*((∑ D ∈ P, ∑ a ∈ A, (W D a)^2) + (P.card:ℝ)^2*T) := by
  have hα : (∑ a ∈ A, (α a)^2) ≤ (A.card:ℝ) := by
    calc
      _ ≤ ∑ _a ∈ A, (1:ℝ) := by
        refine sum_le_sum fun a _ => ?_
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (ha a) 2).trans_eq (by norm_num)
      _ = _ := by simp
  rw [sum_comm]
  simp_rw [← mul_sum]
  exact (sum_mul_sq_le_sq_mul_sq A α (fun a => ∑ D ∈ P, W D a)).trans
    (mul_le_mul hα (mid_energy P A W ht hcross) (by positivity) (by positivity))

private theorem mid_error_sq :
    (∑ D ∈ P, ∑ a ∈ A, (v D a - α a) * W D a)^2 ≤
      (∑ D ∈ P, ∑ a ∈ A, (v D a - α a)^2) * (∑ D ∈ P, ∑ a ∈ A, (W D a)^2) := by
  simpa only [sum_product] using sum_mul_sq_le_sq_mul_sq (P ×ˢ A)
    (fun p => v p.1 p.2 - α p.2) (fun p => W p.1 p.2)

private theorem mid_numeric {R X Y Z : ℝ} (hr : 1 ≤ R)
    (hx : 0 ≤ X) (hy : 0 < Y) (hz : 0 ≤ Z) (hxy : X*Y=Z) :
    2*(X*(4*R^64*Z + Y^2*(X/Y)) + (4*R*X)*(4*R^64*Z)) ≤ 42*R^65*X*Z := by
  have hr0 : 0 ≤ R := zero_le_one.trans hr
  have hr1 : 1 ≤ R^64 := one_le_pow₀ hr
  have hu : R^64 ≤ R^65 := by
    rw [pow_succ R 64]
    exact le_mul_of_one_le_right (by positivity) hr
  have he : Y^2*(X/Y) = Z := by
    rw [← hxy]
    field_simp
  rw [he]
  calc
    _ = (8*R^64 + 2 + 32*R^65) * (X*Z) := by ring
    _ ≤ (42*R^65) * (X*Z) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hx hz)
      linarith only [hu,hr1]
    _ = _ := by ring

/-- A rectangular matrix estimate with real, unnormalized row sums. -/
theorem mid_rectangular {R X Y Z : ℝ} (hr : 1 ≤ R)
    (hx : 0 ≤ X) (hy : 0 < Y) (hz : 0 ≤ Z) (hxy : X*Y=Z)
    (hp : (P.card:ℝ) ≤ Y) (ha : (A.card:ℝ) = X)
    (hα : ∀ a, |α a| ≤ 1)
    (herror : (∑ D ∈ P, ∑ a ∈ A, (v D a - α a)^2) ≤ 4*R*X)
    (hdiag : (∑ D ∈ P, ∑ a ∈ A, (W D a)^2) ≤ 4*R^64*Z)
    (hcross : ∀ D ∈ P, ∀ E ∈ P, D ≠ E → |∑ a ∈ A, W D a * W E a| ≤ X/Y) :
    (∑ D ∈ P, ∑ a ∈ A, v D a * W D a)^2 ≤ 42*R^65*X*Z := by
  let U := ∑ D ∈ P, ∑ a ∈ A, α a * W D a
  let V := ∑ D ∈ P, ∑ a ∈ A, (v D a - α a) * W D a
  have hr0 := zero_le_one.trans hr
  have hmain : U^2 ≤ X*(4*R^64*Z + Y^2*(X/Y)) := by
    apply (mid_main_sq P A W α (div_nonneg hx hy.le) hcross hα).trans
    rw [ha]
    exact mul_le_mul_of_nonneg_left (add_le_add hdiag
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp 2) (by positivity))) hx
  have herr : V^2 ≤ 4*R*X*(4*R^64*Z) := by
    exact (mid_error_sq P A W α v).trans (mul_le_mul herror hdiag (by positivity) (by positivity))
  have he : (∑ D ∈ P, ∑ a ∈ A, v D a * W D a) = U + V := by
    unfold U V
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro D _
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  refine (show (U+V)^2 ≤ 2*(U^2+V^2) by nlinarith only [sq_nonneg (U-V)]).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add hmain herr) (by norm_num : (0:ℝ) ≤ 2)).trans
    (mid_numeric hr hx hy hz hxy)

end Gram

/-- The combined marked sum at one short degree. -/
theorem mid_degree_sq {n m d : ℕ} {f : Pol → ℤ}
    (hf : SignFn f) (habs : ∀ A, |(f A:ℝ)| ≤ 1)
    (hn : 2 < n) (hd : d ∈ Icc (cut n) (screen n - 1)) (hdn : d ≤ n/2000)
    (hmom : (∑ G ∈ monics K n, divs G^6) ≤ (2:ℝ)^n * ((n:ℝ)+1)^63)
    (hcross : ∀ D ∈ monicIrredFinsetK K d, ∀ E ∈ monicIrredFinsetK K d, D ≠ E →
      |∑ A ∈ monics K (n-d), contrast n m (D*A+shift) * contrast n m (E*A+shift)| ≤
        (2:ℝ)^(n-d) / (2:ℝ)^(n/2000)) :
    (∑ D ∈ monicIrredFinsetK K d, ∑ A ∈ monics K (n-d),
      midShare f n D A * contrast n m (D*A+shift))^2 ≤
      42*((n:ℝ)+1)^65*(2:ℝ)^(n-d)*(2:ℝ)^n := by
  have hn' : d ≤ n := by omega
  refine mid_rectangular (monicIrredFinsetK K d) (monics K (n-d))
    (fun D A => contrast n m (D*A+shift)) (midAlpha f n) (midShare f n)
    (Y := (2:ℝ)^d) (by simp) (by positivity) (by positivity) (by positivity) ?_
    (mid_prime_card d) (mid_card _) (mid_alpha_bound habs n) (mid_mark_error hf habs hd)
    (mid_diag_le hn hn' m hmom) ?_
  · rw [← pow_add, Nat.sub_add_cancel hn']
  · intro D hD E hE hne
    exact (hcross D hD E hE hne).trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_right₀ (by norm_num) hdn))


end
end SuperPolyChar2.Part62
