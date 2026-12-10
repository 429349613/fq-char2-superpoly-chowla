import SuperPolyChar2.Part42lAveragedSlopes
import SuperPolyChar2.Part41aInvariant

/-! # Recovering the averaged witness discrepancy from mixed slope moments -/
namespace SuperPolyChar2.Part42l

open Finset SuperPolyChar2.Part39a
open scoped Classical

private theorem avg_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    wAvg (fun a => f a + g a) = wAvg f + wAvg g := by
  simp [wAvg,Finset.sum_add_distrib,add_div]

private theorem avg_sub {A : Type*} [Fintype A] (f g : A → ℝ) :
    wAvg (fun a => f a - g a) = wAvg f - wAvg g := by
  simp [wAvg,Finset.sum_sub_distrib,sub_div]

private theorem avg_const {A : Type*} [Fintype A] [Nonempty A] (r : ℝ) :
    wAvg (fun _ : A => r) = r := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [wAvg,nsmul_eq_mul,h]

private theorem avg_swap {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    wAvg (fun a => wAvg (f a)) = wAvg (fun b => wAvg (fun a => f a b)) := by
  simp only [wAvg,←Finset.sum_div,div_div]
  rw [Finset.sum_comm,mul_comm (Fintype.card B:ℝ)]

private theorem avg_scale' {A : Type*} [Fintype A] (r : ℝ) (f : A → ℝ) :
    wAvg (fun a => r*f a)= r*wAvg f := by unfold wAvg; rw [←Finset.mul_sum]; ring

theorem avg_product {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    wAvg (fun y : A×B => f y.1 y.2) = wAvg (fun a => wAvg (f a)) := by
  simp only [wAvg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,←Finset.sum_div,div_div]
  rw [mul_comm (Fintype.card B:ℝ)]

private theorem avg_independent_square {A : Type*} [Fintype A] (f : A → ℝ) :
    wAvg (fun x : A×A => f x.1*f x.2) = (wAvg f)^2 := by
  rw [avg_product (fun i j => f i*f j)]
  simp_rw [avg_scale']
  simp only [wAvg,←Finset.sum_mul]
  ring

/-- The pair of independent slopes gives the square of the slope average.
The two axes may coincide. -/
theorem slope_pair_mixed {A B : Type*} [Fintype A] [Fintype B]
    (Z U : A → B → ℝ) :
    wAvg (fun b : B×B => wAvg (fun x => (Z x b.1*Z x b.2)*(U x b.1*U x b.2))) =
      wAvg (fun x => (wAvg (fun b => Z x b*U x b))^2) := by
  rw [avg_swap]
  congr 1
  funext x
  rw [←avg_independent_square]
  congr 1
  funext b
  ring

/-- A nonconstant first moment is allowed. Lower bounds suffice because
the cross term in the centered square has a negative coefficient. -/
theorem discrepancy_of_pair_moments {A I : Type*} [Fintype A] [Nonempty A] [Fintype I] [Nonempty I]
    (Y : I → A → ℝ) {u V E : ℝ} (hu : 0 ≤ u) (hE : 0 ≤ E)
    (hfirst : ∀ i, u ≤ wAvg (Y i))
    (hdiag : ∀ i, wAvg (fun a => Y i a ^ 2) ≤ V)
    (hmixed : ∀ i j, i ≠ j → wAvg (fun a => Y i a*Y j a) ≤ u^2+E) :
    wAvg (fun a => (wAvg (fun i => Y i a)-u)^2) ≤ V/(Fintype.card I:ℝ)+E := by
  classical
  let f := fun a => wAvg (fun i => Y i a)
  have N : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have hf : u ≤ wAvg f := by
    dsimp only [f]
    rw [avg_swap,←avg_const (A:=I) u]
    exact Part41a.mean_mono hfirst
  have hf2 : wAvg (fun a => f a ^ 2) ≤ V/(Fintype.card I:ℝ) + (u^2+E) := by
    have he : wAvg (fun a => f a^2) = wAvg (fun ij : I×I => wAvg (fun a => Y ij.1 a*Y ij.2 a)) := by
      dsimp only [f]
      rw [avg_swap (fun ij : I×I => fun a => Y ij.1 a*Y ij.2 a)]
      apply congrArg wAvg
      funext a
      exact (avg_independent_square (fun i => Y i a)).symm
    rw [he,avg_product (fun i j => wAvg (fun a => Y i a*Y j a))]
    have H (i j) : wAvg (fun a => Y i a*Y j a) ≤ (if i=j then V else 0)+(u^2+E) := by
      by_cases hh : i=j
      · subst j
        simp only [ite_true,←sq]
        linarith [hdiag i,sq_nonneg u]
      · simpa [hh] using hmixed i j hh
    have hi (i) : wAvg (fun j => wAvg (fun a => Y i a*Y j a)) ≤ V/(Fintype.card I:ℝ)+(u^2+E) := by
      apply (Part41a.mean_mono (H i)).trans_eq
      rw [avg_add,avg_const]
      simp [wAvg]
    exact (Part41a.mean_mono hi).trans_eq (avg_const _)
  have he : wAvg (fun a => (f a-u)^2) = wAvg (fun a => f a^2) - (2*u)*wAvg f + u^2 := by
    simp_rw [show ∀ a, (f a-u)^2 = (f a^2-2*u*f a)+u^2 from fun _ => by ring]
    rw [avg_add,avg_sub,avg_scale',avg_const]
  change wAvg (fun a => (f a-u)^2) ≤ _
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left hf hu]

theorem mean_square_lower {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    (wAvg f)^2 ≤ wAvg (fun a => f a^2) := by
  have hN : (0:ℝ)<Fintype.card A := by exact_mod_cast Fintype.card_pos
  have H := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset A) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at H
  rw [wAvg,wAvg,div_pow,div_le_div_iff₀ (sq_pos_of_pos hN) hN]
  exact (mul_le_mul_of_nonneg_right H hN.le).trans_eq (by ring)

private theorem square_from_error {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ)
    {p e : ℝ} (hp : 0≤p) (he : wAvg (fun a => (f a-p)^2) ≤ e) :
    wAvg (fun a => f a^2) ≤ p^2 + (e + 2*p*Real.sqrt e) := by
  have hm : wAvg (fun a => f a-p) ≤ Real.sqrt e :=
    Real.le_sqrt_of_sq_le ((mean_square_lower _).trans he)
  have hid : wAvg (fun a => f a^2) = wAvg (fun a => (f a-p)^2) +
      2*p*wAvg (fun a => f a-p) + p^2 := by
    rw [←avg_scale',←avg_add,←avg_const (A:=A) (p^2),←avg_add]
    apply congrArg wAvg
    funext a
    ring
  rw [hid]
  linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*p by positivity)]

/-- Independent slopes, followed by the mixed-axis second moment. The input
uses the same polynomial witness in both copies of the slope variable. -/
theorem slope_discrepancy {A B I : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [Fintype I] [Nonempty I] (Z : I → A → B → ℝ) {p M E : ℝ}
    (_hp : 0≤p) (hE : 0≤E) (hM : 0≤M)
    (hbound : ∀ i x b, |Z i x b| ≤ M)
    (hmean : ∀ i, wAvg (fun x => wAvg (Z i x)) = p)
    (hpair : ∀ i j, i≠j →
      wAvg (fun x => (wAvg (fun b => Z i x b*Z j x b)-p^2)^2) ≤ E) :
    wAvg (fun b : B×B => wAvg (fun x => (wAvg (fun i => Z i x b.1*Z i x b.2)-p^2)^2)) ≤
      M^4/(Fintype.card I:ℝ) + (E+2*p^2*Real.sqrt E) := by
  let Y := fun i (z : (B×B)×A) => Z i z.2 z.1.1 * Z i z.2 z.1.2
  have h₁ (i) : p^2 ≤ wAvg (Y i) := by
    rw [← hmean i]
    unfold Y
    rw [avg_product (fun b : B×B => fun x => Z i x b.1 * Z i x b.2),
      avg_swap (fun b : B×B => fun x => Z i x b.1 * Z i x b.2)]
    have he (x : A) := avg_independent_square (Z i x)
    simp_rw [he]
    exact mean_square_lower _
  have h₂ (i) : wAvg (fun z => Y i z^2) ≤ M^4 := by
    apply (Part41a.mean_mono (g:=fun _ => M^4) (fun z => ?_)).trans_eq (avg_const _)
    have h := mul_le_mul (hbound i z.2 z.1.1) (hbound i z.2 z.1.2) (abs_nonneg _) hM
    rw [←abs_mul,←sq] at h
    simpa only [Y,sq_abs,←pow_mul] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have h₃ i j (hij : i ≠ j) : wAvg (fun z => Y i z * Y j z) ≤ (p^2)^2+(E+2*p^2*Real.sqrt E) := by
    unfold Y
    rw [avg_product (fun b : B×B => fun x => (Z i x b.1*Z i x b.2)*(Z j x b.1*Z j x b.2)),
      slope_pair_mixed (Z i) (Z j)]
    exact square_from_error _ (sq_nonneg p) (hpair i j hij)
  have H := discrepancy_of_pair_moments Y (sq_nonneg p) (by positivity : 0 ≤ E+2*p^2*Real.sqrt E) h₁ h₂ h₃
  exact (avg_product (fun b : B×B => fun x => (wAvg (fun i => Z i x b.1*Z i x b.2)-p^2)^2)).symm.le.trans H

private theorem avg_abs_le {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    |wAvg f| ≤ wAvg (fun a => |f a|) := by
  have h : (0:ℝ)<Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [wAvg,wAvg,abs_div,abs_of_pos h]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) h.le

/-- The signed analytic input is averaged over slope pairs, not required
pointwise in the two slopes. The mixed-axis input is a second moment. -/
theorem complex_slope_witness_transfer {A B I : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] [Fintype I] [Nonempty I] (Z : I → A → B → ℝ) (K : A → B → ℝ)
    (hK : ∀ x b, |K x b|≤1) (α : A→ℂ) (β : B→ℂ) (hα : ∀ x, ‖α x‖≤1) (hβ : ∀ b, ‖β b‖≤1)
    {p M E G : ℝ} (hp : 0<p) (hE : 0≤E) (hM : 0≤M)
    (hbound : ∀ i x b, |Z i x b| ≤ M) (hmean : ∀ i, wAvg (fun x => wAvg (Z i x)) = p)
    (hpair : ∀ i j, i≠j → wAvg (fun x => (wAvg (fun b => Z i x b*Z j x b)-p^2)^2) ≤ E)
    (hsigned : wAvg (fun i => wAvg (fun b : B×B => |wAvg (fun x => (Z i x b.1*Z i x b.2)*
      (K x b.1 * K x b.2))|)) ≤ G) :
    ‖Part39s.complexAvg (fun x => α x * Part39s.complexAvg (fun b => β b*(K x b:ℂ)))‖^2 ≤
      (G+Real.sqrt (M^4/(Fintype.card I:ℝ)+ (E+2*p^2*Real.sqrt E)))/p^2 := by
  let W := fun x (b : B×B) => wAvg (fun i => Z i x b.1 * Z i x b.2)
  let F := fun x (b : B×B) => K x b.1 * K x b.2
  have hb (x b) : |F x b| ≤ 1 := by
    change |K x b.1 * K x b.2| ≤ 1
    rw [abs_mul]
    exact (mul_le_mul (hK ..) (hK ..) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hvar := slope_discrepancy Z hp.le hE hM hbound hmean hpair
  have hprod (b : B×B) : wAvg (fun x => W x b * F x b) =
      wAvg (fun i => wAvg (fun x => (Z i x b.1*Z i x b.2)*F x b)) := by
    rw [avg_swap (fun i => fun x => (Z i x b.1*Z i x b.2)*F x b)]
    apply congrArg wAvg
    funext x
    unfold W
    simp only [wAvg,←Finset.sum_mul]
    ring
  have hloc : wAvg (fun b => |wAvg (fun x => W x b*F x b)|) ≤ G := by
    simp_rw [hprod]
    apply (Part41a.mean_mono (fun b : B×B => avg_abs_le (fun i =>
      wAvg (fun x => (Z i x b.1*Z i x b.2)*F x b)))).trans
    rw [avg_swap (fun b : B×B => fun i => |wAvg (fun x => (Z i x b.1*Z i x b.2)*F x b)|)]
    exact hsigned
  have H := bilinear_le_mean_gram K α β hα hβ
  rw [← avg_product (fun i j => |wAvg (fun x => K x i*K x j)|)] at H
  apply H.trans (le_trans (averaged_witness F W hb (sq_pos_of_pos hp)) ?_)
  exact div_le_div_of_nonneg_right (add_le_add hloc (Real.sqrt_le_sqrt hvar)) (sq_nonneg p)

end SuperPolyChar2.Part42l
