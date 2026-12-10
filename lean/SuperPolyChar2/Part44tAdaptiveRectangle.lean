import SuperPolyChar2.Part42l2WitnessGram

/-! # A rectangle bound uniform in the two complex weights -/
namespace SuperPolyChar2.Part44t
open Finset Part39a Part39s Part42l
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The four entries are the two rows and two columns of a rectangle.
Rows and columns are sampled independently with replacement. -/
noncomputable def rectangle (K : X → Y → ℝ) : ℝ :=
  wAvg (fun a => wAvg (fun c => wAvg (fun b => wAvg (fun d => K a b*K c b*K a d*K c d))))

noncomputable def weightedMean (K : X → Y → ℝ) (α : X → ℂ) (β : Y → ℂ) : ℂ :=
  complexAvg (fun a => α a * complexAvg (fun b => β b*(K a b:ℂ)))

theorem rectangle_eq_column_squares (K : X → Y → ℝ) :
    rectangle K = wAvg (fun b : Y×Y => (wAvg (fun a => K a b.1*K a b.2))^2) := by
  let S (b : Y×Y) (a:X) := K a b.1
  let T (b : Y×Y) (a:X) := K a b.2
  have he := slope_pair_mixed S T
  dsimp only [S,T] at he
  rw [←he,avg_product (fun a c => wAvg (fun bd : Y×Y => K a bd.1*K c bd.1*(K a bd.2*K c bd.2)))]
  unfold rectangle
  apply congrArg wAvg
  funext a
  apply congrArg wAvg
  funext c
  rw [avg_product (fun b d => K a b*K c b*(K a d*K c d))]
  apply congrArg wAvg
  funext b
  apply congrArg wAvg
  funext d
  ring

theorem rectangle_nonnegative (K : X → Y → ℝ) : 0≤rectangle K := by
  rw [rectangle_eq_column_squares,wAvg]
  exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- After the real column Gram bound, Cauchy--Schwarz leaves the signed rectangle
with no dependence on the chosen complex weights. -/
theorem weighted_fourth_le_rectangle [Nonempty X] [Nonempty Y] (K : X → Y → ℝ)
    (α : X → ℂ) (β : Y → ℂ) (hα : ∀ a, ‖α a‖≤1) (hβ : ∀ b, ‖β b‖≤1) :
    ‖weightedMean K α β‖^4 ≤ rectangle K := by
  let C (b : Y×Y) := wAvg (fun a => K a b.1*K a b.2)
  have h := bilinear_le_mean_gram K α β hα hβ
  rw [←avg_product (fun b d => |wAvg (fun a => K a b*K a d)|)] at h
  change ‖weightedMean K α β‖^2 ≤ wAvg (fun b => |C b|) at h
  have h₄ := (pow_le_pow_left₀ (sq_nonneg _) h 2).trans (mean_square_lower (fun b => |C b|))
  simpa only [←pow_mul,sq_abs,rectangle_eq_column_squares,C] using h₄

/-- Weights may depend on the shift. The exceptional set even permits an
arbitrary choice of weights witnessing each individual bad shift. -/
def adaptiveBad {S : Type*} (K : S → X → Y → ℝ) (t : ℝ) (s : S) : Prop :=
  ∃ (α : X → ℂ) (β : Y → ℂ), (∀ a, ‖α a‖≤1) ∧ (∀ b, ‖β b‖≤1) ∧ t≤‖weightedMean (K s) α β‖

theorem adaptive_exception [Nonempty X] [Nonempty Y] {S : Type*} [Fintype S]
    (K : S → X → Y → ℝ) {t : ℝ} (ht : 0<t) :
    wAvg (fun s => if adaptiveBad K t s then (1:ℝ) else 0) ≤
      wAvg (fun s => rectangle (K s))/t^4 := by
  classical
  have hpt (s : S) : (if adaptiveBad K t s then (1:ℝ) else 0)*t^4 ≤ rectangle (K s) := by
    by_cases h : adaptiveBad K t s
    · rw [ite_eq_left h,one_mul]
      obtain ⟨α,β,hα,hβ,hv⟩ := h
      exact (pow_le_pow_left₀ ht.le hv 4).trans (weighted_fourth_le_rectangle (K s) α β hα hβ)
    · rw [ite_eq_right h,zero_mul]
      exact rectangle_nonnegative _
  have h := Part41a.mean_mono hpt
  apply (le_div_iff₀ (pow_pos ht 4)).mpr
  simpa only [wAvg,←Finset.sum_mul,div_mul_eq_mul_div] using h

/-- The fourth moment of any prescribed shift-dependent weights satisfies
the same bound as the mean signed rectangle. -/
theorem adaptive_fourth_mean [Nonempty X] [Nonempty Y] {S : Type*} [Fintype S]
    (K : S → X → Y → ℝ) (α : S → X → ℂ) (β : S → Y → ℂ)
    (hα : ∀ s a, ‖α s a‖≤1) (hβ : ∀ s b, ‖β s b‖≤1) :
    wAvg (fun s => ‖weightedMean (K s) (α s) (β s)‖^4) ≤ wAvg (fun s => rectangle (K s)) :=
  Part41a.mean_mono (fun s => weighted_fourth_le_rectangle (K s) (α s) (β s) (hα s) (hβ s))

end SuperPolyChar2.Part44t
