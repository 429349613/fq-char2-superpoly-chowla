import SuperPolyChar2.Part45vMarkedMobius
import SuperPolyChar2.Part45wGlobalSchedule

/-! # A common bound for the two marked moments

The three losses from a common marker, an axis-divisible core, and an equal
pair of cores are all compared at the common square-divisor cutoff. The
remaining field-dependent constant comes from the squarefull estimate.
-/

namespace SuperPolyChar2.Part45ae

open Char2Chowla.Part27a1 Part45w

noncomputable def markConstant (K : Type*) [Field K] [Fintype K] : ℝ :=
  200 + 8*(1-(qK K:ℝ)^(-(1/2:ℝ)))⁻¹^2

theorem one_le_markConstant (K : Type*) [Field K] [Fintype K] : 1 ≤ markConstant K := by
  unfold markConstant
  linarith [sq_nonneg ((1-(qK K:ℝ)^(-(1/2:ℝ)))⁻¹)]

private theorem inv_pow_cut {Q : ℝ} (hQ : 2 ≤ Q) {L n : ℕ} (h : L ≤ n) :
    (Q^n)⁻¹ ≤ (Q^L)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith) L) (pow_le_pow_right₀ (by linarith) h)

private theorem marked_error_sum {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (A B g D r : ℕ) (hD : subcut g ≤ D) (hr : subcut g ≤ r) {F : ℝ}
    (hF : F ≤ 80/((qK K:ℝ)^subcut g)) :
    let q := (qK K:ℝ)
    F + 4*(8*(q^(B+3*g/20))⁻¹ + 2*((1-q^(-(1/2:ℝ)))⁻¹^2*(1+B)*
      q^(-((g/400:ℕ):ℝ))+(q^(g/20))⁻¹)) +
      4*((q^D)⁻¹+2*(q^r)⁻¹) ≤ markConstant K*((A:ℝ)+B+1)/(q^subcut g) := by
  intro q
  let L := subcut g
  let x := (q^L)⁻¹
  let c := (1-q^(-(1/2:ℝ)))⁻¹^2
  have hq : 2 ≤ q := qK_cast_ge_two
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hc : 0 ≤ c := sq_nonneg _
  have hT : L ≤ B+3*g/20 := by dsimp [L,subcut];omega
  have hJ : L ≤ g/400 := by dsimp [L,subcut];omega
  have h20 : L ≤ g/20 := by dsimp [L,subcut];omega
  have hpow : q^(-((g/400:ℕ):ℝ)) ≤ x := by
    rw [Real.rpow_neg (by linarith : 0 ≤ q), Real.rpow_natCast]
    exact inv_pow_cut hq hJ
  have hbad : 4*(8*(q^(B+3*g/20))⁻¹+2*(c*(1+B)*q^(-((g/400:ℕ):ℝ))+(q^(g/20))⁻¹)) ≤
      4*(8*x+2*(c*(1+B)*x+x)) := by
    gcongr
    · exact inv_pow_cut hq hT
    · exact inv_pow_cut hq h20
  have hlayer : 4*((q^D)⁻¹+2*(q^r)⁻¹) ≤ 4*(x+2*x) := by
    gcongr
    · exact inv_pow_cut hq hD
    · exact inv_pow_cut hq hr
  have h80 : F ≤ 80*x := by simpa only [x,L,q,div_eq_mul_inv] using hF
  apply (add_le_add (add_le_add h80 hbad) hlayer).trans
  change 80*x + 4*(8*x+2*(c*(1+B)*x+x)) + 4*(x+2*x) ≤
    (200+8*c)*((A:ℝ)+B+1)*x
  calc
    _ = (132 + 8*c*(1+B))*x := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hx
      nlinarith [mul_nonneg hc (Nat.cast_nonneg (α:=ℝ) A),Nat.cast_nonneg (α:=ℝ) B,
        Nat.cast_nonneg (α:=ℝ) A]

/-- The completed all-core Möbius error with its diagonal and axis costs. -/
theorem mobius_error_bound {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (A B g D r : ℕ) (hg : 33554432 ≤ g) (hD : subcut g ≤ D) (hr : subcut g ≤ r) :
    Part45v.markedRate K B g + 4*(((qK K:ℝ)^D)⁻¹+2*((qK K:ℝ)^r)⁻¹) ≤
      markConstant K*((A:ℝ)+B+1)/((qK K:ℝ)^subcut g) := by
  unfold Part45v.markedRate
  apply marked_error_sum A B g D r hD hr
  have H := good_fibre_rate (qK_cast_ge_two (K:=K)) hg (width:=g/400) le_rfl
  apply (H.trans (inv_pow_cut (qK_cast_ge_two (K:=K)) (show subcut g ≤ 32*subcut g by omega))).trans
  rw [div_eq_mul_inv]
  exact le_mul_of_one_le_left (by positivity) (by norm_num)


/-- The square-divisor head, tail, and common bad rows all fit the same
all-core bound as the Möbius estimate. -/
theorem liouville_error_bound {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (A B g D r : ℕ) (hD : subcut g ≤ D) (hr : subcut g ≤ r) :
    let q := (qK K:ℝ)
    80/q^subcut g + 4*(8*(q^(B+3*g/20))⁻¹ + 2*((1-q^(-(1/2:ℝ)))⁻¹^2*(1+B)*
      q^(-((g/400:ℕ):ℝ))+(q^(g/20))⁻¹)) +
      4*((q^D)⁻¹+2*(q^r)⁻¹) ≤ markConstant K*((A:ℝ)+B+1)/(q^subcut g) :=
  marked_error_sum A B g D r hD hr le_rfl

end SuperPolyChar2.Part45ae
