import SuperPolyChar2.Part33aSelberg1DApModQ
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# Removing the actual prime-axis masks before taking the covariance

At a fixed monic input the bad axes all divide D h M (D X + e).
Counting these prime divisors directly avoids imposing a conditional
probability on a matched row. The original sum has not lost any axes.
-/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK

private theorem axis_mask_sum_bound {I : Type*} (A B : Finset I) (Y Z : I → ℂ)
    (hBA : B ⊆ A) (he : ∀ i ∈ A, i ∉ B → Y i = Z i)
    {R : ℝ} (hR : 0 ≤ R) (hY : ∀ i ∈ A, ‖Y i‖ ≤ R) (hZ : ∀ i ∈ A, ‖Z i‖ ≤ R) :
    ‖∑ i ∈ A, Y i‖^2 ≤ ‖∑ i ∈ A, Z i‖^2 + 4 * A.card * B.card * R^2 := by
  have h1 : ‖∑ i ∈ A, Y i‖ ≤ A.card * R := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hY
  have h2 : ‖∑ i ∈ A, Z i‖ ≤ A.card * R := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hZ
  have hdiff : ‖∑ i ∈ A, Y i‖ - ‖∑ i ∈ A, Z i‖ ≤ B.card * (2 * R) := by
    refine (norm_sub_norm_le _ _).trans ?_
    rw [← sum_sub_distrib, ← sum_subset hBA (by
      intro i hi hni
      exact sub_eq_zero.mpr (he i hi hni))]
    refine (norm_sum_le _ _).trans ?_
    have hu (i : I) (hi : i ∈ B) : ‖Y i - Z i‖ ≤ 2*R := by
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hY i (hBA hi)) (hZ i (hBA hi)))
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hu
  have h := mul_le_mul hdiff (add_le_add h1 h2)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  linarith only [h]

private theorem axis_mask_offdiag {I : Type*} [DecidableEq I] (A : Finset I) (Y : I → ℂ)
    {R : ℝ} (hY : ∀ i ∈ A, ‖Y i‖ ≤ R) :
    ‖∑ i ∈ A, Y i‖^2 ≤
      (∑ i ∈ A, ∑ j ∈ A.erase i, (Y i * star (Y j)).re) + A.card * R^2 := by
  have hnorm (z : ℂ) : ‖z‖^2 = (z * star z).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [hnorm, star_sum, sum_mul_sum, Complex.re_sum]
  simp_rw [Complex.re_sum]
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_erase_add A _ hi, ← hnorm]
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (hY i hi) 2)

variable {K : Type*} [Field K] [Fintype K] {D h M F e : K[X]} {r a : ℕ}

/-- The comparison is made on the original monic input, before any
change of variables to common labels. No within-row distribution of
primes dividing F or M is used. -/
private theorem compact_axis_mask_point
    (hD : D ≠ 0) (hM : M ≠ 0) (hh : h ≠ 0) (hF : F ≠ 0) (hr : 0 < r)
    (Z : K[X] → ℂ) {p : ℂ} (hp : ‖p‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hZ : ∀ π ∈ monicIrredFinsetK K r, ‖Z π‖ ≤ L) :
    let G := (monicIrredFinsetK K r).filter fun π => ¬ π ∣ D*h*M
    let B := (D.natDegree+h.natDegree+M.natDegree+F.natDegree) / r
    ‖∑ π ∈ monicIrredFinsetK K r, ((if π ∣ D*F*h then 0 else Z π) - p)‖^2 ≤
      (∑ π ∈ G, ∑ τ ∈ G.erase π, ((Z π - p) * star (Z τ - p)).re) +
      (Iq K r : ℝ) * (1 + 4*(B:ℝ)) * (L+1)^2 := by
  intro G B
  let A := monicIrredFinsetK K r
  let bad := A.filter fun π => π ∣ D*h*M*F
  let Y := fun π => (if π ∣ D*F*h then 0 else Z π) - p
  let W := fun π => if ¬ π ∣ D*h*M then Z π - p else 0
  have hbw : bad.card ≤ B := by
    have hx := Part33a.card_irred_dvd_le (mul_ne_zero (mul_ne_zero (mul_ne_zero hD hh) hM) hF) hr
    rw [natDegree_mul (mul_ne_zero (mul_ne_zero hD hh) hM) hF,
      natDegree_mul (mul_ne_zero hD hh) hM, natDegree_mul hD hh] at hx
    exact hx
  have heq (π : K[X]) (hπ : π ∈ A) (hne : π ∉ bad) : Y π = W π := by
    have hx : ¬ π ∣ D*h*M*F := fun hd => hne (mem_filter.mpr ⟨hπ,hd⟩)
    have h1 : ¬ π ∣ D*F*h := fun hd =>
      hx ((hd.trans (dvd_mul_right (D*F*h) M)).trans (dvd_of_eq (by ring)))
    have h2 : ¬ π ∣ D*h*M := fun hd => hx (hd.trans (dvd_mul_right _ _))
    unfold Y W
    rw [ite_eq_right h1, ite_eq_left h2]
  have hy (π) (hπ : π ∈ A) : ‖Y π‖ ≤ L+1 := by
    apply (norm_sub_le _ _).trans
    exact add_le_add (by split; exact (norm_zero.trans_le hL); exact hZ π hπ) hp
  have hz (π) (hπ : π ∈ A) : ‖Z π-p‖ ≤ L+1 :=
    (norm_sub_le _ _).trans (add_le_add (hZ π hπ) hp)
  have hw (π) (hπ : π ∈ A) : ‖W π‖ ≤ L+1 := by
    unfold W
    split
    · exact hz π hπ
    · rw [norm_zero]; positivity
  have hdrop := axis_mask_sum_bound A bad Y W (filter_subset _ _) heq (by positivity) hy hw
  have hsum : (∑ π ∈ A, W π) = ∑ π ∈ G, (Z π-p) := by
    unfold G W A
    rw [sum_filter]
  rw [hsum] at hdrop
  have hdiag := axis_mask_offdiag G (fun π => Z π-p) (fun π hπ => hz π (mem_filter.mp hπ).1)
  have hcount : (G.card:ℝ) ≤ Iq K r := by exact_mod_cast (card_filter_le _ _)
  have hbad : (bad.card:ℝ) ≤ B := by exact_mod_cast hbw
  have ha : (A.card:ℝ) = Iq K r := rfl
  rw [ha] at hdrop
  have h1 := mul_le_mul_of_nonneg_right hcount (sq_nonneg (L+1))
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbad
    (by positivity : 0 ≤ 4*(Iq K r:ℝ))) (sq_nonneg (L+1))
  change ‖∑ π ∈ A, Y π‖^2 ≤ _
  linarith only [hdrop,hdiag,h1,h2]

/-- Original second moment with the true π ∤ DFh mask, reduced to the
ordered good pairs. The remaining diagonal and all three deletions are
charged against the original axis count, not the number of good axes. -/
theorem compact_axis_mask_second
    (hD : D.Monic) (hM : M.Monic) (hh : h ≠ 0)
    (he : e.degree < ((D.natDegree+a : ℕ) : WithBot ℕ)) (hr : 0 < r)
    (Z : K[X] → MonicDegK K a → ℂ) {p : ℂ} (hp : ‖p‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hZ : ∀ π ∈ monicIrredFinsetK K r, ∀ X, ‖Z π X‖ ≤ L) :
    let G := (monicIrredFinsetK K r).filter fun π => ¬ π ∣ D*h*M
    let B := (2*D.natDegree+h.natDegree+M.natDegree+a) / r
    (∑ X : MonicDegK K a, ‖∑ π ∈ monicIrredFinsetK K r,
        ((if π ∣ D*(D*X.val+e)*h then 0 else Z π X) - p)‖^2) ≤
      (∑ π ∈ G, ∑ τ ∈ G.erase π, ∑ X : MonicDegK K a,
        ((Z π X - p) * star (Z τ X - p)).re) +
      (qK K:ℝ)^a * (Iq K r : ℝ) * (1 + 4*(B:ℝ)) * (L+1)^2 := by
  intro G B
  have hpt (X : MonicDegK K a) :
      ‖∑ π ∈ monicIrredFinsetK K r, ((if π ∣ D*(D*X.val+e)*h then 0 else Z π X) - p)‖^2 ≤
        (∑ π ∈ G, ∑ τ ∈ G.erase π, ((Z π X-p) * star (Z τ X-p)).re) +
        (Iq K r:ℝ) * (1 + 4*(B:ℝ)) * (L+1)^2 := by
    have hX : (D*X.val).Monic := hD.mul X.property.1
    have hd : (D*X.val).natDegree = D.natDegree+a := by
      rw [hD.natDegree_mul X.property.1, X.property.2]
    have hlt : e.degree < (D*X.val).degree := by rw [degree_eq_natDegree hX.ne_zero, hd]; exact he
    have hF := hX.add_of_left hlt
    have hf : D.natDegree+h.natDegree+M.natDegree+(D*X.val+e).natDegree =
        2*D.natDegree+h.natDegree+M.natDegree+a := by
      rw [natDegree_add_eq_left_of_degree_lt hlt,hd]
      omega
    have hpt' := compact_axis_mask_point hD.ne_zero hM.ne_zero hh hF.ne_zero hr
      (fun π => Z π X) hp hL (fun π hπ => hZ π hπ X)
    dsimp only at hpt'
    rw [hf] at hpt'
    exact hpt'
  refine (sum_le_sum (s := univ) (fun X _ => hpt X)).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_univ, card_monicDegK, nsmul_eq_mul, Nat.cast_pow,
    sum_comm]
  congr 1
  · exact sum_congr rfl fun _ _ => sum_comm
  · ring

end
end SuperPolyChar2.Part63
