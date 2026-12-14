import SuperPolyChar2.Part53HayesPhase
import SuperPolyChar2.Part53RayCount
import SuperPolyChar2.Part63RayPlancherel
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# The actual residual polynomial in a finite/infinite ray

Below the combined ray length, degree-w monics inject on the unit support.
At and above it every unit ray occurs equally often.  These are facts about
all residual monics, not estimates for prime polynomials.
-/

namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Part53HayesUnits
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

abbrev ResidualRay (R : K[X]) (δ : ℕ) :=
  (AdjoinRoot R)ˣ × oneUnits (K := K) δ

/-- Precisely the terms retained when a finite ray character is extended
by zero on nonunits. -/
abbrev ResidualMonic (R : K[X]) (w : ℕ) :=
  {P : MonicDegK K w // IsUnit (AdjoinRoot.mk R P.val)}

def residualPoint {R : K[X]} {w : ℕ} (δ : ℕ) (P : ResidualMonic R w) :
    ResidualRay R δ :=
  (P.property.unit, reverseUnit δ P.val.property.1)

/-- No coefficient collision below the threshold, including equality
and the case δ > w. The finite modulus may have repeated factors. -/
theorem residual_point_injective {R : K[X]} {w δ : ℕ} (hs : w ≤ R.natDegree + δ) :
    Function.Injective (residualPoint (R := R) (w := w) δ) := by
  intro P Q h
  apply Subtype.ext
  apply Subtype.ext
  have hf : AdjoinRoot.mk R P.val.val = AdjoinRoot.mk R Q.val.val :=
    congrArg (fun u : ResidualRay R δ => (u.1 : AdjoinRoot R)) h
  have ht : AdjoinRoot.mk (powerMod (K := K) δ) P.val.val.reverse =
      AdjoinRoot.mk (powerMod (K := K) δ) Q.val.val.reverse := by
    rw [← reverseUnit_coe δ P.val.property.1, ← reverseUnit_coe δ Q.val.property.1]
    exact congrArg (fun u : ResidualRay R δ => (u.2.val : Trunc K δ)) h
  by_contra he
  have hn : P.val.val - Q.val.val ≠ 0 := sub_ne_zero.mpr he
  let j := (P.val.val - Q.val.val).natDegree
  have hj : R.natDegree ≤ j := natDegree_le_of_dvd (AdjoinRoot.mk_eq_mk.mp hf) hn
  have hw : j ≤ w := (natDegree_sub_le _ _).trans
    (max_le P.val.property.2.le Q.val.property.2.le)
  have hc := Part53HayesPhase.coeff_eq_of_trunc ht (show w-j ≤ δ by omega)
  rw [coeff_reverse, coeff_reverse, P.val.property.2, Q.val.property.2,
    revAt_le (Nat.sub_le w j), Nat.sub_sub_self hw] at hc
  exact (leadingCoeff_ne_zero.mpr hn)
    (coeff_natDegree.symm.trans (by rw [coeff_sub, hc, sub_self]))

variable [Fintype K]
attribute [local instance] fintypeMonicDegK

/-- The natural finite structure on the ray group, also for a constant
monic modulus and for zero infinity depth. -/
@[instance_reducible] def residualRayFintype {R : K[X]} (hR : R.Monic) (δ : ℕ) :
    Fintype (ResidualRay R δ) := by
  letI := Fintype.ofEquiv (Fin R.natDegree → K)
    (AdjoinRoot.powerBasisAux' hR).equivFun.toEquiv.symm
  have hk : (powerMod (K := K) δ).Monic := monic_X.pow _
  letI := Fintype.ofEquiv (Fin (powerMod (K := K) δ).natDegree → K)
    (AdjoinRoot.powerBasisAux' hk).equivFun.toEquiv.symm
  exact Fintype.ofFinite _

/-- Exact cardinality of every unit-ray fibre on the complete layer. -/
theorem residual_complete_fibre {R : K[X]} {w δ : ℕ} (hR : R.Monic)
    (hs : R.natDegree + δ ≤ w) (g : ResidualRay R δ) :
    ((univ : Finset (ResidualMonic R w)).filter fun P => residualPoint δ P = g).card =
      qK K ^ (w - δ - R.natDegree) := by
  obtain ⟨a,ha⟩ := AdjoinRoot.mk_surjective (g.1 : AdjoinRoot R)
  obtain ⟨v,hv⟩ := AdjoinRoot.mk_surjective (g.2.val : Trunc K δ)
  let U := v %ₘ powerMod (K := K) δ
  have hk : (powerMod (K := K) δ).Monic := monic_X.pow _
  have hd : (powerMod (K := K) δ).natDegree = δ+1 := natDegree_X_pow _
  have hU : U.natDegree ≤ δ := by
    by_cases hz : U = 0
    · simp [hz]
    apply Nat.le_of_lt_succ
    change U.natDegree < δ + 1
    rw [← hd, natDegree_lt_iff_degree_lt hz, ← degree_eq_natDegree hk.ne_zero]
    exact degree_modByMonic_lt _ hk
  have hmk : AdjoinRoot.mk (powerMod (K := K) δ) U = (g.2.val : Trunc K δ) :=
    (AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub v _)).trans hv
  have h1 : U.coeff 0 = 1 := by
    rw [← constant_mk δ U, hmk]
    have hh := g.2.property
    change Units.map (constant (K := K) δ).toMonoidHom g.2.val = 1 at hh
    exact congrArg Units.val hh
  have lift (P : K[X]) : AdjoinRoot.mk R (P %ₘ R) = AdjoinRoot.mk R P :=
    AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub P _)
  rw [← Part53RayCount.class_count hR hs U hU h1 a]
  refine Finset.card_bij (fun P _ => P.val) ?_ ?_ ?_
  · intro P hp
    have h := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · apply modByMonic_eq_of_dvd_sub hR
      apply AdjoinRoot.mk_eq_mk.mp
      rw [ha]
      exact congrArg (fun u : ResidualRay R δ => (u.1 : AdjoinRoot R)) h
    · rw [hmk, ← reverseUnit_coe δ P.val.property.1]
      exact congrArg (fun u : ResidualRay R δ => (u.2.val : Trunc K δ)) h
  · intro P _ Q _ he
    exact Subtype.ext he
  · intro P hp
    obtain ⟨hf,ht⟩ := (mem_filter.mp hp).2
    have hfin : AdjoinRoot.mk R P.val = (g.1 : AdjoinRoot R) := by
      rw [← lift P.val, hf, lift a, ha]
    have hu : IsUnit (AdjoinRoot.mk R P.val) := hfin.symm ▸ g.1.isUnit
    refine ⟨⟨P,hu⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    apply Prod.ext
    · exact Units.ext hfin
    · apply Subtype.ext
      apply Units.ext
      change ((reverseUnit δ P.property.1).val : Trunc K δ) = (g.2.val : Trunc K δ)
      rw [reverseUnit_coe, ht, hmk]

/-- The actual monic sum over units, with no principal term subtracted. -/
def residualSum {R : K[X]} {δ : ℕ} (w : ℕ) (χ : RayChar (ResidualRay R δ)) : ℂ :=
  ∑ P : ResidualMonic R w, charVal χ (residualPoint δ P)

theorem residual_complete_formula {R : K[X]} {w δ : ℕ} (hR : R.Monic)
    (hs : R.natDegree + δ ≤ w) [Fintype (ResidualRay R δ)]
    (χ : RayChar (ResidualRay R δ)) :
    residualSum w χ = (qK K ^ (w - δ - R.natDegree) : ℕ) *
      (if χ = 1 then (Fintype.card (ResidualRay R δ) : ℂ) else 0) := by
  unfold residualSum
  rw [← sum_fiberwise (univ : Finset (ResidualMonic R w)) (residualPoint δ)]
  have hf (g : ResidualRay R δ) :
      (∑ P ∈ (univ : Finset (ResidualMonic R w)).filter (fun P => residualPoint δ P = g),
        charVal χ (residualPoint δ P)) =
      (qK K ^ (w - δ - R.natDegree) : ℕ) * charVal χ g := by
    rw [sum_congr rfl (fun P h => congrArg (charVal χ) (mem_filter.mp h).2),
      sum_const, nsmul_eq_mul, residual_complete_fibre hR hs]
  simp_rw [hf]
  rw [← mul_sum, sum_charVal]

theorem residual_complete_nonprincipal {R : K[X]} {w δ : ℕ} (hR : R.Monic)
    (hs : R.natDegree + δ ≤ w) {χ : RayChar (ResidualRay R δ)} (hn : χ ≠ 1) :
    residualSum w χ = 0 := by
  let := residualRayFintype hR δ
  rw [residual_complete_formula hR hs, ite_eq_right hn, mul_zero]


/-- Dual Bessel for a subset of characters on an injectively labelled set.
No cardinality identity for the full dual group is required. -/
theorem ray_short_bessel {X G : Type*} [Fintype X] [CommGroup G] [Fintype G]
    (f : X → G) (hf : Function.Injective f) (I : Finset (RayChar G)) :
    (∑ χ ∈ I, ‖∑ x : X, charVal χ (f x)‖^2) ≤
      (Fintype.card X : ℝ) * (Fintype.card G : ℝ) := by
  let B (χ : RayChar G) := ∑ x : X, charVal χ (f x)
  let P (g : G) := ∑ χ ∈ I, star (B χ) * charVal χ g
  let S := ∑ χ ∈ I, ‖B χ‖^2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hP : (∑ g : G, ‖P g‖^2) = (Fintype.card G : ℝ) * S := by
    simpa only [P, S, norm_star] using ray_plancherel I (fun χ => star (B χ))
  have hentry : (∑ x : X, P (f x)) = (S : ℂ) := by
    unfold P S
    rw [sum_comm, Complex.ofReal_sum]
    apply sum_congr rfl
    intro χ _
    rw [← mul_sum]
    change star (B χ) * B χ = ((‖B χ‖^2 : ℝ) : ℂ)
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  have hT : S ≤ ∑ x : X, ‖P (f x)‖ := by
    have ht := norm_sum_le univ (fun x => P (f x))
    rwa [hentry, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS] at ht
  have hsub : (∑ x : X, ‖P (f x)‖^2) ≤ (Fintype.card G : ℝ) * S := by
    rw [← hP]
    refine sum_le_sum_of_injOn f hf.injOn (image_subset_iff.mpr (fun x _ => mem_univ _))
      (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  have hc : (∑ x : X, ‖P (f x)‖)^2 ≤
      (Fintype.card X : ℝ) * ∑ x : X, ‖P (f x)‖^2 := by
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ] using
      sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1 : ℝ)) (fun x => ‖P (f x)‖)
  change S ≤ _
  rcases hS.eq_or_lt with he | hp
  · rw [← he]
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc, ← sq]
    exact (pow_le_pow_left₀ hS hT 2).trans
      (hc.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)))

theorem residual_monic_count_le (R : K[X]) (w : ℕ) :
    Fintype.card (ResidualMonic R w) ≤ qK K ^ w := by
  rw [← card_monicDegK]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

/-- A single Bessel estimate valid for *every* residual length; the long
branch is identically zero for the nonprincipal frequencies. -/
theorem residual_energy_le {R : K[X]} (hR : R.Monic) {δ : ℕ} (w : ℕ)
    [Fintype (ResidualRay R δ)] (I : Finset (RayChar (ResidualRay R δ)))
    (hn : ∀ χ ∈ I, χ ≠ 1) :
    (∑ χ ∈ I, ‖residualSum w χ‖^2) ≤
      ((qK K : ℝ)^w) * Fintype.card (ResidualRay R δ) := by
  rcases le_total w (R.natDegree+δ) with hs | hs
  · refine (ray_short_bessel (residualPoint (R := R) (w := w) δ)
      (residual_point_injective hs) I).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast residual_monic_count_le R w)
      (Nat.cast_nonneg _)
  · rw [sum_eq_zero (fun χ hχ => by
        rw [residual_complete_nonprincipal hR hs (hn χ hχ), norm_zero, zero_pow (by decide : 2 ≠ 0)])]
    exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)

/-- An unnormalized bucket bound with the residual term now paid. The only
input on A is the separate bound for its character transform. -/
theorem residual_bucket_bessel {R : K[X]} (hR : R.Monic) {δ : ℕ} (w : ℕ)
    [Fintype (ResidualRay R δ)] {X : Type*} (s : Finset X) (label : X → ResidualRay R δ)
    (I : Finset (RayChar (ResidualRay R δ))) (hn : ∀ χ ∈ I, χ ≠ 1)
    (A : RayChar (ResidualRay R δ) → ℂ) (M : ℕ) (U : ℝ)
    (hsize : ∀ y, (s.filter fun x => label x = y).card ≤ M)
    (hA : ∀ χ ∈ I, ‖A χ‖ ≤ U) :
    (∑ x ∈ s, ‖∑ χ ∈ I, (A χ * residualSum w χ) * charVal χ (label x)‖^2) ≤
      (M : ℝ) * Fintype.card (ResidualRay R δ)^2 * U^2 * (qK K : ℝ)^w := by
  refine (ray_bucket_bessel s label I A (residualSum w) M U ?_ hA).trans ?_
  · intro y
    refine le_trans ?_ (hsize y)
    apply card_le_card
    intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    exact hz
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (residual_energy_le hR w I hn) (sq_nonneg U))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans_eq ?_
  ring


/-- The normalized nonprincipal variance, with the conjugated character
and the q^m |H| normalizer as in the witness expansion. The cardinality
of H cancels exactly, including when the modulus is constant. -/
theorem residual_bucket_normalized {R : K[X]} (hR : R.Monic) {δ : ℕ} (w m : ℕ)
    [Fintype (ResidualRay R δ)] {X : Type*} (s : Finset X) (label : X → ResidualRay R δ)
    (I : Finset (RayChar (ResidualRay R δ))) (hn : ∀ χ ∈ I, χ ≠ 1)
    (A : RayChar (ResidualRay R δ) → ℂ) (M : ℕ) (U : ℝ)
    (hsize : ∀ y, (s.filter fun x => label x = y).card ≤ M)
    (hA : ∀ χ ∈ I, ‖A χ‖ ≤ U) :
    (∑ x ∈ s, ‖(∑ χ ∈ I, (A χ * residualSum w χ) * star (charVal χ (label x))) /
      ((qK K : ℂ)^m * Fintype.card (ResidualRay R δ))‖^2) ≤
      (M : ℝ) * U^2 * (qK K : ℝ)^w / ((qK K : ℝ)^m)^2 := by
  have hs (g : ResidualRay R δ) : (s.filter fun x => (label x)⁻¹ = g).card ≤ M := by
    refine le_trans ?_ (hsize g⁻¹)
    apply card_le_card
    intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, inv_eq_iff_eq_inv.mp he⟩
  have h := residual_bucket_bessel hR w s (fun x => (label x)⁻¹) I hn A M U hs hA
  have hc (χ : RayChar (ResidualRay R δ)) (g : ResidualRay R δ) :
      star (charVal χ g) = charVal χ g⁻¹ := by
    rw [conj_charVal_eq]
    simp only [charVal, MonoidHom.inv_apply, map_inv]
  have hq : 0 < (qK K : ℝ) := by
    exact_mod_cast (show 0 < qK K from Fintype.card_pos)
  have hH : 0 < (Fintype.card (ResidualRay R δ) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  simp only [hc, norm_div, norm_mul, norm_pow, Complex.norm_natCast, div_pow, ← sum_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq (by ring)

end
end SuperPolyChar2.Part63
