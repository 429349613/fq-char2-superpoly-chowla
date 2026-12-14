import SuperPolyChar2.Part63BucketMoment
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Unnormalized character orthogonality over the entire finite ray group.
The coefficients are arbitrary (in particular, not constrained to unit norm). -/
namespace SuperPolyChar2.Part63
open Finset
open scoped Classical
noncomputable section
variable {G : Type*} [CommGroup G] [Fintype G]

abbrev RayChar (G : Type*) [CommGroup G] := G →* ℂˣ

def charVal (χ : RayChar G) (x : G) : ℂ := (χ x : ℂ)

theorem sum_charVal (χ : RayChar G) :
    (∑ x : G, charVal χ x) = if χ = 1 then (Fintype.card G : ℂ) else 0 := by
  classical
  split_ifs with h
  · subst χ
    simp [charVal]
  · obtain ⟨t, ht⟩ : ∃ t : G, charVal χ t ≠ 1 := by
      by_contra hn
      push Not at hn
      apply h
      ext t
      exact hn t
    have he : (∑ x : G, charVal χ (t*x)) = ∑ x : G, charVal χ x :=
      Fintype.sum_equiv (Equiv.mulLeft t) _ _ (fun _ => rfl)
    simp only [charVal, map_mul, Units.val_mul, ← mul_sum] at he
    exact eq_zero_of_mul_eq_self_left ht he

theorem sum_charVal_pair (χ ψ : RayChar G) :
    (∑ x : G, charVal χ x * charVal ψ⁻¹ x) =
      if χ=ψ then (Fintype.card G : ℂ) else 0 := by
  have hf : χ*ψ⁻¹=1 ↔ χ=ψ := by
    constructor
    · intro h
      apply MonoidHom.ext
      intro x
      have hx : χ x * (ψ x)⁻¹ = 1 := by
        simpa only [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.one_apply] using
          congrArg (fun f : RayChar G => f x) h
      exact mul_inv_eq_one.mp hx
    · intro h
      subst ψ
      apply MonoidHom.ext
      intro x
      simp
  simpa only [charVal, MonoidHom.mul_apply, Units.val_mul, hf] using
    (sum_charVal (χ*ψ⁻¹))

/-- Algebraic Plancherel. For the genuine norm identity, use v=conj u
and the fact that a character on a finite group has root-of-unity values. -/
theorem ray_bilinear_plancherel (I : Finset (RayChar G)) (u v : RayChar G → ℂ) :
    (∑ x : G, (∑ χ ∈ I, u χ * charVal χ x) * (∑ ψ ∈ I, v ψ * charVal ψ⁻¹ x)) =
      (Fintype.card G : ℂ) * ∑ χ ∈ I, u χ * v χ := by
  have expand (x : G) :
      (∑ χ ∈ I, u χ * charVal χ x) * (∑ ψ ∈ I, v ψ * charVal ψ⁻¹ x) =
      ∑ χ ∈ I, ∑ ψ ∈ I, (u χ * v ψ) * (charVal χ x * charVal ψ⁻¹ x) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro χ _
    rw [mul_sum]
    apply sum_congr rfl
    intro ψ _
    ring
  simp_rw [expand]
  rw [sum_comm]
  calc
    _ = ∑ χ ∈ I, ∑ ψ ∈ I, (u χ * v ψ) * (∑ x : G, charVal χ x * charVal ψ⁻¹ x) := by
      apply sum_congr rfl
      intro χ _
      rw [sum_comm]
      simp_rw [mul_sum]
    _ = _ := by
      simp_rw [sum_charVal_pair, mul_ite, mul_zero]
      rw [mul_sum]
      apply sum_congr rfl
      intro χ hχ
      rw [sum_eq_single_of_mem χ hχ]
      · simp [mul_comm]
      · intro ψ hψ hne
        simp [Ne.symm hne]

theorem norm_charVal (χ : RayChar G) (x : G) : ‖charVal χ x‖ = 1 := by
  have hz : charVal χ x ^ Fintype.card G = 1 := by
    simp [charVal, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one]
  exact Complex.norm_eq_one_of_pow_eq_one hz Fintype.card_pos.ne'

theorem conj_charVal_eq (χ : RayChar G) (x : G) :
    star (charVal χ x) = charVal χ⁻¹ x := by
  have a : (charVal χ x) * charVal χ⁻¹ x = 1 := by
    simp [charVal]
  have b : star (charVal χ x) * charVal χ x = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, norm_charVal]
    norm_num
  calc
    _ = star (charVal χ x) * (charVal χ x * charVal χ⁻¹ x) := by rw [a,mul_one]
    _ = _ := by rw [← mul_assoc,b,one_mul]

/-- Spectral square mass of arbitrary character coefficients, including
coefficients restricted to a subset of nonprincipal ray characters. -/
theorem ray_plancherel (I : Finset (RayChar G)) (u : RayChar G → ℂ) :
    (∑ x : G, ‖∑ χ ∈ I, u χ * charVal χ x‖^2) =
      (Fintype.card G : ℝ) * ∑ χ ∈ I, ‖u χ‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
  have sq_cast (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_comm]
  simp_rw [sq_cast]
  have e (x : G) : star (∑ χ ∈ I, u χ * charVal χ x) =
      ∑ χ ∈ I, star (u χ) * charVal χ⁻¹ x := by
    simp [star_mul, mul_comm, conj_charVal_eq]
  simp_rw [e]
  exact ray_bilinear_plancherel I u (fun χ => star (u χ))

/-- Simultaneous second moment over the actual labels of the input tuples.
Multiplicities are charged once, after Plancherel over the whole ray group. -/
theorem ray_bucket_bessel {X : Type*} (s : Finset X) (label : X → G)
    (I : Finset (RayChar G)) (A B : RayChar G → ℂ) (M : ℕ) (U : ℝ)
    (hsize : ∀ y : G, (s.filter fun x => label x = y).card ≤ M)
    (hA : ∀ χ ∈ I, ‖A χ‖ ≤ U) :
    (∑ x ∈ s, ‖∑ χ ∈ I, (A χ*B χ)*charVal χ (label x)‖^2) ≤
      (M : ℝ) * ((Fintype.card G : ℝ) * (U^2 * ∑ χ ∈ I, ‖B χ‖^2)) := by
  classical
  have mass := second_moment_le_of_bucket_card s Finset.univ label
    (fun y => ‖∑ χ ∈ I, (A χ*B χ)*charVal χ y‖) M
    (fun x _ => mem_univ (label x)) (fun y _ => hsize y)
  rw [ray_plancherel I (fun χ => A χ*B χ)] at mass
  apply mass.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  apply sum_le_sum
  intro χ hχ
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hA χ hχ) 2) (by positivity)

end
end SuperPolyChar2.Part63
