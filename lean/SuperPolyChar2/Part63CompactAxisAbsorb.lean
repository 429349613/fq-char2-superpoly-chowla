import SuperPolyChar2.Part63CompactAxisLift
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Absorbing true divisor and short-label costs in a linear gain

The loss from the count of all short polynomials is only used after
the same-Q diagonal has already been treated. There is no restriction
on the numerical sizes of the fixed powers J, B or C.
-/
namespace SuperPolyChar2.Part63
open Polynomial Finset Filter Char2Chowla.Part27a1 Part32a Part34
open scoped Classical Topology
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K]

/-- Injection into the entire short polynomial box; no roughness or
squarefreeness of the tags is used. -/
theorem compact_axis_label_card (L : Finset K[X]) {z : ℕ}
    (hl : ∀ E ∈ L, E.natDegree ≤ z) : L.card ≤ qK K ^ (z+1) := by
  let u : L → degreeLT K (z+1) := fun E => ⟨E.val, by
    rw [mem_degreeLT]
    exact lt_of_le_of_lt degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (hl E.val E.property)))⟩
  have hi : Function.Injective u := fun _ _ h => Subtype.ext (congrArg (fun x : degreeLT K (z+1) => x.val) h)
  simpa only [Fintype.card_coe,card_degreeLTK] using Fintype.card_le_of_injective u hi

private theorem compact_axis_scalar_identity (A t n : ℝ) (J B C : ℕ) :
    2*(((A*t)^C*n^(3*J))^2 * (t*(A*t)^(2*C))^2)*n^B =
      2*A^(6*C)*n^(6*J+B)*t^(6*C+2) := by
  simp only [mul_pow,pow_add,pow_mul]
  ring

/-- One fixed envelope pays for both genuine powers of the divisor
function and all short labels. As usual, the threshold is not effective. -/
theorem compact_axis_gain_absorb (q : ℝ) (hq : 1 < q) {R : ℕ} (hR : 0 < R)
    (J C B : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ 2*δ*(R:ℝ) ≤ 1 ∧ ∀ A : ℝ, 0 < A → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ D : ℕ, n ≤ R*D →
      let t := q^(δ*(n:ℝ))
      let W := (A*t)^C*(n:ℝ)^(3*J)
      let G := t*(A*t)^(2*C)
      2*(W^2*G^2*(q^D)⁻¹) ≤ 1/(n:ℝ)^B := by
  let c := 6*C+2
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hc : 0 < (c:ℝ) := by unfold c; positivity
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
  let δ := 1 / (2*(c:ℝ)*(R:ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have hs : 2*δ*(R:ℝ) ≤ 1 := by
    have ht : (1:ℝ) ≤ c := by exact_mod_cast (by unfold c; omega : 1 ≤ c)
    unfold δ
    field_simp
    linarith
  refine ⟨δ,hδ,hs,?_⟩
  intro A hA
  let base := q^(δ*(c:ℝ))
  have hb : 1 < base := Real.one_lt_rpow hq (by positivity)
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^(6*J+B) / base^n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt _ hb
  have hlim' := hlim.const_mul (2*A^(6*C))
  rw [mul_zero] at hlim'
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim'.eventually_lt_const (by norm_num : (0:ℝ)<1))
  refine ⟨max 1 N,?_⟩
  intro n hn D hD t W G
  have hn0 : (0:ℝ) < n := by exact_mod_cast (max_le_iff.mp hn).1
  have hpay : 2*A^(6*C)*(n:ℝ)^(6*J+B) ≤ t^c := by
    have hp : 2*A^(6*C)*((n:ℝ)^(6*J+B)/base^n) < 1 := hN n (max_le_iff.mp hn).2
    rw [← mul_div_assoc,div_lt_iff₀ (pow_pos (zero_lt_one.trans hb) _),one_mul] at hp
    refine hp.le.trans_eq ?_
    unfold base t
    rw [← Real.rpow_mul_natCast hq0.le,← Real.rpow_mul_natCast hq0.le,mul_right_comm]
  have hsave : t^c*t^c ≤ q^D := by
    have hnD : (n:ℝ) ≤ (R:ℝ)*D := by exact_mod_cast hD
    unfold t
    rw [← Real.rpow_mul_natCast hq0.le,← Real.rpow_add hq0,
      ← Real.rpow_natCast q D]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    unfold δ
    field_simp
    linarith
  rw [le_div_iff₀ (pow_pos hn0 _),← mul_assoc,← div_eq_mul_inv,div_mul_eq_mul_div,
    div_le_iff₀ (pow_pos hq0 _),one_mul]
  unfold W G
  rw [compact_axis_scalar_identity]
  exact (mul_le_mul_of_nonneg_right hpay (pow_nonneg
    (Real.rpow_nonneg hq0.le _) _)).trans hsave

end
end SuperPolyChar2.Part63
