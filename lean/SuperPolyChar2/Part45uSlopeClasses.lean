import SuperPolyChar2.Part42q2SlopeGram
import SuperPolyChar2.Part39pFixedShiftClasses

/-! # Exact normalization of short-slope classes

Within a fixed gcd and square-part class the short input has the form
b = g s² Q. The core Q can be averaged over the complete monic layer,
putting zero weight on the excluded columns. This also applies to a
class refined by a residue condition modulo g.
-/

namespace SuperPolyChar2.Part45u

open Polynomial Finset Char2Chowla.Part27a1 Part39a Part39s Part40d
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

noncomputable def multiplySlope {c : K[X]} (hc : c.Monic) (D : ℕ) :
    MonicDegK K D ↪ MonicDegK K (c.natDegree + D) where
  toFun x := ⟨c*x.1,hc.mul x.2.1, by rw [hc.natDegree_mul x.2.1, x.2.2]⟩
  inj' := by
    intro x y he
    exact Subtype.ext (mul_left_cancel₀ hc.ne_zero (congrArg Subtype.val he))

omit [Fintype K] in
private theorem in_slope_range {c : K[X]} (hc : c.Monic) {D : ℕ}
    (b : MonicDegK K (c.natDegree+D)) (hdvd : c ∣ b.1) :
    ∃ x, multiplySlope hc D x = b := by
  obtain ⟨x,hx⟩ := hdvd
  have hm : x.Monic := by
    have hm' := b.2.1
    rw [hx, Polynomial.Monic, leadingCoeff_mul, hc, one_mul] at hm'
    exact hm'
  have hd : x.natDegree = D := by
    have eq := b.2.2
    rw [hx,hc.natDegree_mul hm] at eq
    omega
  exact ⟨⟨x,hm,hd⟩,Subtype.ext hx.symm⟩

/-- Sum a class before dividing by the size of the original layer. -/
theorem class_sum {c : K[X]} (hc : c.Monic) (D : ℕ)
    (S : Finset (MonicDegK K (c.natDegree+D))) (hS : ∀ b ∈ S, c ∣ b.1)
    (v : MonicDegK K (c.natDegree+D) → ℂ) :
    ∑ b ∈ S, v b =
      ∑ x : MonicDegK K D, if multiplySlope hc D x ∈ S then v (multiplySlope hc D x) else 0 := by
  classical
  symm
  conv_lhs => rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ => multiplySlope hc D x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx; exact (mem_filter.mp hx).2
  · intro x _ y _ he; exact (multiplySlope hc D).injective he
  · intro b hb
    obtain ⟨x,hx⟩ := in_slope_range hc b (hS b hb)
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx ▸ hb⟩,hx⟩

/-- The zero-padded core average has prefactor q^(-deg c), independently
of the number of permitted or coprime cores in the class. -/
theorem normalized_class {c : K[X]} (hc : c.Monic) (D : ℕ)
    (S : Finset (MonicDegK K (c.natDegree+D))) (hS : ∀ b ∈ S, c ∣ b.1)
    (v : MonicDegK K (c.natDegree+D) → ℂ) :
    complexAvg (fun b => if b ∈ S then v b else 0) =
      ((qK K : ℂ)^c.natDegree)⁻¹ *
        complexAvg (fun x : MonicDegK K D =>
          if multiplySlope hc D x ∈ S then v (multiplySlope hc D x) else 0) := by
  classical
  unfold complexAvg
  rw [← Finset.sum_filter, filter_mem_eq_inter, univ_inter, class_sum hc D S hS]
  simp only [card_monicDegK, Nat.cast_pow, Complex.ofReal_pow, Complex.ofReal_natCast, pow_add,
    Nat.cast_mul, Complex.ofReal_mul, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Reindex a block of the actual bilinear kernel, preserving the complex
weights on both sides and the original short-side normalization. -/
theorem bilinear_class {c : K[X]} (hc : c.Monic) (A D : ℕ)
    (S : Finset (MonicDegK K (c.natDegree+D))) (hS : ∀ b ∈ S, c ∣ b.1)
    (f : K[X] → ℤ) (h : K[X]) (α β : K[X] → ℂ) :
    complexAvg (fun a : MonicDegK K A => α a.1 * complexAvg
      (fun b => if b ∈ S then β b.1 * (f (b.1*a.1+h) : ℂ) else 0)) =
      ((qK K : ℂ)^c.natDegree)⁻¹ * complexAvg (fun a : MonicDegK K A =>
        α a.1 * complexAvg (fun x : MonicDegK K D => if multiplySlope hc D x ∈ S
          then β (c*x.1) * (f ((c*x.1)*a.1+h) : ℂ) else 0)) := by
  classical
  simp_rw [normalized_class hc D S hS]
  unfold complexAvg
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  change α a.1 * (_ * _) = _ * (α a.1 * _)
  rw [← mul_assoc, mul_comm (α a.1), mul_assoc]
  rfl

/-- Interchange the two complete finite sums before grouping short slopes. -/
theorem swap_complex_avg {X Y : Type*} [Fintype X] [Fintype Y] (v : X → Y → ℂ) :
    complexAvg (fun x => complexAvg (v x)) =
      complexAvg (fun y => complexAvg (fun x => v x y)) := by
  unfold complexAvg
  simp only [← Finset.sum_div]
  rw [Finset.sum_comm]
  ring

private theorem bounded_avg {X : Type*} [Fintype X] [Nonempty X] (v : X → ℂ)
    (hv : ∀ x, ‖v x‖ ≤ 1) : ‖complexAvg v‖ ≤ 1 := by
  have hc : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  unfold complexAvg
  rw [norm_div,Complex.norm_real,Real.norm_natCast,div_le_one hc]
  exact (norm_sum_le ..).trans (by simpa using Finset.sum_le_sum (s:=univ) (fun x _ => hv x))

/-- Discarded slopes cost their density. The retained terms are unnormalized
class sums divided by the size of the *full* short layer. An arbitrarily
small residue class can therefore be kept without dividing by its density. -/
theorem partition_bound {G : Type*} [DecidableEq G]
    (f : K[X] → ℤ) (hf : ∀ z, |f z| ≤ 1) (h : K[X]) (A B : ℕ) (α β : K[X] → ℂ)
    (hα : ∀ z, ‖α z‖ ≤ 1) (hβ : ∀ z, ‖β z‖ ≤ 1)
    (keep : Finset (MonicDegK K B)) (key : MonicDegK K B → G) :
    let row (b : MonicDegK K B) := complexAvg (fun a : MonicDegK K A =>
      α a.1 * (β b.1 * (f (b.1*a.1+h) : ℂ)))
    ‖weightedShift f h A B α β‖ ≤
      ((univ \ keep).card : ℝ)/(qK K:ℝ)^B +
      ∑ g ∈ keep.image key, ‖(∑ b ∈ keep with key b = g, row b) / (qK K:ℂ)^B‖ := by
  classical
  intro row
  let _ : Nonempty (MonicDegK K A) := ⟨⟨Polynomial.X^A,monic_X_pow _,natDegree_X_pow _⟩⟩
  have hrow (b : MonicDegK K B) : ‖row b‖ ≤ 1 := by
    apply bounded_avg
    intro a
    rw [norm_mul,norm_mul]
    have hf' : ‖(f (b.1*a.1+h):ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast hf _
    exact (mul_le_mul (hα _) (mul_le_mul (hβ _) hf' (norm_nonneg _) zero_le_one)
      (by positivity) zero_le_one).trans_eq (by norm_num)
  have swap : weightedShift f h A B α β = complexAvg row := by
    rw [← swap_complex_avg]
    unfold weightedShift complexAvg
    simp only [Complex.ofReal_intCast]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.mul_sum, mul_div_assoc]
  have partition := sum_fiberwise_of_maps_to (s:=keep) (t:=keep.image key)
    (fun b hb => mem_image_of_mem key hb) row
  have split : (∑ b, row b) = (∑ b ∈ univ \ keep, row b) +
      ∑ g ∈ keep.image key, ∑ b ∈ keep with key b = g, row b := by
    rw [partition,sum_sdiff (subset_univ keep)]
  rw [swap]
  change ‖(∑ b, row b) / ((Fintype.card (MonicDegK K B):ℝ):ℂ)‖ ≤ _
  rw [card_monicDegK, Nat.cast_pow,Complex.ofReal_pow, Complex.ofReal_natCast,
    split,add_div]
  apply (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_div,norm_pow,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right ((norm_sum_le ..).trans
      (by simpa using sum_le_sum (s:=univ \ keep) fun x _ => hrow x)) (by positivity)
  · rw [Finset.sum_div]
    exact norm_sum_le ..

end SuperPolyChar2.Part45u
