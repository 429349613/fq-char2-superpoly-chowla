import SuperPolyChar2.Part33aSelberg1DApModQ
import Mathlib.Data.Nat.Log

/-!
# The actual LA square-part cutoff

For fixed J the paper's b ≤ ceil(log₂ n)^2 lies below m/8 uniformly in
all moving targets, because m ≥ floor(16n/J). The raw square tail is
counted on the original monic D-box, without assuming D squarefree.
-/
namespace SuperPolyChar2.Part63

open Polynomial Finset Char2Chowla.Part27a1
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK

private theorem compact_axis_cube_pow {u : ℕ} (hu : 10 ≤ u) : u^3 ≤ 2^u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    have h1 := Nat.mul_le_mul_right n hn
    have h2 := Nat.mul_le_mul_right (n^2) hn
    nlinarith only [hn,h1,h2,ih]

/-- In the ordinary inverse-power regime the actual logarithmic cutoff
already supplies the stronger room needed to count large gcds. -/
theorem compact_axis_square_cut {n J b m : ℕ} (hJ : 0 < J)
    (hn : 2^(10+J) ≤ n) (hb : b ≤ (Nat.clog 2 n)^2) (hm : 16*n/J ≤ m) :
    8*b ≤ m := by
  let u := Nat.clog 2 n
  have h : 10+J ≤ u :=
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.log_le_clog _ _)
  have hn' : 1 < n := (show 1 < 2^(10+J) from
    one_lt_pow₀ (by decide) (by omega)).trans_le hn
  have hpre : 2^(u-1) < n := Nat.pow_pred_clog_lt_self 2 hn'
  have hp : 2^u ≤ 2*n := by
    rw [show u = u-1+1 by omega, pow_succ]
    omega
  have hmul : b*J ≤ 2*n := calc
    b*J ≤ u^2*u := Nat.mul_le_mul hb (by omega)
    _ = u^3 := (pow_succ u 2).symm
    _ ≤ 2^u := compact_axis_cube_pow (by omega)
    _ ≤ 2*n := hp
  apply le_trans _ hm
  rw [Nat.le_div_iff_mul_le hJ, Nat.mul_assoc]
  omega

variable {K : Type*} [Field K] [Fintype K]

/-- Full original D-layer on which some square divisor has degree
strictly above the cutoff in its square root. -/
def compactAxisBadSquare (K : Type*) [Field K] [Fintype K] (d t : ℕ) :
    Finset (MonicDegK K d) :=
  univ.filter fun D => ∃ s : K[X], s.Monic ∧ t < s.natDegree ∧ s^2 ∣ D.val

/-- Uniform counting of the genuine exceptional set before restoring
arithmetic weights. It costs only (d+1) q^(-t) of the full box. -/
theorem compact_axis_bad_square_card (K : Type*) [Field K] [Fintype K] (d t : ℕ) :
    (compactAxisBadSquare K d t).card * qK K^t ≤ (d+1)*qK K^d := by
  let A := (range (d+1)).filter fun j => t < j ∧ 2*j ≤ d
  let B := fun j (s : MonicDegK K j) =>
    (univ : Finset (MonicDegK K d)).filter fun D => s.val^2 ∣ D.val
  let T := fun j => (univ : Finset (MonicDegK K j)).biUnion (B j)
  have hsub : compactAxisBadSquare K d t ⊆ A.biUnion T := by
    intro D hD
    obtain ⟨s,hs,ht,hd⟩ := (mem_filter.mp hD).2
    have hsq := natDegree_le_of_dvd hd D.property.1.ne_zero
    rw [natDegree_pow, D.property.2] at hsq
    refine mem_biUnion.mpr ⟨s.natDegree, mem_filter.mpr ⟨mem_range.mpr (by omega),ht,hsq⟩,
      mem_biUnion.mpr ⟨⟨s,hs,rfl⟩,mem_univ _,mem_filter.mpr ⟨mem_univ _,hd⟩⟩⟩
  have hT (j : ℕ) (hj : j ∈ A) : (T j).card * qK K^t ≤ qK K^d := by
    obtain ⟨ht,hd⟩ := (mem_filter.mp hj).2
    have hB (s : MonicDegK K j) : (B j s).card = qK K ^ (d-2*j) := by
      have he : (s.val^2).natDegree = 2*j := by rw [natDegree_pow, s.property.2]
      have hcount := Part33a.card_monicDegK_ap_dvd
        (N := d) (Q := (1 : K[X])) (C := 0) (s.property.1.pow 2)
        isCoprime_one_left (he.le.trans hd)
      simpa only [one_mul,add_zero,he] using hcount
    have hsum : (T j).card ≤ qK K ^ j * qK K ^ (d-2*j) := by
      refine card_biUnion_le.trans ?_
      simp only [hB, sum_const, card_univ, card_monicDegK, smul_eq_mul, le_refl]
    refine (Nat.mul_le_mul_right _ hsum).trans ?_
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  have hA : A.card ≤ d+1 := (card_filter_le _ _).trans (card_range _).le
  refine (Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum hT).trans ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hA

/-- Reinstating the full weight requires its second moment on the
original box, not a pointwise bound. All extra inner sums can remain
inside w. -/
theorem compact_axis_bad_square_cauchy (d a t : ℕ)
    (w : MonicDegK K d → MonicDegK K a → ℂ) :
    ‖∑ D ∈ compactAxisBadSquare K d t, ∑ A, w D A‖^2 * (qK K:ℝ)^t ≤
      ((d:ℝ)+1) * (qK K:ℝ)^(d+a) * ∑ D, ∑ A, ‖w D A‖^2 := by
  let B := compactAxisBadSquare K d t ×ˢ (univ : Finset (MonicDegK K a))
  let f := fun x : MonicDegK K d × MonicDegK K a => w x.1 x.2
  have hcs : (∑ x ∈ B, ‖f x‖)^2 ≤ (∑ _x ∈ B, (1:ℝ)) * ∑ x ∈ B, ‖f x‖^2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul B (fun _ _ => by positivity)
      (fun _ _ => by positivity) (fun _ _ => by rw [one_mul])
  rw [sum_const, nsmul_eq_mul, mul_one] at hcs
  have he : (∑ D ∈ compactAxisBadSquare K d t, ∑ A, w D A) = ∑ x ∈ B, f x := by
    unfold B f
    rw [sum_product]
  have hcard : B.card * qK K^t ≤ (d+1)*qK K^(d+a) := by
    unfold B
    rw [card_product, card_univ, card_monicDegK, mul_right_comm, pow_add, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (compact_axis_bad_square_card K d t)
  have hw : (∑ x ∈ B, ‖f x‖^2) ≤ ∑ D, ∑ A, ‖w D A‖^2 := by
    change (∑ x ∈ B, ‖f x‖^2) ≤ ∑ D, ∑ A, ‖f (D,A)‖^2
    rw [← Fintype.sum_prod_type (fun x => ‖f x‖^2)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  rw [he]
  refine (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hcs) (by positivity)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul (by exact_mod_cast hcard) hw (by positivity) (by positivity)

end
end SuperPolyChar2.Part63
