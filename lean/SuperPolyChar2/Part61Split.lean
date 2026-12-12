import SuperPolyChar2.Part60Defs

/-! # Exact square coordinates and leading-coefficient loss

The first coordinate records the odd coefficients and the second the even
coefficients. Both bijections include the zero-length boxes.
-/

namespace SuperPolyChar2.Part61

open Polynomial Finset Part46f
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A
open scoped Classical

attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Over the whole coefficient box both square coordinates vary independently. -/
theorem box_square_split (M : ℕ) (f : K[X] → ℝ) :
    (∑ u : degreeLT K M, f u.val) =
      ∑ b : degreeLT K (M / 2), ∑ a : degreeLT K ((M + 1) / 2),
        f (a.val ^ 2 + X * b.val ^ 2) := by
  let P := degreeLT K (M / 2) × degreeLT K ((M + 1) / 2)
  let split (u : degreeLT K M) : P :=
    (⟨split1K u.val, by
      rw [mem_degreeLT, degree_lt_iff_coeff_zero]
      intro i hi
      rw [coeff_split1K, (degree_lt_iff_coeff_zero u.val M).mp (mem_degreeLT.mp u.property)
        (2 * i + 1) (by omega), map_zero]⟩,
     ⟨split0K u.val, by
      rw [mem_degreeLT, degree_lt_iff_coeff_zero]
      intro i hi
      rw [coeff_split0K, (degree_lt_iff_coeff_zero u.val M).mp (mem_degreeLT.mp u.property)
        (2 * i) (by omega), map_zero]⟩)
  let combine (p : P) := p.2.val ^ 2 + X * p.1.val ^ 2
  have recover (u : degreeLT K M) : combine (split u) = u.val :=
    (frobenius_split_exists_K u.val).symm
  have inj : Function.Injective split := by
    intro u v e
    exact Subtype.ext ((recover u).symm.trans ((congrArg combine e).trans (recover v)))
  have same : Fintype.card (degreeLT K M) = Fintype.card P := by
    unfold P
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, card_degreeLTK, ← pow_add,
      show M / 2 + (M + 1) / 2 = M by omega]
  let e := Equiv.ofBijective split
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, same⟩)
  calc
    _ = ∑ p : P, f (combine p) :=
      Fintype.sum_equiv e _ _ (fun u => congrArg f (recover u).symm)
    _ = _ := Fintype.sum_prod_type _

/-- The prescribed leading monomial is kept outside the two free boxes. -/
theorem monic_square_split (L : ℕ) (f : K[X] → ℝ) :
    (∑ v ∈ monics K L, f v) =
      ∑ u : degreeLT K (L / 2), ∑ w : degreeLT K ((L + 1) / 2),
        f (X ^ L + X * u.val ^ 2 + w.val ^ 2) := by
  rw [monics, sum_image (fun _ _ _ _ e => Subtype.val_injective e)]
  have h : (∑ v : MonicDegK K L, f v.val) =
      ∑ r : degreeLT K L, f (X ^ L + r.val) :=
    (Fintype.sum_equiv (degreeLTEquivMonicDegK K L) _ _ (fun _ => rfl)).symm
  rw [h, box_square_split L (fun r => f (X ^ L + r))]
  refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
  rw [add_comm (w.val ^ 2), add_assoc]

omit [CharP K 2] in
/-- The top k coefficients vanish precisely on the smaller degree box. -/
theorem box_tail_card_eq (N k : ℕ) (h : k ≤ N) :
    ((univ : Finset (degreeLT K N)).filter
      (fun u => u.val.degree < ↑(N - k))).card = qK K ^ (N - k) := by
  have hn : N - k ≤ N := (Nat.le_add_right (N - k) k).trans_eq (Nat.sub_add_cancel h)
  rw [← card_degreeLTK, ← card_univ]
  refine card_bij (fun u hu =>
    (⟨u.val, mem_degreeLT.mpr (mem_filter.mp hu).2⟩ : degreeLT K (N - k))) ?_ ?_ ?_
  · exact fun _ _ => mem_univ _
  · exact fun _ _ _ _ e => Subtype.ext (congrArg (fun x : degreeLT K (N - k) => x.val) e)
  · intro u _
    have hd := mem_degreeLT.mp u.property
    exact ⟨⟨u.val, mem_degreeLT.mpr (hd.trans_le (WithBot.coe_le_coe.mpr hn))⟩,
      mem_filter.mpr ⟨mem_univ _, hd⟩, rfl⟩

omit [CharP K 2] in
theorem box_tail_card (N k : ℕ) (h : k ≤ N) :
    ((univ : Finset (degreeLT K N)).filter
      (fun u => u.val.degree < ↑(N - k))).card ≤ qK K ^ (N - k) :=
  (box_tail_card_eq (K := K) N k h).le

end SuperPolyChar2.Part61
