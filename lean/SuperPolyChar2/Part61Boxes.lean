import SuperPolyChar2.Part61Freeze
import SuperPolyChar2.Part61LargeU

/-!
# The three exceptional sets in the odd coefficient box

The bound counts the actual short leading block and both large-square
events before applying any estimate for a surviving square-coordinate
slice. No point-count constant depending on a geometric stratum enters.
-/

namespace SuperPolyChar2.Part61

open Polynomial Finset Filter Part46f Part59
open Char2Chowla.Part27a1
open scoped Classical Topology
attribute [local instance] fintypeDegreeLTK
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- The two critical polynomials in the u coordinate are V+Q·u and W+B·u. -/
def RegularBox (n L : ℕ) (Q B V W : K[X]) (u : degreeLT K (L/2)) : Prop :=
  (¬ u.val.degree < ↑(L/2 - n/10000)) ∧
  (¬ LargeSquare (n/60000+1) Q (V+Q*u.val)) ∧
  (¬ LargeSquare (n/60000+1) B (W+B*u.val))

private theorem graph_top_count {n N : ℕ} (h : 20000 ≤ n) (hN : n ≤ 6*N) :
    (((univ : Finset (degreeLT K N)).filter
        (fun u => u.val.degree < ↑(N-n/10000))).card : ℝ) ≤
      (qK K : ℝ)^N * ((qK K : ℝ)^(-(1:ℝ)/80000))^n := by
  have hq1 : (1:ℝ) < qK K := by exact_mod_cast (Fintype.one_lt_card (α := K))
  have hp : (0:ℝ) < qK K := zero_lt_one.trans hq1
  have hn : n ≤ 80000 * (n/10000) := by omega
  have hr : (n:ℝ) ≤ 80000 * ((n/10000:ℕ):ℝ) := by exact_mod_cast hn
  rw [box_tail_card_eq N (n/10000) (by omega), Nat.cast_pow,
    ← Real.rpow_natCast, ← Real.rpow_natCast _ N,
    ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hq1.le
  rw [Nat.cast_sub (show n/10000 ≤ N by omega)]
  linarith

private theorem filter_union_three {α : Type*} (s : Finset α)
    (p p' p'' : α → Prop) [DecidablePred p] [DecidablePred p'] [DecidablePred p'']
    (f : α → Prop) [DecidablePred f] (hs : ∀ u, f u → p u ∨ p' u ∨ p'' u) :
    (s.filter f).card ≤ (s.filter p).card + (s.filter p').card + (s.filter p'').card := by
  have he : s.filter f ⊆ (s.filter p ∪ s.filter p') ∪ s.filter p'' := by
    intro u hu
    obtain ⟨hm, hf⟩ := mem_filter.mp hu
    rcases hs u hf with a | b | c
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hm,a⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hm,b⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,c⟩)
  exact (card_le_card he).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))

variable [CharP K 2]

/-- A fixed coefficient loss, plus two uniform large-square estimates. -/
theorem bad_box_count (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, 9*n < 25*L → L ≤ n →
      ∀ Q B V W : K[X], Q ≠ 0 → B ≠ 0 → Q.natDegree ≤ n → B.natDegree ≤ n →
        V.natDegree ≤ 2*n → W.natDegree ≤ 2*n →
        (((univ : Finset (degreeLT K (L/2))).filter
          (fun u => ¬RegularBox n L Q B V W u)).card : ℝ) ≤
        5 * (qK K : ℝ)^(L/2) * ((qK K : ℝ)^(-(1:ℝ)/80000))^n := by
  filter_upwards [large_u_card K, eventually_ge_atTop (20000:ℕ)] with n hc hn
  intro L hl hu Q B V W hQ hB hq hb hv hw
  have hN : n ≤ 6*(L/2) := by omega
  have b₀ := graph_top_count (K:=K) hn hN
  have b₁ := hc (L/2) hN (by omega) Q V hQ hq hv
  have b₂ := hc (L/2) hN (by omega) B W hB hb hw
  have h := filter_union_three (univ : Finset (degreeLT K (L/2)))
    (fun u => u.val.degree < ↑(L/2-n/10000))
    (fun u => LargeSquare (n/60000+1) Q (V+Q*u.val))
    (fun u => LargeSquare (n/60000+1) B (W+B*u.val))
    (fun u => ¬RegularBox n L Q B V W u) (by
      intro u hf
      by_contra! hbad
      exact hf ⟨not_lt.mpr hbad.1,hbad.2⟩)
  have hr := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_add, Nat.cast_add] at hr
  exact hr.trans ((add_le_add (add_le_add b₀ b₁) b₂).trans_eq (by ring))

private theorem box_triangle {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] (f : α → ℝ) {A B : ℝ} (ha : 0 ≤ A)
    (ht : ∀ u, |f u| ≤ B) (hg : ∀ u, ¬p u → |f u| ≤ A) :
    |∑ u ∈ s, f u| ≤ (s.card:ℝ)*A + ((s.filter p).card:ℝ)*B := by
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ u ∈ s, (A + if p u then B else 0) := by
      apply sum_le_sum
      intro u _
      split
      · exact (ht u).trans (le_add_of_nonneg_left ha)
      · rename_i h
        simpa using hg u h
    _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, sum_const,
                    nsmul_eq_mul, nsmul_eq_mul]

set_option maxHeartbeats 900000 in
/-- Exact summation of the graph estimates over the two even and odd boxes. -/
theorem sum_square_boxes (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (hq : 4096 ≤ qK K) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, 9*n < 25*L → L ≤ n →
      ∀ Q B V W : K[X], Q ≠ 0 → B ≠ 0 → Q.natDegree ≤ n → B.natDegree ≤ n →
        V.natDegree ≤ 2*n → W.natDegree ≤ 2*n →
      ∀ f : K[X] → ℝ, (∀ v, |f v| ≤ 1) →
        (∀ u : degreeLT K (L/2), RegularBox n L Q B V W u →
          FrozenGraph n L (fun w => f (X^L + X*u.val^2 + w^2))) →
      |∑ v ∈ monics K L, f v| ≤
        7 * ((n:ℝ)+1) * (qK K:ℝ)^L * ((qK K:ℝ)^(-(1:ℝ)/80000))^n := by
  filter_upwards [bad_box_count K, eventually_ge_atTop (20000:ℕ)] with n hc hn
  intro L hl hu Q B V W hQ hB hq' hb hv hw f ht hg
  let q := (qK K:ℝ)
  let R := (q^(-(1:ℝ)/80000))^n
  have hp : 0 < q := by unfold q; exact_mod_cast (show 0 < qK K by omega)
  have hR : 0 ≤ R := by unfold R; positivity
  let F := fun u : degreeLT K (L/2) =>
    ∑ w : degreeLT K ((L+1)/2), f (X^L + X*u.val^2 + w.val^2)
  have htriv (u) : |F u| ≤ q^((L+1)/2) := by
    unfold F
    apply (abs_sum_le_sum_abs ..).trans
    refine (sum_le_sum (fun w _ => ht (X^L + X*u.val^2 + w.val^2))).trans_eq ?_
    rw [sum_const, card_univ, card_degreeLTK, nsmul_eq_mul, Nat.cast_pow, mul_one]
  have hgood (u : degreeLT K (L/2)) (h : ¬¬RegularBox n L Q B V W u) :
      |F u| ≤ 2*((n:ℝ)+1)*q^((L+1)/2)*R :=
    frozen_bound hq hn hl hu (hg u (not_not.mp h))
  rw [monic_square_split]
  refine (box_triangle univ (fun u => ¬RegularBox n L Q B V W u) F
    (by positivity) htriv hgood).trans ?_
  rw [card_univ, card_degreeLTK, Nat.cast_pow]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (hc L hl hu Q B V W hQ hB hq' hb hv hw) (by positivity))).trans
  change q^(L/2) * (2*((n:ℝ)+1)*q^((L+1)/2)*R)
    + 5*q^(L/2)*R*q^((L+1)/2) ≤ 7*((n:ℝ)+1)*q^L*R
  have hpow : q^(L/2) * q^((L+1)/2) = q^L := by rw [← pow_add]; congr 1; omega
  calc
    _ = (2*((n:ℝ)+1)+5)*(q^(L/2)*q^((L+1)/2))*R := by ring
    _ ≤ _ := by rw [hpow]; gcongr; linarith [Nat.cast_nonneg (α:=ℝ) n]

end
end SuperPolyChar2.Part61
