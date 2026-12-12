import SuperPolyChar2.Part58BExceptionWronskian
import SuperPolyChar2.Part58BExceptionDivisors
import SuperPolyChar2.Part34aDilatedSquareReduction

/-!
# Part 58B: the second Wronskian screens on actual shifted products

Group the first cofactor b by the degree e of its maximal square root
divisor. The 2^-e sparsity of b pays exactly for the e bits lost in
bounding W(b,c). Thus even without discarding any b first, summation
costs only a linear prefactor. No coprimality condition is required.
-/

namespace SuperPolyChar2.Part58BExceptionQTwo

open Polynomial Finset Char2Chowla.Part27a1
open Part58BExceptionWronskian Part58BExceptionDivisors Part34
open scoped Classical
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 800000

noncomputable section

private abbrev F := ZMod 2
private abbrev R := F[X]

/-- For fixed b,c this counts ordered pairs (a,d), with all four degree
conditions in the outer sum. -/
def completions (n i j : ℕ) (h b c : R) : Finset (R × R) :=
  ((layer F true (n-i)) ×ˢ (layer F true j)).filter (fun p => p.1 * b + h = c * p.2)

private theorem card_binary_layer (top : Bool) (k : ℕ) : (layer F top k).card = 2^k :=
  card_layer (K := F) top k

/-- Rather than cancelling gcd(b,c) explicitly, take the determinant with
one existing solution. The quotient h(d-d₀)/b determines d and a. -/
theorem completions_card_le {n i j : ℕ} {h b : R} (hh : h ≠ 0)
    (hb : b ∈ layer F true i) (c : R) :
    (completions n i j h b c).card ≤ 2^(j-i+h.natDegree) := by
  let S := completions n i j h b c
  change S.card ≤ _
  obtain ⟨hm, hd⟩ := mem_top.mp hb
  by_cases hs : S.Nonempty
  · obtain ⟨p₀,h₀⟩ := hs
    obtain ⟨hm₀,he₀⟩ := mem_filter.mp h₀
    let f := fun p : R × R => p₀.1 * p.2 - p.1 * p₀.2
    have det (p : R × R) (hp : p ∈ S) : b * f p = h * (p₀.2 - p.2) := by
      have he := (mem_filter.mp hp).2
      unfold f
      linear_combination p.2 * he₀ - p₀.2 * he
    rw [← card_binary_layer false]
    apply card_le_card_of_injOn f
    · intro p hp
      apply mem_low.mpr
      by_cases hf : f p = 0
      · rw [hf]; exact (degreeLT F _).zero_mem
      have hne : p₀.2 - p.2 ≠ 0 := by
        intro he
        exact mul_ne_zero hm.ne_zero hf ((det p hp).trans (by rw [he,mul_zero]))
      have hl := natDegree_lt_of_mem_degreeLTK
        (diff_mem_low (mem_product.mp hm₀).2 (mem_product.mp (mem_filter.mp hp).1).2) hne
      have he := congrArg natDegree (det p hp)
      rw [natDegree_mul hm.ne_zero hf, natDegree_mul hh hne, hd] at he
      exact mem_degreeLTK_of_natDegree_lt (by omega)
    · intro p hp q hq he
      have hdq := mul_left_cancel₀ hh ((det p hp).symm.trans
        ((congrArg (b * ·) he).trans (det q hq)))
      have h₂ : p.2 = q.2 := by simpa using hdq
      have hep := (mem_filter.mp hp).2
      have heq := (mem_filter.mp hq).2
      rw [h₂] at hep
      exact Prod.ext (mul_right_cancel₀ hm.ne_zero (add_right_cancel (hep.trans heq.symm))) h₂
  · rw [not_nonempty_iff_eq_empty.mp hs, card_empty]
    exact Nat.zero_le _

private theorem powerful_layer (top : Bool) (k r : ℕ) :
    ((layer F top k).filter (fun w => r ≤ (sqfullPartK w).natDegree)).card *
      2 ^ ((r+1)/2) ≤ 8 * 2^k := by
  cases top with
  | false =>
    simp only [layer, Bool.false_eq_true, ite_false, filter_map, card_map]
    exact powerful_tail_degreeLT k r
  | true =>
    simp only [layer, ite_true, filter_map, card_map]
    exact powerful_tail_monic k r

theorem W_powerful {M : R} {A : ℕ} (hm : M.Monic) (hs : Squarefree M)
    (ha : M.natDegree ≤ A) (r : ℕ) :
    ((layer F true A).filter (fun c => r ≤ (sqfullPartK (W M c)).natDegree)).card *
      2 ^ ((r+1)/2) ≤ 8 * 2^A := by
  have E := W_event_card hm hs ha true (fun w => r ≤ (sqfullPartK w).natDegree)
  simp only [qK,F,ZMod.card] at E
  refine (congrArg (· * (2 ^ ((r+1)/2))) E).le.trans ?_
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right _ (powerful_layer _ _ _)).trans ?_
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : (A + M.natDegree)/2 ≤ A)]

def squareDegree (b : R) := (sqPartK b).natDegree

private theorem split_degree {b : R} {i : ℕ} (hb : b ∈ layer F true i) :
    2 * squareDegree b + (sqfCoreK b).natDegree = i := by
  obtain ⟨hm,hd⟩ := mem_top.mp hb
  obtain ⟨hu,hM,_,he⟩ := sqPartK_props hm
  rw [he, (hu.pow 2).natDegree_mul hM, natDegree_pow] at hd
  exact hd

theorem square_degree_count {i e : ℕ} (he : 2*e ≤ i) :
    ((layer F true i).filter (fun b => squareDegree b = e)).card ≤ 2^(i-e) := by
  let S := (layer F true e) ×ˢ (layer F true (i-2*e))
  have hc : S.card = 2^(i-e) := by
    rw [card_product, card_binary_layer, card_binary_layer, ← pow_add]
    congr 1; omega
  rw [← hc]
  apply card_le_card_of_injOn (fun b => (sqPartK b, sqfCoreK b))
  · intro b hb
    obtain ⟨h,hd⟩ := mem_filter.mp hb
    obtain ⟨hu,hM,_,_⟩ := sqPartK_props (mem_top.mp h).1
    have hh := split_degree h
    exact mem_product.mpr ⟨mem_top.mpr ⟨hu,hd⟩,mem_top.mpr ⟨hM,by change (sqfCoreK b).natDegree = _; omega⟩⟩
  · intro b hb d hd heq
    have h := (sqPartK_props (mem_top.mp (mem_filter.mp hb).1).1).2.2.2
    have h' := (sqPartK_props (mem_top.mp (mem_filter.mp hd).1).1).2.2.2
    exact h.trans ((congrArg (fun p : R × R => p.1 ^ 2 * p.2) heq).trans h'.symm)

/-- All tuples (a,b,c,d) of monic degrees (n-i,i,n-j,j) with ab+h=cd
satisfying the chosen screen on Q₂=W(b,c). -/
def screenCount (n i j : ℕ) (h : R) (P : R → Prop) [DecidablePred P] : ℕ :=
  ∑ b ∈ layer F true i,
    ∑ c ∈ (layer F true (n-j)).filter (fun c => P (W b c)),
      (completions n i j h b c).card

/-- The generic weighted counting step. The cost of e lost bits at
fixed b is paid by the scarcity of b with square degree e. -/
theorem screen_bound {n i j save C : ℕ} {h : R} (hh : h ≠ 0)
    (hij : i ≤ j) (hn : i+j ≤ n) (P : R → Prop) [DecidablePred P]
    (bound : ∀ b ∈ layer F true i,
      ((layer F true (n-j)).filter (fun c => P (W b c))).card * 2^save ≤
        C * 2^(n-j) * 2^squareDegree b) :
    screenCount n i j h P * 2^save ≤ (i/2+1) * (C * 2^(n+h.natDegree)) := by
  let B := layer F true i
  let D := fun b => (layer F true (n-j)).filter (fun c => P (W b c))
  let G := fun b => ∑ c ∈ D b, (completions n i j h b c).card
  have row (b : R) (hb : b ∈ B) :
      G b * 2^save ≤ C * 2^(n-j) * 2^squareDegree b * 2^(j-i+h.natDegree) := by
    have hrow : G b ≤ (D b).card * 2^(j-i+h.natDegree) := by
      calc
        _ ≤ ∑ _c ∈ D b, 2^(j-i+h.natDegree) :=
          sum_le_sum fun c _ => completions_card_le hh hb c
        _ = _ := by rw [sum_const, smul_eq_mul]
    refine (Nat.mul_le_mul_right _ hrow).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (bound b hb)
  have hm : ∀ b ∈ B, squareDegree b ∈ range (i/2+1) := by
    intro b hb
    have := split_degree hb
    exact mem_range.mpr (by omega)
  change (∑ b ∈ B, G b) * 2^save ≤ _
  rw [sum_mul, ← sum_fiberwise_of_maps_to hm (fun b => G b * 2^save)]
  calc
    _ ≤ ∑ _e ∈ range (i/2+1), C * 2^(n+h.natDegree) := by
      apply sum_le_sum
      intro e he
      have he' := mem_range.mp he
      let T := B.filter (fun b => squareDegree b = e)
      calc
        _ ≤ ∑ _b ∈ T, C * 2^(n-j) * 2^e * 2^(j-i+h.natDegree) := by
          apply sum_le_sum
          intro b hb
          obtain ⟨hb',hbe⟩ := mem_filter.mp hb
          simpa only [hbe] using row b hb'
        _ = T.card * (C * 2^(n-j) * 2^e * 2^(j-i+h.natDegree)) := by
          rw [sum_const,smul_eq_mul]
        _ ≤ 2^(i-e) * (C * 2^(n-j) * 2^e * 2^(j-i+h.natDegree)) :=
          Nat.mul_le_mul_right _ (square_degree_count (by omega : 2*e ≤ i))
        _ = C * 2^(n+h.natDegree) := by
          rw [mul_assoc C, mul_assoc C, mul_left_comm, ← pow_add, ← pow_add, ← pow_add]
          congr 2
          omega
    _ = _ := by rw [sum_const,smul_eq_mul,card_range]

/-- The zero screen, without any hypothesis on the square part of b. -/
theorem QTwo_zero {n i j : ℕ} {h : R} (hh : h ≠ 0) (hij : i ≤ j) (hn : i+j ≤ n) :
    screenCount n i j h (· = 0) * 2^((n-j+i)/2) ≤ (i/2+1) * 2^(n+h.natDegree) := by
  suffices hc : ∀ b ∈ layer F true i,
      ((layer F true (n-j)).filter (fun c => W b c = 0)).card * 2^((n-j+i)/2) ≤
        1 * 2^(n-j) * 2^squareDegree b by
    simpa only [one_mul] using screen_bound (C := 1) (save := (n-j+i)/2) hh hij hn (· = 0) hc
  intro b hb
  obtain ⟨hu,_,hs,he⟩ := sqPartK_props (mem_top.mp hb).1
  have hd := split_degree hb
  have hle : ((layer F true (n-j)).filter (fun c => W b c = 0)).card ≤
      2 ^ (n-j-(n-j+(sqfCoreK b).natDegree)/2) := by
    have ht := W_event_card (sqPartK_props (mem_top.mp hb).1).2.1 hs (by omega : (sqfCoreK b).natDegree ≤ n-j) true (· = 0)
    simp only [qK, F, ZMod.card] at ht
    refine (card_le_card ?_).trans (ht.le.trans ?_)
    case refine_2 =>
      apply mul_le_of_le_one_left (Nat.zero_le _)
      exact card_le_one.mpr fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    intro c hc
    obtain ⟨hc,hq⟩ := mem_filter.mp hc
    rw [he,W_sq_mul] at hq
    exact mem_filter.mpr ⟨hc,(mul_eq_zero.mp hq).resolve_left hu.ne_zero⟩
  refine (Nat.mul_le_mul_right _ hle).trans ?_
  rw [one_mul, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The large-powerful-part screen, including every b. Summing by e
saves ceil(r/2) bits up to a linear prefactor. -/
theorem QTwo_powerful {n i j : ℕ} {h : R} (hh : h ≠ 0) (hij : i ≤ j)
    (hn : i+j ≤ n) (r : ℕ) :
    screenCount n i j h (fun w => w ≠ 0 ∧ r ≤ (sqfullPartK w).natDegree) *
      2^((r+1)/2) ≤ (i/2+1) * (8 * 2^(n+h.natDegree)) := by
  apply screen_bound hh hij hn
  intro b hb
  obtain ⟨hu,hM,hs,he⟩ := sqPartK_props (mem_top.mp hb).1
  have hd := split_degree hb
  let e := squareDegree b
  let s := r-2*e
  let T := (layer F true (n-j)).filter (fun c => s ≤ (sqfullPartK (W (sqfCoreK b) c)).natDegree)
  have hsub : ((layer F true (n-j)).filter (fun c =>
      W b c ≠ 0 ∧ r ≤ (sqfullPartK (W b c)).natDegree)) ⊆ T := by
    intro c hc
    obtain ⟨hc,hne,hhi⟩ := mem_filter.mp hc
    rw [he,W_sq_mul] at hne hhi
    have hpow := sqfullPartK_natDegree_mul_le hu.ne_zero (right_ne_zero_of_mul hne)
    refine mem_filter.mpr ⟨hc,?_⟩
    change r - 2 * (sqPartK b).natDegree ≤ _
    omega
  refine (Nat.mul_le_mul (card_le_card hsub)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show (r+1)/2 ≤ (s+1)/2+e by unfold s; omega))).trans ?_
  rw [pow_add, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (W_powerful hM hs (by omega) s)

end
end SuperPolyChar2.Part58BExceptionQTwo

#print axioms SuperPolyChar2.Part58BExceptionQTwo.completions_card_le
#print axioms SuperPolyChar2.Part58BExceptionQTwo.W_powerful
#print axioms SuperPolyChar2.Part58BExceptionQTwo.square_degree_count
#print axioms SuperPolyChar2.Part58BExceptionQTwo.screen_bound
#print axioms SuperPolyChar2.Part58BExceptionQTwo.QTwo_zero
#print axioms SuperPolyChar2.Part58BExceptionQTwo.QTwo_powerful
