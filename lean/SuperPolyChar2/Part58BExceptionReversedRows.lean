import SuperPolyChar2.Part58BExceptionReverse
import SuperPolyChar2.Part58BExceptionQTwo
import SuperPolyChar2.Part58BExceptionAssembly

/-!
# Part 58B: reversed estimate on the actual residual rows

At fixed d, the union over prime-square witnesses costs at most 2^ℓ,
while the nonzero Wronskian condition with each witness saves 2ℓ bits.
At fixed d,a the determinant injection bounds the number of completions.
-/

namespace SuperPolyChar2.Part58BExceptions

open Polynomial Finset Part58 Part46f Part34
open Char2Chowla.Part27a1 Part58BExceptionWronskian Part58BExceptionQTwo
open scoped Classical

noncomputable section

set_option maxHeartbeats 320000

private abbrev F := ZMod 2
private abbrev Row := R × R × R × R

private theorem toLayer {f : R} {i : ℕ} (hf : f ∈ monics F i) : f ∈ layer F true i := by
  apply Part58BExceptionWronskian.mem_top.mpr
  simpa [monics, MonicDegK] using hf

private theorem layer_count (i : ℕ) : (layer F true i).card = 2^i :=
  card_layer (K := F) true i

private def revSlice (d P : R) (A : ℕ) :=
  (layer F true A).filter (fun a => Irreducible P ∧ ¬ P ∣ d ∧ W d a ≠ 0 ∧ P^2 ∣ W d a)

private def revUnion (d : R) (A ℓ : ℕ) :=
  (layer F true ℓ).biUnion (fun P => revSlice d P A)

private theorem slice_bound {d P : R} {A ℓ : ℕ} (dm : d.Monic) (da : d.natDegree ≤ A)
    (hp : P ∈ layer F true ℓ) :
    (revSlice d P A).card * 2^(2*ℓ) ≤ 2^A := by
  by_cases hs : (revSlice d P A).Nonempty
  · obtain ⟨a,ha⟩ := hs
    obtain ⟨ham,pi,hpd,hn,hdiv⟩ := mem_filter.mp ha
    obtain ⟨pm,pd⟩ := Part58BExceptionWronskian.mem_top.mp hp
    obtain ⟨hg,mm,ms,de⟩ := sqPartK_props dm
    have hpg : ¬ P ∣ sqPartK d := by
      intro h
      apply hpd
      exact (h.trans (dvd_pow_self _ (by decide : 2 ≠ 0))).trans
        (show sqPartK d ^ 2 ∣ d from ⟨sqfCoreK d, de⟩)
    have hma : (sqfCoreK d).natDegree ≤ A :=
      (natDegree_le_of_dvd (show sqfCoreK d ∣ d from
        ⟨sqPartK d ^ 2, by rw [mul_comm]; exact de⟩) dm.ne_zero).trans da
    have hd : (W d a).natDegree ≤ A := by
      have row := W_mem dm ham
      generalize outputTop true (A+d.natDegree) = parity at row
      cases parity
      · have := natDegree_lt_of_mem_degreeLTK (mem_low.mp row) hn
        omega
      · have := (Part58BExceptionWronskian.mem_top.mp row).2
        omega
    have hℓ := (natDegree_le_of_dvd hdiv hn).trans hd
    rw [natDegree_pow,pd] at hℓ
    have hbound := reversed_wronskian_card de mm ms hma pm pi hpg
    rw [pd] at hbound
    have hc : (revSlice d P A).card ≤ 2^(A-2*ℓ) := by
      refine (card_le_card ?_).trans hbound
      intro a ha
      obtain ⟨ha,_,_,hn,hdiv⟩ := mem_filter.mp ha
      simp only [mem_filter]
      exact ⟨ha,hn,hdiv⟩
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [← pow_add,Nat.sub_add_cancel hℓ]
  · rw [not_nonempty_iff_eq_empty.mp hs, card_empty,zero_mul]
    exact Nat.zero_le _

private theorem union_bound {d : R} {A : ℕ} (dm : d.Monic) (da : d.natDegree ≤ A)
    (ℓ : ℕ) : (revUnion d A ℓ).card * 2^ℓ ≤ 2^A := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^ℓ by positivity)
  rw [mul_assoc, ← pow_add, ← two_mul]
  unfold revUnion
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ _P ∈ layer F true ℓ, 2^A := sum_le_sum fun _ hp => slice_bound dm da hp
    _ = _ := by rw [sum_const,smul_eq_mul,layer_count,mul_comm]

private theorem reverse_row_mem {H : R} {n i j ℓ s : ℕ} {p : Row}
    (hp : p ∈ squareRows H n i j ℓ s) :
    p.2.2.2 ∈ layer F true j ∧ p.1 ∈ revUnion p.2.2.2 (n-i) ℓ ∧
      (p.2.2.1,p.2.1) ∈ completions n j i H p.2.2.2 p.1 := by
  rcases p with ⟨a,b,c,d⟩
  obtain ⟨hl,he,_,hn,_,_,P,pm,pi,pd,hpd,hdiv⟩ := mem_filter.mp hp
  obtain ⟨ha,hl⟩ := mem_product.mp hl
  obtain ⟨hb,hl⟩ := mem_product.mp hl
  obtain ⟨hc,hd⟩ := mem_product.mp hl
  have hpd' : ¬ P ∣ d := fun hdv => hpd
    ((hdv.trans (dvd_mul_left d b)).trans (dvd_mul_right (b*d) H))
  refine ⟨toLayer hd,mem_biUnion.mpr ⟨P,Part58BExceptionWronskian.mem_top.mpr ⟨pm,pd⟩,
    mem_filter.mpr ⟨toLayer ha,pi,hpd',hn,hdiv⟩⟩,mem_filter.mpr ⟨mem_product.mpr
      ⟨toLayer hc,toLayer hb⟩,?_⟩⟩
  change c*d+H = a*b
  rw [← he,add_assoc,add_self_polyK,add_zero]

private theorem by_fibre {α β : Type*} [DecidableEq β] {S : Finset α} {T : Finset β}
    {L : ℕ} (f : α → β) (hm : ∀ x ∈ S, f x ∈ T)
    (hb : ∀ y ∈ T, (S.filter (fun x => f x = y)).card ≤ L) :
    S.card ≤ T.card * L := by
  rw [card_eq_sum_card_fiberwise hm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum hb

private theorem fixed_d {H d : R} {n i j ℓ s : ℕ} (hh : H ≠ 0) (hij : i ≤ j)
    (hd : d ∈ layer F true j) :
    ((squareRows H n i j ℓ s).filter (fun p => p.2.2.2 = d)).card ≤
      (revUnion d (n-i) ℓ).card * 2^H.natDegree := by
  apply by_fibre Prod.fst
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact he ▸ (reverse_row_mem hp).2.1
  intro a _
  have hc := completions_card_le (n := n) (j := i) hh hd a
  rw [Nat.sub_eq_zero_of_le hij,zero_add] at hc
  refine le_trans (card_le_card_of_injOn (fun p : Row => (p.2.2.1,p.2.1)) ?_ ?_) hc
  · intro p hp
    obtain ⟨hp,ha⟩ := mem_filter.mp hp
    obtain ⟨hp,hd'⟩ := mem_filter.mp hp
    rw [← ha,← hd']
    exact (reverse_row_mem hp).2.2
  · intro p hp q hq h
    obtain ⟨hp,hpa⟩ := mem_filter.mp hp
    obtain ⟨hq,hqa⟩ := mem_filter.mp hq
    have hd' := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    have hc := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    exact Prod.ext (hpa.trans hqa.symm) (Prod.ext hb (Prod.ext hc hd'))

/-- Integer form of the reversed estimate. No rounding loss for large ℓ:
if a witness is too large, the nonzero Wronskian slice is empty. -/
theorem reversed_rows_card {H : R} {n i j ℓ s : ℕ} (hh : H ≠ 0) (hij : i ≤ j)
    (room : i+j ≤ n) :
    (squareRows H n i j ℓ s).card * 2^ℓ ≤ 2^(n+(j-i)+H.natDegree) := by
  let S := squareRows H n i j ℓ s
  have hm : ∀ p ∈ S, p.2.2.2 ∈ layer F true j := fun _ hp => (reverse_row_mem hp).1
  change S.card * 2^ℓ ≤ _
  rw [card_eq_sum_card_fiberwise hm, sum_mul]
  calc
    _ ≤ ∑ _d ∈ layer F true j, 2^(n-i)*2^H.natDegree := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨dm,dd⟩ := Part58BExceptionWronskian.mem_top.mp hd
      refine (Nat.mul_le_mul_right _ (fixed_d hh hij hd)).trans ?_
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right _ (union_bound dm (by omega) ℓ)
    _ = _ := by
      rw [sum_const,smul_eq_mul,layer_count,←pow_add,←pow_add]
      congr 1; omega

/-- Direct input to the reversed component of SixBounds. -/
theorem reversed_rows_normalized {H : R} {n i j ℓ s : ℕ} (hh : H ≠ 0)
    (hn : 1000 * H.natDegree ≤ n) (hr : squareRange n i j ℓ s) :
    (squareRows H n i j ℓ s).card / (2:ℝ)^n ≤
      (2:ℝ)^(((j-i : ℕ) : ℝ) - ℓ + (n:ℝ)/1000) := by
  obtain ⟨hij,_,hr,_,_⟩ := hr
  have h := reversed_rows_card (ℓ := ℓ) (s := s) hh hij (by omega : i+j ≤ n)
  have h' : ((squareRows H n i j ℓ s).card : ℝ) * 2^ℓ ≤ 2^(n+(j-i)+H.natDegree) :=
    by exact_mod_cast h
  have hdeg : 1000 * (H.natDegree : ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^ℓ)
  refine h'.trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_natCast (2:ℝ) n, ← Real.rpow_natCast (2:ℝ) ℓ,
    ← Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  simp only [Nat.cast_add]
  linarith

end
end SuperPolyChar2.Part58BExceptions

#print axioms SuperPolyChar2.Part58BExceptions.reversed_rows_card
#print axioms SuperPolyChar2.Part58BExceptions.reversed_rows_normalized
