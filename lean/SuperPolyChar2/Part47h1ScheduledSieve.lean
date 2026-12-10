import SuperPolyChar2.Part46hSeparatedSums
import SuperPolyChar2.Part46jPrimeTypeII
import SuperPolyChar2.Part47fSieveSchedule

/-! # Scheduled finite sieve errors on the actual monic layers -/

namespace SuperPolyChar2.Part47h

open Finset Polynomial Filter Char2Chowla.Part27a1
open Part45ah Part46c Part46f Part46g Part46h Part46j Part47f
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
/-- This inequality still displays both low-cutoff arithmetic sums. -/
theorem sieve_triangle (f : K[X]→ℤ) (hf : ∀ a, |f a|≤1) (h : K[X]) {n z0 z y : ℕ}
    (hz : z0≤z) (hfit : z+y≤n) :
    |(sieveSum f h n z y:ℝ)| ≤ |(baseRough f h n z0:ℝ)| +
      |(markedBaseRough f h n z0 z y:ℝ)| +
      (∑ d ∈ Ico z0 z, |(primeLayer f h n d (roughIndicator (K:=K) (d+1)):ℝ)|) +
      (∑ d ∈ Ico z0 z, |(primeLayer f h n d (alphaB z y d):ℝ)|) +
      ((firstTie K n z0 (z-z0)).card:ℝ) + (secondTieMarks K n z0 (z-z0) z y:ℝ) := by
  classical
  let a := baseRough f h n z0
  let b := markedBaseRough f h n z0 z y
  let X := ∑ d ∈ Ico z0 z, primeLayer f h n d (roughIndicator (K:=K) (d+1))
  let Y := ∑ d ∈ Ico z0 z, primeLayer f h n d (alphaB z y d)
  let s := sieveSum f h n z y
  have he := separated_sieve_error f hf h hz hfit
  change |s-(a-b-X+Y)| ≤ _ at he
  have he' : |s| ≤ |s-(a-b-X+Y)| + |a-b-X+Y| := by
    simpa only [sub_add_cancel] using (abs_add_le (s-(a-b-X+Y)) (a-b-X+Y))
  have hX := abs_sum_le_sum_abs (fun d => primeLayer f h n d (roughIndicator (K:=K) (d+1))) (Ico z0 z)
  have hY := abs_sum_le_sum_abs (fun d => primeLayer f h n d (alphaB z y d)) (Ico z0 z)
  change |X| ≤ _ at hX
  change |Y| ≤ _ at hY
  have H : |s| ≤ |a|+|b| +
      (∑ d ∈ Ico z0 z, |primeLayer f h n d (roughIndicator (K:=K) (d+1))|) +
      (∑ d ∈ Ico z0 z, |primeLayer f h n d (alphaB z y d)|) +
      ((firstTie K n z0 (z-z0)).card:ℤ) + (secondTieMarks K n z0 (z-z0) z y:ℤ) := by
    linarith [abs_sub a b,abs_sub (a-b) X,abs_add_le (a-b-X) Y]
  exact_mod_cast H

/-- The mark-to-lower-cutoff ratio stays bounded on the entire schedule. -/
theorem marked_width_le {z y n : ℕ} (hz : 0<z) (hy : y≤n) (h4 : n<4*z) :
    ((Icc z y).card:ℝ)/(z:ℝ) ≤ 4 := by
  apply (div_le_iff₀ (by exact_mod_cast hz)).mpr
  exact_mod_cast (by rw [Nat.card_Icc]; omega : (Icc z y).card ≤ 4*z)

/-- All contributions except the two actual low-cutoff sums are now
controlled individually, including ties after a large marked prime. -/
theorem scheduled_separation {f : K[X]→ℤ} (gap : GapThird f) (hf : ∀ a, |f a|≤1)
    {h : K[X]} (hh : h≠0) {C : ℝ} (hC : 0≤C) :
    ∀ᶠ n : ℕ in atTop,
      let s := smallPrimeCut n
      let z := roughCut n
      let y := sieveTop C n
      |(sieveSum f h n z y:ℝ)| ≤ |(baseRough f h n s:ℝ)| + |(markedBaseRough f h n s z y:ℝ)| +
        45*((qK K:ℝ)^n/(s:ℝ)^2) + 2*((Iq K n:ℝ)/((n:ℝ)+1)^2) := by
  classical
  filter_upwards [cutoff_geometry hC, small_cut_bounds, typeII_room hC,
    prime_band_rapid gap 2, eventually_ge_atTop (h.natDegree+1)] with n H hsmall room rapid hdeg
  let s := smallPrimeCut n
  let z := roughCut n
  let y := sieveTop C n
  obtain ⟨hz,hsz,hzy,_,h4,h2,_,_,_,_,_⟩ := H
  have hs : 0<s := by have := hsmall.1; dsimp [s];omega
  have hy : y≤n := by dsimp [y];omega
  have hfit : z+y≤n := by dsimp [z,y];omega
  have width : ((Icc z y).card:ℝ)/(z:ℝ) ≤ 4 := marked_width_le hz hy h4
  have hwindow (d) (hd : d∈Ico s z) : n.sqrt≤d ∧ 3*d+n.sqrt≤n := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hd
    have hw := room d hl hu.le
    have hdz : 3*z≤n := by dsimp [z,roughCut];omega
    exact ⟨hw.1,by omega⟩
  have hshort (α : ℕ→K[X]→ℤ) (hα : ∀ d∈Ico s z, ∀ a ∈ monics K (n-d), |α d a|≤(n:ℤ)+1) :
      (∑ d ∈ Ico s z, |(primeLayer f h n d (α d):ℝ)|) ≤ (Iq K n:ℝ)/((n:ℝ)+1)^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [mul_comm] using rapid (Ico s z) hwindow h (Or.inl ⟨hh,by omega⟩) α hα
  have hA := hshort (fun d => roughIndicator (K:=K) (d+1))
    (fun _ _ _ ha => by exact_mod_cast (long_weights_le (z:=z) (y:=y) ha).1)
  have hB := hshort (alphaB z y) (fun _ _ _ ha => by exact_mod_cast (long_weights_le ha).2)
  have qpos : 0 < (qK K:ℝ)^n := by have := qK_cast_pos (K:=K); positivity
  have ta := (div_le_iff₀ qpos).mp (first_tie_card K n s (z-s) hs)
  have tb := (div_le_iff₀ qpos).mp (second_tie_marks_bound K n s (z-s) z y hs hz hy)
  have tb' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right width (by positivity : 0 ≤ 9/(s:ℝ)^2)) qpos.le
  have T := sieve_triangle f hf h hsz hfit
  change |(sieveSum f h n z y:ℝ)| ≤ |(baseRough f h n s:ℝ)| + |(markedBaseRough f h n s z y:ℝ)| +
    (∑ d ∈ Ico s z, |(primeLayer f h n d (roughIndicator (K:=K) (d+1)):ℝ)|) +
    (∑ d ∈ Ico s z, |(primeLayer f h n d (alphaB z y d):ℝ)|) +
    ((firstTie K n s (z-s)).card:ℝ) + (secondTieMarks K n s (z-s) z y:ℝ) at T
  change |(sieveSum f h n z y:ℝ)| ≤ _
  change _ ≤ |(baseRough f h n s:ℝ)| + |(markedBaseRough f h n s z y:ℝ)| +
    45*((qK K:ℝ)^n/(s:ℝ)^2) + 2*((Iq K n:ℝ)/((n:ℝ)+1)^2)
  have et := ta.trans_eq (show 9/(s:ℝ)^2*(qK K:ℝ)^n = 9*((qK K:ℝ)^n/(s:ℝ)^2) by ring)
  have eu := (tb.trans tb').trans_eq (show 4*(9/(s:ℝ)^2)*(qK K:ℝ)^n = 36*((qK K:ℝ)^n/(s:ℝ)^2) by ring)
  linarith only [T,hA,hB,et,eu]

end SuperPolyChar2.Part47h
