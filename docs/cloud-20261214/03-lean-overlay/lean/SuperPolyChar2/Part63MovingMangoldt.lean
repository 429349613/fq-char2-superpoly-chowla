import SuperPolyChar2.Part53AdditiveVaughanArithmetic
import SuperPolyChar2.Part63CollarAlgebra
import SuperPolyChar2.Part63MovingReflection

/-! Complementary-degree von Mangoldt decomposition on the actual monic layer,
over every finite characteristic two field. This is a finite exact identity. -/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open SuperPolyChar2.Part53AdditiveVaughanArithmetic
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

def movingLambda (f : K[X]) : ℝ := mangoldt f

def movingDegreeWeight (n : ℕ) (a : K[X]) : ℝ :=
  (muK a : ℝ) * ((n:ℝ)-a.natDegree)

/-- Monic Möbius inversion of the exact prime-power degree weight. -/
theorem moving_mangoldt_eq_mobius_degree {f : K[X]} (hf : f.Monic) :
    mangoldt f = Part53AdditiveVaughanArithmetic.convolution muK (fun b => (b.natDegree : ℤ)) f := by
  let O : K[X] → ℤ := fun _ => 1
  have he : Part53AdditiveVaughanArithmetic.convolution (Part53AdditiveVaughanArithmetic.convolution muK O) mangoldt f = mangoldt f := by
    rw [← convolution_unit_left mangoldt hf]
    unfold Part53AdditiveVaughanArithmetic.convolution
    apply sum_congr rfl
    intro d hd
    have dm := ((mem_monicDivisorsK hf.ne_zero).mp hd).1
    exact congrArg (fun x : ℤ => x * mangoldt (f /ₘ d)) (convolution_mobius_one dm)
  rw [← he, convolution_assoc _ _ _ hf]
  unfold Part53AdditiveVaughanArithmetic.convolution
  apply sum_congr rfl
  intro a ha
  obtain ⟨am,b,eq⟩ := (mem_monicDivisorsK hf.ne_zero).mp ha
  have bm := Monic.of_mul_monic_left am (eq ▸ hf)
  rw [eq,mul_divByMonic_cancel_left _ am]
  exact congrArg (fun x : ℤ => muK a * x)
    ((convolution_comm O mangoldt bm).trans (convolution_mangoldt_one bm))


def movingRow (n i : ℕ) (f : K[X]) : ℝ :=
  ∑ a ∈ monics K i, if a ∣ f then movingDegreeWeight n a else 0

theorem movingRow_sum (n m : ℕ) (f : K[X]) :
    (∑ i ∈ range (m+1), movingRow n i f) =
      ∑ a ∈ monicDegLeFinsetK K m, if a ∣ f then movingDegreeWeight n a else 0 := by
  have maps (a : K[X]) (ha : a ∈ monicDegLeFinsetK K m) :
      a.natDegree ∈ range (m+1) := mem_range.mpr (Nat.lt_succ_of_le (mem_monicDegLeFinsetK.mp ha).2)
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro i hi
  have e : (monicDegLeFinsetK K m).filter (fun a => a.natDegree=i) =
      monics K i := by
    ext a
    simp only [mem_filter,mem_monicDegLeFinsetK,mem_monic_layer]
    have := mem_range.mp hi
    constructor
    · exact fun p => ⟨p.1.1,p.2⟩
    · exact fun p => ⟨⟨p.1,by omega⟩,p.2⟩
  rw [e,movingRow]

theorem movingLambda_rows {n : ℕ} {f : K[X]} (hf : f ∈ monics K n) :
    movingLambda f = ∑ i ∈ range (n+1), movingRow n i f := by
  obtain ⟨fm,fd⟩ := mem_monic_layer.mp hf
  rw [movingLambda,moving_mangoldt_eq_mobius_degree fm,Part53AdditiveVaughanArithmetic.convolution,Int.cast_sum,movingRow_sum,← sum_filter]
  have e : (monicDegLeFinsetK K n).filter (· ∣ f) = monicDivisorsK f := by
    unfold monicDivisorsK
    rw [fd]
  rw [e]
  apply sum_congr rfl
  intro a ha
  obtain ⟨am,b,eq⟩ := (mem_monicDivisorsK fm.ne_zero).mp ha
  have bm := Monic.of_mul_monic_left am (eq ▸ fm)
  rw [eq,am.natDegree_mul bm] at fd
  have sum : (a.natDegree:ℝ)+b.natDegree=n := by exact_mod_cast fd
  rw [eq,mul_divByMonic_cancel_left _ am,movingDegreeWeight,Int.cast_mul,Int.cast_natCast,←sum]
  ring

def movingMuRow (i : ℕ) (f : K[X]) : ℝ :=
  ∑ a ∈ monics K i, if a ∣ f then (muK a : ℝ) else 0

theorem movingRow_eq_muRow (n i : ℕ) (f : K[X]) :
    movingRow n i f = ((n : ℝ) - i) * movingMuRow i f := by
  unfold movingRow movingMuRow
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  have had := (mem_monic_layer.mp ha).2
  by_cases hd : a ∣ f
  · simp [hd, movingDegreeWeight, had, mul_comm]
  · simp [hd]

theorem movingMuRow_sum_eq {n : ℕ} {f : K[X]} (hf : f ∈ monics K n) :
    (∑ i ∈ range (n+1), movingMuRow i f) = ∑ a ∈ monicDivisorsK f, (muK a : ℝ) := by
  classical
  have hdeg := (mem_monic_layer.mp hf).2
  have hs : ∀ a ∈ monicDegLeFinsetK K n, a.natDegree ∈ range (n+1) := by
    intro a ha
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_monicDegLeFinsetK.mp ha).2)
  have hfilter : (monicDegLeFinsetK K n).filter (· ∣ f) = monicDivisorsK f := by
    unfold monicDivisorsK
    rw [hdeg]
  rw [← hfilter, sum_filter, ← sum_fiberwise_of_maps_to hs]
  apply sum_congr rfl
  intro i hi
  have e : (monicDegLeFinsetK K n).filter (fun a => a.natDegree = i) =
      monics K i := by
    ext a
    simp only [mem_filter, mem_monicDegLeFinsetK, mem_monic_layer]
    have hi' := mem_range.mp hi
    constructor
    · exact fun p => ⟨p.1.1,p.2⟩
    · exact fun p => ⟨⟨p.1,by omega⟩,p.2⟩
  rw [e,movingMuRow]

theorem movingMuRow_sum_zero {n : ℕ} (hn : 0 < n) {f : K[X]}
    (hf : f ∈ monics K n) :
    (∑ i ∈ range (n+1), movingMuRow i f) = 0 := by
  obtain ⟨fm,fd⟩ := mem_monic_layer.mp hf
  have hne : f ≠ 1 := by
    intro he
    rw [he, natDegree_one] at fd
    omega
  rw [movingMuRow_sum_eq hf, ← Int.cast_sum, Part47j.monic_divisor_mobius fm]
  simp [hne]

theorem moving_mangoldt_half_complement {n : ℕ} (hn : 0 < n) {f : K[X]}
    (hf : f ∈ monics K n) :
    movingLambda f =
      ∑ d ∈ range (n+1), halfWeight n d * (movingMuRow d f - movingMuRow (n-d) f) := by
  rw [sum_halfWeight_complement, movingLambda_rows hf]
  simp only [movingRow_eq_muRow]
  have h : (∑ i ∈ range (n+1), ((n : ℝ) / 2) * movingMuRow i f) = 0 := by
    rw [← mul_sum, movingMuRow_sum_zero hn hf, mul_zero]
  calc
    _ = ∑ i ∈ range (n+1), (((n : ℝ)/2 - i) * movingMuRow i f +
          ((n : ℝ)/2) * movingMuRow i f) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [sum_add_distrib, h, add_zero]

def movingShortDivisor (n : ℕ) (f : K[X]) : ℝ :=
  ∑ d ∈ range (n+1), halfWeight n d * movingMuRow d f

def movingShortCofactor (n : ℕ) (f : K[X]) : ℝ :=
  ∑ d ∈ range (n+1), halfWeight n d * movingMuRow (n-d) f

theorem movingLambda_eq_short_sub {n : ℕ} (hn : 0 < n) {f : K[X]}
    (hf : f ∈ monics K n) :
    movingLambda f = movingShortDivisor n f - movingShortCofactor n f := by
  rw [moving_mangoldt_half_complement hn hf]
  simp only [movingShortDivisor, movingShortCofactor, mul_sub, sum_sub_distrib]

attribute [local instance] fintypeMonicDegK

def movingGatedBracket (n : ℕ) (h : K[X]) (A B : K[X] → ℝ) : ℝ :=
  ∑ F : MonicDegK K n, if IsCoprime h F.val then A F.val * B (F.val+h) else 0

variable [CharP K 2]

theorem movingGatedBracket_comm {n : ℕ} {h : K[X]} (hd : h.degree < n)
    (A B : K[X] → ℝ) :
    movingGatedBracket n h A B = movingGatedBracket n h B A :=
  gated_moving_bracket_comm hd A B

theorem movingGatedBracket_mangoldt_four {n : ℕ} (hn : 0 < n) {h : K[X]}
    (hd : h.degree < n) :
    movingGatedBracket n h movingLambda movingLambda =
      movingGatedBracket n h (movingShortDivisor n) (movingShortDivisor n) -
      movingGatedBracket n h (movingShortDivisor n) (movingShortCofactor n) -
      movingGatedBracket n h (movingShortCofactor n) (movingShortDivisor n) +
      movingGatedBracket n h (movingShortCofactor n) (movingShortCofactor n) := by
  unfold movingGatedBracket
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  by_cases hu : IsCoprime h f.val
  · have hf : f.val ∈ monics K n := mem_monic_layer.mpr f.property
    have hg : f.val+h ∈ monics K n :=
      mem_monic_layer.mpr ((monicMovingShift hd) f).property
    simp only [hu, ite_true, movingLambda_eq_short_sub hn hf, movingLambda_eq_short_sub hn hg]
    ring
  · simp [hu]

end
end SuperPolyChar2.Part63
