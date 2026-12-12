import SuperPolyChar2.Part58WallDefs

/-! # Exact binary two-sided truncation, including the strict moving-divisor wall -/
namespace SuperPolyChar2.Part58
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part36b1b Part46f Part46h1 Part53AdditiveVaughanArithmetic
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 800000

theorem shift_mem {n : ℕ} (hn : 2 < n) {f : R} (hf : f ∈ monics (ZMod 2) n) :
    f+h ∈ monics (ZMod 2) n := by
  obtain ⟨fm,fd⟩ := mem_monic_layer.mp hf
  have hs : h.natDegree < f.natDegree := by
    rw [fd,h,Part54CStripBinaryBox.shift_natDegree]
    exact hn
  exact mem_monic_layer.mpr ⟨fm.add_of_left (degree_lt_degree hs),
    (natDegree_add_eq_left_of_natDegree_lt hs).trans fd⟩

theorem bracket_comm {n : ℕ} (hn : 2 < n) (A B : R → ℝ) :
    bracket n A B = bracket n B A := by
  have inv (f : R) : f+h+h = f := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  refine sum_bij' (fun f _ => f+h) (fun f _ => f+h)
    (fun _ hf => shift_mem hn hf) (fun _ hf => shift_mem hn hf)
    (fun f _ => inv f) (fun f _ => inv f) ?_
  intro f _
  rw [inv,mul_comm]

theorem four_brackets (n : ℕ) :
    bracket n Lambda Lambda = bracket n (U n) Lambda + bracket n Lambda (U n)
      - bracket n (U n) (U n) + bracket n (V n) (V n) := by
  unfold bracket V
  rw [← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Monic Möbius inversion of the exact prime-power degree weight. -/
theorem mangoldt_eq_mobius_degree {f : R} (hf : f.Monic) :
    mangoldt f = Part53AdditiveVaughanArithmetic.convolution muK (fun b => (b.natDegree : ℤ)) f := by
  let O : R → ℤ := fun _ => 1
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

def row (n i : ℕ) (f : R) : ℝ :=
  ∑ a ∈ monics (ZMod 2) i, if a ∣ f then w n a else 0

theorem row_sum (n m : ℕ) (f : R) :
    (∑ i ∈ range (m+1), row n i f) =
      ∑ a ∈ monicDegLeFinsetK (ZMod 2) m, if a ∣ f then w n a else 0 := by
  have maps (a : R) (ha : a ∈ monicDegLeFinsetK (ZMod 2) m) :
      a.natDegree ∈ range (m+1) := mem_range.mpr (Nat.lt_succ_of_le (mem_monicDegLeFinsetK.mp ha).2)
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro i hi
  have e : (monicDegLeFinsetK (ZMod 2) m).filter (fun a => a.natDegree=i) =
      monics (ZMod 2) i := by
    ext a
    simp only [mem_filter,mem_monicDegLeFinsetK,mem_monic_layer]
    have := mem_range.mp hi
    constructor
    · exact fun p => ⟨p.1.1,p.2⟩
    · exact fun p => ⟨⟨p.1,by omega⟩,p.2⟩
  rw [e,row]

theorem Lambda_rows {n : ℕ} {f : R} (hf : f ∈ monics (ZMod 2) n) :
    Lambda f = ∑ i ∈ range (n+1), row n i f := by
  obtain ⟨fm,fd⟩ := mem_monic_layer.mp hf
  rw [Lambda,mangoldt_eq_mobius_degree fm,Part53AdditiveVaughanArithmetic.convolution,Int.cast_sum,row_sum,← sum_filter]
  have e : (monicDegLeFinsetK (ZMod 2) n).filter (· ∣ f) = monicDivisorsK f := by
    unfold monicDivisorsK
    rw [fd]
  rw [e]
  apply sum_congr rfl
  intro a ha
  obtain ⟨am,b,eq⟩ := (mem_monicDivisorsK fm.ne_zero).mp ha
  have bm := Monic.of_mul_monic_left am (eq ▸ fm)
  rw [eq,am.natDegree_mul bm] at fd
  have sum : (a.natDegree:ℝ)+b.natDegree=n := by exact_mod_cast fd
  rw [eq,mul_divByMonic_cancel_left _ am,w,Int.cast_mul,Int.cast_natCast,←sum]
  ring

theorem U_rows (n : ℕ) (f : R) : U n f = ∑ i ∈ range (L n+1), row n i f :=
  (row_sum n (L n) f).symm

theorem V_rows {n : ℕ} {f : R} (hf : f ∈ monics (ZMod 2) n) :
    V n f = ∑ i ∈ range (n+1), if L n < i then row n i f else 0 := by
  rw [V,Lambda_rows hf,U_rows,← sum_filter]
  apply sub_eq_iff_eq_add.mpr
  have e : (range (n+1)).filter (fun i => ¬ L n < i) = range (L n+1) := by
    ext i
    rw [Finset.mem_filter,mem_range,mem_range];unfold L
    omega
  rw [←e]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

/-- A block sums over all f=ab, f+h=cd. The two monic cofactors are
unique, and n-i and n-j are exactly their degrees. -/
def block (n i j : ℕ) : ℝ := bracket n (row n i) (row n j)

def Tgt (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
    if L n < i ∧ L n < j ∧ n < i+j then block n i j else 0

def Tle (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
    if L n < i ∧ L n < j ∧ i+j ≤ n then block n i j else 0

theorem bracket_sum {n : ℕ} {A B : R → ℝ} (hn : 2 < n)
    (m : ℕ) (W : ℕ → R → ℝ)
    (ha : ∀ f ∈ monics (ZMod 2) n, A f = ∑ i ∈ range (m+1), W i f)
    (hb : ∀ f ∈ monics (ZMod 2) n, B f = ∑ i ∈ range (m+1), W i f) :
    bracket n A B =
      ∑ i ∈ range (m+1), ∑ j ∈ range (m+1), bracket n (W i) (W j) := by
  unfold bracket
  calc
    _ = ∑ f ∈ monics (ZMod 2) n, ∑ i ∈ range (m+1), ∑ j ∈ range (m+1),
          W i f * W j (f+h) := by
      apply sum_congr rfl
      intro f hf
      rw [ha f hf,hb _ (shift_mem hn hf),sum_mul]
      simp only [mul_sum]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

theorem UU_blocks {n : ℕ} (hn : 2 < n) :
    bracket n (U n) (U n) = ∑ i ∈ range (L n+1), ∑ j ∈ range (L n+1), block n i j :=
  bracket_sum hn (L n) (row n) (fun f _ => U_rows n f) (fun f _ => U_rows n f)

theorem VV_split {n : ℕ} (hn : 2 < n) :
    bracket n (V n) (V n) = Tle n + Tgt n := by
  rw [bracket_sum hn n (fun i f => if L n < i then row n i f else 0)
    (fun _ h => V_rows h) (fun _ h => V_rows h), Tle,Tgt,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hi : L n < i <;> by_cases hj : L n < j <;> by_cases hij : i+j ≤ n <;>
    simp [hi,hj,hij,block,bracket,show n < i+j ↔ ¬i+j≤n from not_le.symm]

theorem block_count (n i j : ℕ) :
    block n i j =
      ∑ a ∈ monics (ZMod 2) i, ∑ c ∈ monics (ZMod 2) j,
        w n a * w n c *
          (((monics (ZMod 2) n).filter (fun f => a ∣ f ∧ c ∣ f+h)).card : ℝ) := by
  unfold block bracket row
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  calc
    _ = ∑ f ∈ (monics (ZMod 2) n).filter (fun f => a ∣ f ∧ c ∣ f+h), w n a*w n c := by
      rw [sum_filter]
      apply sum_congr rfl
      intro f _
      split_ifs <;> simp_all
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

end
end SuperPolyChar2.Part58
#print axioms SuperPolyChar2.Part58.mangoldt_eq_mobius_degree
#print axioms SuperPolyChar2.Part58.four_brackets
#print axioms SuperPolyChar2.Part58.VV_split
#print axioms SuperPolyChar2.Part58.block_count
