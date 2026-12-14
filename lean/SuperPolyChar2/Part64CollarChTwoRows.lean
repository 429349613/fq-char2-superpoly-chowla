import SuperPolyChar2.Part64CollarSplice
import SuperPolyChar2.Part64HayesTraceCh2

/-!
# The two different-degree Mangoldt columns

These columns use exactly the same finite Euler ideal. The actual AP
inputs are distinguished: the long argument in column 1 lies in the
depth-one trace interval, while column 2 is in the full monic box.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open SuperPolyChar2.Part47e SuperPolyChar2.Part46f SuperPolyChar2.Part46h1 SuperPolyChar2.Part63
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK
set_option maxHeartbeats 1300000

def ColumnRow (left : Bool) (n : ℕ) (h D : K[X]) : ℝ :=
  if left then movingGatedBracket (n-1) h (fun F=>if D∣F then 1 else 0) movingLambda
  else movingGatedBracket (n-1) h movingLambda (fun F=>if D∣F then 1 else 0)

def Column (left : Bool) (n : ℕ) (h : K[X]) (w : ℕ→ℝ) : ℝ :=
  if left then movingGatedBracket (n-1) h (movingSmoothDivisor (n-1) w) movingLambda
  else movingGatedBracket (n-1) h movingLambda (movingSmoothDivisor n w)

def divisorSide (left : Bool) (n : ℕ) : ℕ := if left then n-1 else n

omit [CharP K 2] in
theorem column_rows (left : Bool) (n : ℕ) (h : K[X]) (w : ℕ→ℝ) :
    Column left n h w = ∑ d∈range (divisorSide left n+1),w d *
      ∑ D∈monics K d,(muK D:ℝ)*ColumnRow left n h D := by
  cases left
  · simp only [Column,ColumnRow,divisorSide,Bool.false_eq_true,ite_false]
    unfold movingSmoothDivisor
    rw [bracket_right_linear]
    apply sum_congr rfl
    intro d _
    congr 1
    rw [show movingMuRow d = fun F : K[X] =>
      ∑ D∈monics K d,(muK D:ℝ)*(if D∣F then 1 else 0) from by
        funext F
        unfold movingMuRow
        exact sum_congr rfl (fun D _=>by by_cases e:D∣F <;> simp [e])]
    exact bracket_right_linear (n-1) h _ _ _ _
  · simp only [Column,ColumnRow,divisorSide,ite_true]
    unfold movingSmoothDivisor
    rw [movingGatedBracket_linear_left]
    apply sum_congr rfl
    intro d _
    congr 1
    rw [show movingMuRow d = fun F : K[X] =>
      ∑ D∈monics K d,(muK D:ℝ)*(if D∣F then 1 else 0) from by
        funext F
        unfold movingMuRow
        exact sum_congr rfl (fun D _=>by by_cases e:D∣F <;> simp [e])]
    exact movingGatedBracket_linear_left (n-1) h _ _ _ _

theorem short_column_bound {n : ℕ} {h D : K[X]} (hn : 3≤ n) (hh : h≠0) (hd : h.natDegree=n)
    (dm : D.Monic) (dr : 2*D.natDegree≤ n-1) :
    let q : ℝ := qK K
    |ColumnRow false n h D - (if IsCoprime D h then q^(n-1)/(residueUnitCount D:ℝ) else 0)| ≤
      (3*(D.natDegree:ℝ)+2)*(Real.sqrt q)^n+n := by
  let q : ℝ := qK K
  simp only [ColumnRow, Bool.false_eq_true, ite_false]
  rw [ch2_single_row]
  by_cases c : IsCoprime D h
  · simp only [c,ite_true]
    have A := ch2_gated_AP_bound hh dm c (show 0<n-1 by omega) dr
    rw [hd] at A
    apply A.trans
    have e : 1 ≤ Real.sqrt q := by
      apply Real.one_le_sqrt.mpr
      unfold q
      linarith [qK_cast_ge_two (K:=K)]
    gcongr
    omega
  · simp only [c,ite_false,sub_self,abs_zero]
    positivity

theorem long_column_to_trace {n : ℕ} (hn : 0<n) {h D : K[X]} (hm : h.Monic) (hd : h.natDegree=n) :
    ColumnRow true n h D =
      ∑ G∈traceStratum K n (coeffTrace h-1), if IsCoprime h G ∧ D∣G+h then movingLambda G else 0 := by
  unfold ColumnRow
  simp only [ite_true, movingGatedBracket]
  rw [←trace_reflect_add_sum hn hm hd]
  unfold monics
  rw [sum_image Subtype.val_injective.injOn]
  apply sum_congr rfl
  intro F _
  rw [show F.val+h+h=F.val by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero],
    equal_coprime_reflection]
  by_cases Fh : IsCoprime h F.val <;> by_cases FD : D∣ F.val <;> simp [Fh,FD]

/-- The AP estimate on the genuine long trace interval, already with its
gate. No error assumption is made about the short ordinary column. -/
def LongColumnAP (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ {n : ℕ} {H D : K[X]}, 3≤ n → H.Monic → H.natDegree=n →
    D.Monic → 2*D.natDegree≤ n-1 →
    |ColumnRow true n H D -
      (if IsCoprime D H then (qK K:ℝ)^(n-1)/(residueUnitCount D:ℝ) else 0)| ≤
        C*((3*(D.natDegree:ℝ)+2)*(Real.sqrt (qK K))^n+n)

theorem uniform_column_row (L : LongColumnAP K) :
    ∃ C : ℝ, 0<C ∧ ∀ (left : Bool) {n : ℕ} {H D : K[X]},
      3≤ n → H.Monic → H.natDegree=n → D.Monic → 2*D.natDegree≤ n-1 →
      |ColumnRow left n H D -
        (if IsCoprime D H then (qK K:ℝ)^(n-1)/(residueUnitCount D:ℝ) else 0)| ≤
          C*((3*(D.natDegree:ℝ)+2)*(Real.sqrt (qK K))^n+n) := by
  obtain ⟨C,c₀,A⟩ := L
  refine ⟨max C 1,lt_of_lt_of_le c₀ (le_max_left ..),?_⟩
  intro side n H D n₀ Hm Hd Dm Dd
  cases side
  · exact (short_column_bound n₀ Hm.ne_zero Hd Dm Dd).trans
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (le_max_right C (1:ℝ)) (by positivity :
          0≤(3*(D.natDegree:ℝ)+2)*(Real.sqrt (qK K))^n+n))
  · exact (A n₀ Hm Hd Dm Dd).trans
      (mul_le_mul_of_nonneg_right (le_max_left C (1:ℝ)) (by positivity))

theorem gate_long_column_AP (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    LongColumnAP K := by
  refine ⟨1,by norm_num,?_⟩
  intro n H D hn hm hd dm _
  rw [one_mul]
  have e : ColumnRow true n H D =
      ∑ F∈monics K (n-1), if IsCoprime H F ∧ D∣F then
        (Part53AdditiveVaughanArithmetic.mangoldt (F+H):ℝ) else 0 := by
    unfold ColumnRow movingGatedBracket monics
    rw [sum_image Subtype.val_injective.injOn]
    simp only [ite_true]
    apply sum_congr rfl
    intro F _
    by_cases hc : IsCoprime H F.val <;> by_cases hd' : D∣F.val <;>
      simp [hc,hd',movingLambda]
  rw [e]
  by_cases c : IsCoprime D H
  · rw [ite_eq_left c]
    have A := trace_ch2_reflected_AP (show 0 < n by omega) hm hd dm c
    rw [hd] at A
    exact A.trans (add_le_add (mul_le_mul_of_nonneg_right
      (show (D.natDegree:ℝ) ≤ 3*(D.natDegree:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) D.natDegree])
      (pow_nonneg (Real.sqrt_nonneg (qK K:ℝ)) n)) le_rfl)
  · rw [ite_eq_right c,trace_ch2_reflected_nonunit c, sub_self, abs_zero]
    positivity

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.column_rows
#print axioms SuperPolyChar2.Part64.short_column_bound
#print axioms SuperPolyChar2.Part64.long_column_to_trace
#print axioms SuperPolyChar2.Part64.uniform_column_row
#print axioms SuperPolyChar2.Part64.gate_long_column_AP