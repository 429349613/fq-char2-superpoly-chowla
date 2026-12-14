import SuperPolyChar2.Part64CornerActual
import SuperPolyChar2.Part64Definitions
import SuperPolyChar2.Part63S94Ch3Ideal

/-!
# Unequal-degree gated divisor pairs

Both sides are expanded as true divisor rows on one short averaging
box. The proof of right linearity does not invoke the equal-degree
change of variables, which would be false here.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S94Ch3 SuperPolyChar2.Part63.S94Splice
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK
set_option maxHeartbeats 900000

/-- Restrict the coefficient sequence to its own degree range. -/
def clip (k : ℕ) (w : ℕ→ℝ) (i : ℕ) : ℝ := if i≤k then w i else 0

theorem clip_companion {k n : ℕ} (kn : k≤n) {w : ℕ→ℝ}
    (hw : Companion k w) : Companion n (clip k w) := by
  refine ⟨ite_eq_right (show ¬ n+1≤k by omega),fun d => ?_⟩
  rw [clip]
  split
  · have kℝ : (k:ℝ)≤n := by exact_mod_cast kn
    exact (hw.2 d).trans (by linarith only [kℝ])
  · rw [abs_zero]
    positivity

omit [CharP K 2] in
theorem clip_divisor {k n : ℕ} (kn : k≤n) (w : ℕ→ℝ) (F : K[X]) :
    movingSmoothDivisor n (clip k w) F = movingSmoothDivisor k w F := by
  unfold movingSmoothDivisor
  simp only [clip,ite_mul,zero_mul,←sum_filter]
  rw [show (range (n+1)).filter (fun i => i≤k) = range (k+1) from by
    ext i
    simp only [mem_filter,mem_range]; omega]

omit [CharP K 2] in
theorem bracket_right_linear {I : Type*} (m : ℕ) (H : K[X]) (S : Finset I) (w : I→ℝ)
    (A : K[X]→ℝ) (B : I→K[X]→ℝ) :
    movingGatedBracket m H A (fun F => ∑ i∈S,w i*B i F) =
      ∑ i∈S,w i*movingGatedBracket m H A (B i) := by
  unfold movingGatedBracket
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro F _
  by_cases hf : IsCoprime H F.val
  · simp only [hf,ite_true]
    exact sum_congr rfl (fun i _ => by ring)
  · simp only [hf,ite_false,mul_zero,sum_const_zero]

omit [CharP K 2] in
/-- Use a common finite box and clipped coefficients for independent
left and right ranges. -/
theorem unequal_row_expansion (n : ℕ) (H : K[X]) (w v : ℕ→ℝ) :
    movingGatedBracket (n-1) H (movingSmoothDivisor n w) (movingSmoothDivisor n v) =
      ∑ p∈fullBox n,w p.1*v p.2*rowCell (n-1) H p.1 p.2 := by
  unfold movingSmoothDivisor fullBox rowCell
  rw [movingGatedBracket_linear_left,sum_product]
  apply sum_congr rfl
  intro i _
  rw [bracket_right_linear]
  simp only [mul_sum,mul_assoc]

def PairSupport (n : ℕ) (w v : ℕ→ℝ) : Prop :=
  ∀ i j : ℕ, i≤n → j≤n → w i≠0 → v j≠0 →
    i+j+n/2500 ≤ n-1 ∨
      (499*n ≤ 1000*i ∧ 1000*i ≤ 501*n ∧ 499*n ≤ 1000*j ∧ 1000*j ≤ 501*n)

theorem corner_to_mul {n d : ℕ} (hn : 0<n) (hc : InCorner n d) :
    499*n ≤ 1000*d ∧ 1000*d ≤ 501*n := by
  have nr : 0<(n:ℝ) := by exact_mod_cast hn
  have L := (le_div_iff₀ nr).mp hc.1
  have U := (div_le_iff₀ nr).mp hc.2
  constructor
  · exact_mod_cast (show (499:ℝ)*n≤1000*d by linarith only [L])
  · exact_mod_cast (show (1000:ℝ)*d≤501*n by linarith only [U])

theorem unequal_error_exp (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ H : K[X], H.Monic → H.natDegree=n → ∀ w v : ℕ→ℝ,
      Companion n w → Companion n v → PairSupport n w v →
      |movingGatedBracket (n-1) H (movingSmoothDivisor n w) (movingSmoothDivisor n v) /
          (qK K:ℝ)^(n-1)-idealWeighted n H w v| ≤ C*(n:ℝ)^4*(qK K:ℝ)^(-(7/20000:ℝ)*n) := by
  obtain ⟨C,c0,T⟩ := unequal_cell_uniform K
  refine ⟨C,c0,?_⟩
  filter_upwards [T,eventually_ge_atTop 1] with n TN N
  intro H hm hd w v hw hv supp
  let R := C*(qK K:ℝ)^(-(7/20000:ℝ)*n)
  let B := ((n:ℝ)/2)^2*R
  have B0 : 0≤B := by unfold B R; positivity
  let A := fullBox n
  have e : movingGatedBracket (n-1) H (movingSmoothDivisor n w) (movingSmoothDivisor n v) /
          (qK K:ℝ)^(n-1)-idealWeighted n H w v =
          ∑ p∈A, w p.1*v p.2*errorCell (n-1) H p.1 p.2 := by
    rw [unequal_row_expansion,sum_div,idealWeighted,←sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    unfold errorCell
    ring
  rw [e]
  have cardR : (A.card:ℝ)≤(2*n:ℝ)^2 := by
    have a : A.card=(n+1)^2 := by simp [A,fullBox,pow_two]
    exact_mod_cast (a.trans_le (Nat.pow_le_pow_left (by omega) 2) : A.card≤(2*n)^2)
  calc
    _ ≤ ∑ p∈A, |w p.1*v p.2*errorCell (n-1) H p.1 p.2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p∈A, B := by
      apply sum_le_sum
      intro p hp
      by_cases wi : w p.1=0
      · simpa only [wi,zero_mul,abs_zero] using B0
      by_cases vj : v p.2=0
      · simpa only [vj,mul_zero,zero_mul,abs_zero] using B0
      obtain ⟨I,J⟩ := mem_product.mp hp
      have Z := TN H hm hd p.1 p.2
        (supp p.1 p.2 (Nat.lt_succ_iff.mp (mem_range.mp I)) (Nat.lt_succ_iff.mp (mem_range.mp J)) wi vj)
      unfold B R
      rw [abs_mul,abs_mul,pow_two]
      exact mul_le_mul (mul_le_mul (hw.2 _) (hv.2 _) (abs_nonneg _) (by positivity)) Z
        (abs_nonneg _) (by positivity)
    _ ≤ (2*n:ℝ)^2*B := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right cardR B0
    _ = _ := by unfold B R; ring

private theorem pow_exp_zero {b : ℝ} (b₀ : 0<b) (r : ℕ) (C : ℝ) :
    Tendsto (fun n : ℕ => C*(n:ℝ)^r*Real.exp (-b*n)) atTop (𝓝 0) := by
  have L := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r:ℝ) b b₀).comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_apply,Real.rpow_natCast,mul_assoc,mul_zero] using L.const_mul C

theorem unequal_error_small (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (ε : ℝ) (e₀ : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ H : K[X], H.Monic → H.natDegree=n → ∀ w v : ℕ→ℝ,
      Companion n w → Companion n v → PairSupport n w v →
      |movingGatedBracket (n-1) H (movingSmoothDivisor n w) (movingSmoothDivisor n v) /
          (qK K:ℝ)^(n-1)-idealWeighted n H w v| < ε := by
  obtain ⟨C,_,HF⟩ := unequal_error_exp K
  let b := (7/20000:ℝ)*Real.log (qK K)
  have q₁ : 1<(qK K:ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  have b₀ : 0<b := mul_pos (by norm_num) (Real.log_pos q₁)
  filter_upwards [HF,(pow_exp_zero b₀ 4 C).eventually (gt_mem_nhds e₀)] with n hn he
  intro H hm hd w v hw hv hS
  apply lt_of_le_of_lt (hn H hm hd w v hw hv hS)
  rw [Real.rpow_def_of_pos (qK_cast_pos (K:=K)),
    show Real.log (qK K)*(-(7/20000:ℝ)*n) = -b*n by unfold b; ring]
  exact he

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.clip_companion
#print axioms SuperPolyChar2.Part64.clip_divisor
#print axioms SuperPolyChar2.Part64.bracket_right_linear
#print axioms SuperPolyChar2.Part64.unequal_row_expansion
#print axioms SuperPolyChar2.Part64.corner_to_mul
#print axioms SuperPolyChar2.Part64.unequal_error_exp
#print axioms SuperPolyChar2.Part64.unequal_error_small