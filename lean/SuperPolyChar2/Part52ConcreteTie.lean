import SuperPolyChar2.Part52ConcreteDivisors
import SuperPolyChar2.Part52WeightedFractionalError
import SuperPolyChar2.Part52DyadicSigned

/-! # Direct size and tie bounds for the concrete output weight -/
namespace SuperPolyChar2.Part52ConcreteTie
open Polynomial Finset Filter Char2Chowla.Part27a1
open Part49a Part49c Part52ConcreteDivisors Part52WeightedTypeIExpansion
open Part52DyadicCoefficients Part52DyadicBrackets Part52RealFractionalSieve
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

theorem card_moduli_le (S : Finset K[X]) (R : ℕ)
    (hS : ∀ M∈S,M.Monic ∧ M.natDegree≤R) :
    S.card≤(R+1)*(qK K)^R := by
  let f (P : S) : Σ d : Fin (R+1), MonicDegK K d.val :=
    ⟨⟨P.val.natDegree,Nat.lt_succ_of_le (hS P.val P.property).2⟩,
      ⟨P.val,(hS P.val P.property).1,rfl⟩⟩
  have H := Fintype.card_le_of_injective f
    (fun P Q e => Subtype.ext (congrArg (fun x : Σ d : Fin (R+1), MonicDegK K d.val => x.2.val) e))
  rw [Fintype.card_coe,Fintype.card_sigma] at H
  apply H.trans
  simp_rw [card_monicDegK]
  calc
    _ ≤ ∑ _i : Fin (R+1), (qK K)^R := by
      exact sum_le_sum (fun i _ => Nat.pow_le_pow_right (Fintype.card_pos (α:=K)) (Nat.le_of_lt_succ i.isLt))
    _ = _ := by simp

theorem out_pointwise (h : K[X]) {z d R : ℕ} (sup : 4*(d+2)*z≤R) (G : K[X]) :
    |actual h z (deep d) G|≤((R:ℝ)+1)*(qK K:ℝ)^R := by
  let S := outModuli h z d
  have c := card_moduli_le S R (fun M hM =>
    ⟨(out_data h z d M hM).1,(out_data h z d M hM).2.2.1.trans sup⟩)
  rw [out_expansion]
  unfold divisorWeight
  calc
    _ ≤ ∑ M∈S, |if M∣G then coeffOf (coeff h z (deep d)) M else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _M∈S,(1:ℝ) := by
      apply sum_le_sum
      intro M hm
      split_ifs
      · exact (out_data h z d M hm).2.2.2
      · norm_num
    _ ≤ _ := by simpa only [sum_const,nsmul_eq_mul,mul_one] using
        (by exact_mod_cast c : (S.card:ℝ)≤((R:ℝ)+1)*(qK K:ℝ)^R)

variable [CharP K 2]
set_option maxHeartbeats 1000000 in
theorem actual_tie (f : K[X]→ℝ) (hf : ∀ P, |f P|≤1) (h : K[X])
    (z d R u b y : ℕ→ℕ)
    (schedule : ∀ᶠ n in atTop, 4*(d n+2)*z n≤R n ∧ R n≤n ∧
      R n+bvMargin (qK K) n≤u n+1 ∧ u n+1≤b n ∧ 0<b n ∧ b n+y n≤n) :
    let w n (F : K[X]) := f (F+h)*actual h (z n) (deep (d n)) (F+h)
    ∀ᶠ n in atTop, |sieveRow (w n) n (b n) (y n) -
       (roughRow (w n) n (u n+1)-markedRow (w n) n (u n+1) (b n) (y n)-
        ∑ j∈Ico (u n+1) (b n),weightedPrimeSum (w n) n j+
        markedShort (w n) n (u n+1) (b n) (y n))|≤(qK K:ℝ)^n/(n:ℝ)^7 := by
  dsimp only
  exact Part52WeightedFractionalError.weighted_fractional_fast
    (fun n F => f (F+h)*actual h (z n) (deep (d n)) (F+h))
    R (fun n => u n+1) b y (schedule.mono fun _ H => H.2)
    (schedule.mono fun _ H F => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (out_pointwise h H.1 _))

end SuperPolyChar2.Part52ConcreteTie
#print axioms SuperPolyChar2.Part52ConcreteTie.actual_tie

