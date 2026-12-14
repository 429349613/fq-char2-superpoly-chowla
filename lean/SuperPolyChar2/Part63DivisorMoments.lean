import SuperPolyChar2.Part63DivisorSubmultiplicative
import SuperPolyChar2.Part63MovingReflection
import Mathlib.Tactic.Linarith

/-!
# All fixed moments of the number of monic divisors

Double-count the pairs (F,D), D a monic divisor of F. A split into
A=D and B=F/D plus τ(AB) ≤ τ(A)τ(B) bounds each successive moment by
the discrete convolution of the preceding one. No squarefree condition
on F and no analytic estimate on individual divisors is needed.
-/

namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Part36b1b
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK

variable (K : Type*) [Field K] [Fintype K]

private def divisorMomentPair (n : ℕ) :
    (Σ i : Fin (n+1), MonicDegK K i.val × MonicDegK K (n-i.val)) ≃
      (Σ F : MonicDegK K n, ↥(monicDivisorsK F.val)) := by
  let g : (Σ i : Fin (n+1), MonicDegK K i.val × MonicDegK K (n-i.val)) →
      (Σ F : MonicDegK K n, ↥(monicDivisorsK F.val)) := fun x => by
    let A := x.2.1
    let B := x.2.2
    have hm := A.property.1.mul B.property.1
    have hd : (A.val*B.val).natDegree = n := by
      rw [A.property.1.natDegree_mul B.property.1, A.property.2, B.property.2]
      exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp x.1.isLt)
    exact ⟨⟨A.val*B.val,hm,hd⟩,⟨A.val,(mem_monicDivisorsK hm.ne_zero).mpr
      ⟨A.property.1,dvd_mul_right _ _⟩⟩⟩
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · rintro ⟨i,A,B⟩ ⟨j,C,D⟩ he
    have hac : A.val = C.val := congrArg
      (fun x : (Σ F : MonicDegK K n, ↥(monicDivisorsK F.val)) => x.2.val) he
    have heq : A.val*B.val = C.val*D.val := congrArg
      (fun x : (Σ F : MonicDegK K n, ↥(monicDivisorsK F.val)) => x.1.val) he
    have hij : i = j := Fin.ext (A.property.2.symm.trans
      ((congrArg natDegree hac).trans C.property.2))
    subst j
    obtain rfl : A = C := Subtype.ext hac
    obtain rfl : B = D := Subtype.ext (mul_left_cancel₀ A.property.1.ne_zero heq)
    rfl
  · rintro ⟨⟨F,hF,hd⟩,⟨A,hA⟩⟩
    obtain ⟨hm,⟨B,rfl⟩⟩ := (mem_monicDivisorsK hF.ne_zero).mp hA
    have hB := Monic.of_mul_monic_left hm hF
    rw [hm.natDegree_mul hB] at hd
    refine ⟨⟨⟨A.natDegree,by omega⟩,⟨A,hm,rfl⟩,⟨B,hB,?_⟩⟩,rfl⟩
    change B.natDegree = n-A.natDegree
    omega

/-- Exact convolution identity before taking the submultiplicative
majorant. The argument w may depend on the full product and its factor. -/
theorem divisor_pair_reindex {W : Type*} [AddCommMonoid W] (n : ℕ) (w : K[X] → K[X] → W) :
    (∑ F : MonicDegK K n, ∑ A ∈ monicDivisorsK F.val, w F.val A) =
      ∑ i : Fin (n+1), ∑ A : MonicDegK K i.val, ∑ B : MonicDegK K (n-i.val),
        w (A.val*B.val) A.val := by
  have he := (divisorMomentPair K n).sum_comp
    (fun x : (Σ F : MonicDegK K n, ↥(monicDivisorsK F.val)) => w x.1.val x.2.val)
  symm
  rw [Fintype.sum_sigma, Fintype.sum_sigma] at he
  simp_rw [Fintype.sum_prod_type] at he
  refine he.trans ?_
  apply sum_congr rfl
  intro F _
  exact sum_coe_sort _ _

/-- Fixed moments are polynomial, uniformly in the finite field and
the degree. This includes the unit layer n=0 and the zeroth moment. -/
theorem divisor_moment_card_le (a n : ℕ) :
    (∑ F : MonicDegK K n, (monicDivisorsK F.val).card^a) ≤
      (n+1)^(2^a-1) * qK K^n := by
  induction a generalizing n with
  | zero =>
    simp only [pow_zero, sum_const, card_univ, card_monicDegK, smul_eq_mul, mul_one,
      Nat.sub_self, one_mul, le_refl]
  | succ a ih =>
    have hr : (∑ F : MonicDegK K n, (monicDivisorsK F.val).card^(a+1)) =
        ∑ i : Fin (n+1), ∑ A : MonicDegK K i.val, ∑ B : MonicDegK K (n-i.val),
          (monicDivisorsK (A.val*B.val)).card^a := by
      simpa only [sum_const, smul_eq_mul, pow_succ'] using
        divisor_pair_reindex K n (fun F _ => (monicDivisorsK F).card^a)
    let u := 2^a-1
    have h (i : Fin (n+1)) :
        (∑ A : MonicDegK K i.val, ∑ B : MonicDegK K (n-i.val),
          (monicDivisorsK (A.val*B.val)).card^a) ≤
            (n+1)^(u+u)*qK K^n := by
      calc
        _ ≤ (∑ A : MonicDegK K i.val, (monicDivisorsK A.val).card^a) *
            ∑ B : MonicDegK K (n-i.val), (monicDivisorsK B.val).card^a := by
              rw [sum_mul_sum]
              apply sum_le_sum
              intro A _
              apply sum_le_sum
              intro B _
              rw [← mul_pow]
              exact Nat.pow_le_pow_left (divisor_card_mul_le A.property.1 B.property.1) _
        _ ≤ ((n+1)^u * qK K^i.val) * ((n+1)^u * qK K^(n-i.val)) := by
              exact Nat.mul_le_mul ((ih i.val).trans (Nat.mul_le_mul_right _
                (Nat.pow_le_pow_left (by omega) _))) ((ih (n-i.val)).trans
                  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)))
        _ = _ := by
              rw [mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.add_sub_of_le (by omega : i.val ≤ n)]
    rw [hr]
    refine (sum_le_sum (s := univ) fun i _ => h i).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc, ← pow_succ']
    congr 2
    dsimp [u]
    have hp : 0 < (2:ℕ)^a := by positivity
    rw [pow_succ]
    omega

/-- Real normalization of the full divisor moment. -/
theorem divisor_moment_real_le (a n : ℕ) :
    (∑ F : MonicDegK K n, ((monicDivisorsK F.val).card:ℝ)^a) ≤
      ((n:ℝ)+1)^(2^a-1) * (qK K:ℝ)^n := by
  exact_mod_cast divisor_moment_card_le K a n

/-- Fixing the split degree d only decreases a nonnegative product sum.
The price for summing over all splittings is a single factor τ(F). -/
theorem divisor_product_sum_le (d a : ℕ) (w : K[X] → ℝ) (hw : ∀ F, 0 ≤ w F) :
    (∑ D : MonicDegK K d, ∑ A : MonicDegK K a, w (D.val*A.val)) ≤
      ∑ F : MonicDegK K (d+a), (monicDivisorsK F.val).card * w F.val := by
  have he := divisor_pair_reindex K (d+a) (fun F _ => w F)
  simp only [sum_const,nsmul_eq_mul] at he
  rw [he]
  let b := fun i : Fin (d+a+1) =>
    ∑ D : MonicDegK K i.val, ∑ A : MonicDegK K (d+a-i.val), w (D.val*A.val)
  let i : Fin (d+a+1) := ⟨d,by omega⟩
  have hsingle := single_le_sum (s := univ) (f := b)
    (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => hw _))) (mem_univ i)
  refine le_trans (le_of_eq ?_) hsingle
  dsimp [b,i]
  rw [show d+a-d=a by omega]

variable {K} [CharP K 2] {h : K[X]}

/-- Direct joint estimate for all d,a and every moving shift of degree
less than d+a. The prime, squarefree and coprimality masks are not needed. -/
theorem divisor_shifted_product_moment (d a c : ℕ)
    (hh : h.degree < ((d+a : ℕ) : WithBot ℕ)) :
    (∑ D : MonicDegK K d, ∑ A : MonicDegK K a,
        (((monicDivisorsK (D.val*A.val)).card:ℝ) *
          ((monicDivisorsK (D.val*A.val+h)).card:ℝ))^c) ≤
        ((↑(d+a:ℕ):ℝ)+1)^(2^((c+1)*2)-1) * (qK K:ℝ)^(d+a) := by
  let T := fun X : K[X] => ((monicDivisorsK X).card:ℝ)
  let w := fun X : K[X] => (T X*T (X+h))^c
  refine (divisor_product_sum_le K d a w (by intro F; unfold w T; positivity)).trans ?_
  have hpoint (F : MonicDegK K (d+a)) :
      2 * (T F.val * w F.val) ≤ T F.val^((c+1)*2) + T (F.val+h)^((c+1)*2) := by
    have hlt : h.degree < F.val.degree := by
      rw [degree_eq_natDegree F.property.1.ne_zero, F.property.2]
      exact hh
    have hf := (F.property.1.add_of_left hlt).ne_zero
    have hpos : 1 ≤ T (F.val+h) := by
      have hn : 0 < (monicDivisorsK (F.val+h)).card :=
        card_pos.mpr ⟨1,(mem_monicDivisorsK hf).mpr ⟨monic_one,one_dvd _⟩⟩
      unfold T
      exact_mod_cast (show 1 ≤ (monicDivisorsK (F.val+h)).card from hn)
    have ht : T F.val * w F.val ≤ T F.val^(c+1)*T (F.val+h)^(c+1) := by
      rw [← mul_pow,pow_succ]
      calc
        _ = (T F.val*T (F.val+h))^c * T F.val := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (by unfold T; positivity) hpos) (by unfold T; positivity)
    rw [pow_mul,pow_mul]
    nlinarith only [ht,sq_nonneg (T F.val^(c+1)-T (F.val+h)^(c+1))]
  have hsum := sum_le_sum (s := univ) (fun F _ => hpoint F)
  rw [← mul_sum,sum_add_distrib] at hsum
  have hshift : (∑ F : MonicDegK K (d+a), T (F.val+h)^((c+1)*2)) =
      ∑ F : MonicDegK K (d+a), T F.val^((c+1)*2) :=
    Equiv.sum_comp (monicMovingShift hh) (fun F => T F.val^((c+1)*2))
  rw [hshift, ← two_mul] at hsum
  exact (le_of_mul_le_mul_left hsum (by norm_num : (0:ℝ) < 2)).trans
    (divisor_moment_real_le K _ _)

end
end SuperPolyChar2.Part63
