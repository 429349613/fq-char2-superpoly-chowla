import SuperPolyChar2.Part39aWitnessVariance
import Char2Chowla.Part27a1FrobSplitAndMobiusFq
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Exactly one top coefficient is fixed at a time. Averaging the
normalized sub-box estimates over its q values loses no factor. -/
namespace SuperPolyChar2.Part64

open Polynomial Finset
open Char2Chowla.Part27a1
open SuperPolyChar2.Part39a
open scoped Classical BigOperators

noncomputable section
variable {K : Type*} [Field K]
attribute [local instance] fintypeDegreeLTK

def goldbachLowTopEquiv (ℓ : ℕ) : K×degreeLT K ℓ ≃ degreeLT K (ℓ+1) where
  toFun p := ⟨C p.1*X^ℓ+p.2.val, Polynomial.mem_degreeLT.mpr (by
    have ht : (C p.1*X^ℓ : K[X]).degree < ((ℓ+1:ℕ):WithBot ℕ) :=
      (degree_C_mul_X_pow_le ℓ p.1).trans_lt (by exact_mod_cast Nat.lt_succ_self ℓ)
    have hd : p.2.val.degree < ((ℓ+1:ℕ):WithBot ℕ) :=
      (Polynomial.mem_degreeLT.mp p.2.2).trans_le (by exact_mod_cast Nat.le_succ ℓ)
    exact (degree_add_le ..).trans_lt (max_lt ht hd))⟩
  invFun F := ⟨F.val.coeff ℓ,⟨F.val-C (F.val.coeff ℓ)*X^ℓ, Polynomial.mem_degreeLT.mpr (by
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    by_cases he : j=ℓ
    · subst j
      simp
    have hf := (degree_lt_iff_coeff_zero _ _).mp (Polynomial.mem_degreeLT.mp F.2) j (by omega)
    simp [hf,he])⟩⟩
  left_inv := by
    rintro ⟨t,x⟩
    have hx := (degree_lt_iff_coeff_zero _ _).mp (Polynomial.mem_degreeLT.mp x.2) ℓ le_rfl
    have hc : (C t*X^ℓ+x.val).coeff ℓ=t := by simp [hx]
    apply Prod.ext
    · exact hc
    · apply Subtype.ext
      change C t*X^ℓ+x.val-C ((C t*X^ℓ+x.val).coeff ℓ)*X^ℓ=x.val
      rw [hc]
      ring
  right_inv := by
    intro F
    apply Subtype.ext
    change C (F.val.coeff ℓ)*X^ℓ+(F.val-C (F.val.coeff ℓ)*X^ℓ)=F.val
    ring

variable [Fintype K]

theorem goldbachLow_wAvg_eq_expect {ℓ : ℕ} (f : degreeLT K ℓ → ℝ) :
    wAvg f = 𝔼 x, f x := by
  rw [wAvg,expect_eq_sum_div_card,card_univ]

set_option maxHeartbeats 550000 in
theorem goldbachLow_top_average {ℓ : ℕ} (f : K[X] → ℝ) {B : ℝ}
    (hB : ∀ t : K, |wAvg (fun x : degreeLT K ℓ => f (C t*X^ℓ+x.val))|≤B) :
    |wAvg (fun x : degreeLT K (ℓ+1) => f x.val)|≤B := by
  have hEq : (𝔼 x : degreeLT K (ℓ+1), f x.val) =
      𝔼 t : K, 𝔼 y : degreeLT K ℓ, f (C t*X^ℓ+y.val) := by
    calc
      _ = 𝔼 p : K×degreeLT K ℓ, f (C p.1*X^ℓ+p.2.val) := by
        symm
        exact Fintype.expect_equiv (goldbachLowTopEquiv ℓ) _ _ (fun _ => rfl)
      _ = _ := by rw [← univ_product_univ,expect_product]
  rw [goldbachLow_wAvg_eq_expect,hEq]
  refine (abs_expect_le _ _).trans ?_
  rw [←expect_const (s := (univ:Finset K)) ⟨0,mem_univ _⟩ B]
  apply expect_le_expect
  intro t _
  rw [←goldbachLow_wAvg_eq_expect]
  exact hB t

end
end SuperPolyChar2.Part64
