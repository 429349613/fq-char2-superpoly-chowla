import SuperPolyChar2.Part61Split
import SuperPolyChar2.Part61Divisors
import SuperPolyChar2.Part61Sieve

/-!
# Large square divisors on a full coefficient box

Writing u = a² + X b² makes the derivative of M (V + M u) independent
of a. Only one value of b can make this polynomial vanish. On every other
fiber, its monic divisors control the exceptional values of a.
-/

namespace SuperPolyChar2.Part61

open Polynomial Finset Filter Part36b1b
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
noncomputable section

attribute [local instance] fintypeDegreeLTK

variable {K : Type*} [Field K]

private def oddDerivative (M V b : K[X]) : K[X] :=
  derivative (M * V) + M^2 * b^2

private theorem oddDerivative_degree {M V : K[X]} {n l : ℕ}
    (hM : M.natDegree ≤ n) (hV : V.natDegree ≤ 2*n)
    (hl : l ≤ n) (b : degreeLT K l) :
    (oddDerivative M V b.val).natDegree ≤ 5*n := by
  have hb : b.val.natDegree ≤ l := by
    by_cases h : b.val = 0
    · simp [h]
    · have hd := mem_degreeLT.mp b.property
      rw [degree_eq_natDegree h] at hd
      exact (WithBot.coe_lt_coe.mp hd).le
  unfold oddDerivative
  apply (natDegree_add_le ..).trans
  refine max_le ((natDegree_derivative_le _).trans ?_) (natDegree_mul_le.trans ?_)
  · have := natDegree_mul_le (p := M) (q := V)
    omega
  · rw [natDegree_pow, natDegree_pow]
    omega

variable [CharP K 2]

private theorem oddDerivative_eq (M V b a : K[X]) :
    derivative (M * (V + M * (X * b^2) + M * a^2)) = oddDerivative M V b := by
  have ds (F : K[X]) : derivative (F^2) = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero K 2, C_0, zero_mul, zero_mul]
  have odd : derivative (X * (M * b)^2) = M^2 * b^2 := by
    rw [derivative_mul, derivative_X, ds, one_mul, mul_zero, add_zero, mul_pow]
  unfold oddDerivative
  rw [show M * (V + M * (X * b^2) + M * a^2) =
        M * V + X * (M * b)^2 + (M * a)^2 by ring,
    derivative_add, ds, add_zero, derivative_add, odd]

private theorem oddDerivative_injective {M : K[X]} (hM : M ≠ 0) (V : K[X]) :
    Function.Injective (oddDerivative M V) := by
  intro b c he
  unfold oddDerivative at he
  have hi : Function.Injective (fun F : K[X] => F^2) := frobenius_inj K[X] 2
  exact hi (mul_left_cancel₀ (pow_ne_zero 2 hM) (add_left_cancel he))

variable [Fintype K]

private theorem sum_odd_fibers {A B : ℕ} {M V : K[X]} (hM : M ≠ 0)
    (S : degreeLT K B → Finset (degreeLT K A)) {C : ℝ} (hC : 0 ≤ C)
    (good : ∀ b : degreeLT K B, oddDerivative M V b.val ≠ 0 → ((S b).card : ℝ) ≤ C) :
    (∑ b : degreeLT K B, ((S b).card : ℝ)) ≤
      (qK K : ℝ)^A + (qK K : ℝ)^B * C := by
  let E := (univ : Finset (degreeLT K B)).filter fun b => oddDerivative M V b.val = 0
  have he : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro b hb c hc
    exact Subtype.ext (oddDerivative_injective hM V
      ((mem_filter.mp hb).2.trans (mem_filter.mp hc).2.symm))
  have point (b : degreeLT K B) (_ : b ∈ univ) :
      ((S b).card : ℝ) ≤ (if oddDerivative M V b.val = 0 then (qK K : ℝ)^A else 0) + C := by
    split_ifs with hz
    · have hs := card_le_univ (S b)
      rw [card_degreeLTK] at hs
      exact (show ((S b).card : ℝ) ≤ (qK K : ℝ)^A by exact_mod_cast hs).trans
        (le_add_of_nonneg_right hC)
    · rw [zero_add]
      exact good b hz
  apply (sum_le_sum point).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, card_univ, card_degreeLTK, Nat.cast_pow]
  exact add_le_add (mul_le_of_le_one_left (by positivity) (by exact_mod_cast he)) le_rfl

/-- A count on the whole box, uniform in its length and both polynomials.
The cutoff is a strict integer threshold even at multiples of 60000. -/
theorem large_u_card (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ 6*N → N ≤ n →
      ∀ M V : K[X], M ≠ 0 → M.natDegree ≤ n → V.natDegree ≤ 2*n →
        (((univ : Finset (degreeLT K N)).filter
          (fun u => LargeSquare (n/60000+1) M (V + M * u.val))).card : ℝ) ≤
        2 * (qK K : ℝ)^N * ((qK K : ℝ)^(-(1:ℝ)/80000))^n := by
  filter_upwards [tau_small K, eventually_ge_atTop (20000 : ℕ)] with n hτ hn
  intro N hN hN' M V hM hm hv
  let k := n/60000+1
  let A := (N+1)/2
  let B := N/2
  let P (b : degreeLT K B) := V + M * (X * b.val^2)
  let S (b : degreeLT K B) := (univ : Finset (degreeLT K A)).filter
    (fun a => LargeSquare k M (P b + M * a.val^2))
  let f (u : K[X]) : ℝ := if LargeSquare k M (V + M * u) then 1 else 0
  have splitCount :
      (((univ : Finset (degreeLT K N)).filter
        (fun u => LargeSquare k M (V + M * u.val))).card : ℝ) =
        ∑ b : degreeLT K B, ((S b).card : ℝ) := by
    calc
      _ = ∑ u : degreeLT K N, f u.val := by
        unfold f
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      _ = _ := by
        rw [box_square_split]
        apply sum_congr rfl
        intro b _
        unfold S f P
        simp only [add_comm (_ ^ 2 : K[X]) (X * b.val^2), mul_add, ← add_assoc]
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hq : (1 : ℝ) < qK K := by exact_mod_cast (Fintype.one_lt_card (α := K))
  have hka : k ≤ A := by unfold k A; omega
  rw [splitCount]
  apply le_trans _ (box_square_budget hq hn hN)
  apply sum_odd_fibers (M := M) (V := V) hM S (by positivity)
  intro b hJ
  have bound := square_fiber_card hka M (P b) (oddDerivative M V b.val) hJ
    (fun a => oddDerivative_eq M V b.val a.val)
  have deg := oddDerivative_degree hm hv (show B ≤ n by unfold B; omega) b
  calc
    ((S b).card : ℝ) ≤ ((monicDivisorsK (oddDerivative M V b.val)).card : ℝ) *
        (qK K : ℝ)^(A-k) := by exact_mod_cast bound
    _ ≤ _ := mul_le_mul_of_nonneg_right (hτ _ hJ deg) (by positivity)

end
end SuperPolyChar2.Part61
