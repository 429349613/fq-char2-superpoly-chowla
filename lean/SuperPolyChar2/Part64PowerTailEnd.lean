import SuperPolyChar2.Part64PowerTail

namespace SuperPolyChar2.Part64

open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46f Part63.MovingPrimePower
open scoped Classical Topology

noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private theorem reflect_filter_sum {n : ℕ} (hn : 0 < n) {H : K[X]}
    (hm : H.Monic) (hd : H.natDegree = n) (f : K[X] → ℝ) :
    (∑ Q ∈ monics K (n-1), f (Q+H)) =
      ∑ G ∈ (monics K n).filter (fun G => G+H ∈ monics K (n-1)), f G := by
  have inv (Q : K[X]) : Q+H+H = Q := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  refine sum_bij' (fun Q _ => Q+H) (fun G _ => G+H) ?_ ?_
    (fun Q _ => inv Q) (fun G _ => inv G) (fun _ _ => rfl)
  · intro Q hQ
    exact Finset.mem_filter.mpr ⟨short_add_mem hn hm hd hQ, by rwa [inv]⟩
  · intro G hG
    exact (Finset.mem_filter.mp hG).2

theorem reverse_gap {n : ℕ} (hn : 1 < n) {H : K[X]} (ha : Admissible n H) :
    |(∑ Q ∈ monics K (n-1), if IsCoprime H Q then
      primeMass (n-1) Q * Lambda (Q+H) else 0) -
      ∑ Q ∈ monics K (n-1), if IsCoprime H Q then
        primeMass (n-1) Q * primeMass n (Q+H) else 0| ≤
      (((n-1:ℕ):ℝ) * (n:ℝ)) * (Real.sqrt (qK K)) ^ n := by
  let w : K[X] → ℝ := fun G =>
    if G + H ∈ monics K (n-1) ∧ IsCoprime H (G+H) then primeMass (n-1) (G+H) else 0
  have hnp : (0:ℝ) < ((n-1:ℕ):ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hw (G : K[X]) : |w G| ≤ ((n-1:ℕ):ℝ) := by
    unfold w primeMass
    split
    · split <;> simp
    · simp
  have inv (P : K[X]) : P+H+H=P := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have eq (A : K[X] → ℝ) :
      (∑ G ∈ monics K n, A G * w G) =
        ∑ Q ∈ monics K (n-1), if IsCoprime H Q then primeMass (n-1) Q * A (Q+H) else 0 := by
    let f : K[X] → ℝ := fun G => if IsCoprime H (G+H) then primeMass (n-1) (G+H) * A G else 0
    calc
      _ = ∑ G ∈ (monics K n).filter (fun G => G+H ∈ monics K (n-1)), f G := by
        rw [sum_filter]
        apply sum_congr rfl
        intro G _
        by_cases hm : G+H ∈ monics K (n-1) <;>
          by_cases hj : IsCoprime H (G+H) <;> simp [w, f, hm, hj, mul_comm]
      _ = ∑ Q ∈ monics K (n-1), f (Q+H) := (reflect_filter_sum (by omega) ha.1 ha.2.1 f).symm
      _ = _ := by
        apply sum_congr rfl
        intro Q _
        simp only [f, inv]
  have h := weighted_power_row (r := n) (by omega) hnp w hw
  rw [eq, eq, ← mul_assoc] at h
  exact h

theorem mixed_power_error {n : ℕ} (hn : 1 < n) {H : K[X]} (ha : Admissible n H) :
    |mixedMangoldt n H - (n : ℝ) * ((n-1:ℕ):ℝ) * Part64.count n H| ≤
      2 * ((n : ℝ)^2 * (Real.sqrt (qK K))^n) := by
  have F := forward_gap hn ha
  have R := reverse_gap hn ha
  rw [primeMass_sum_eq_count (by omega) ha.1 ha.2.1] at R
  have scale1 : (1:ℝ) ≤ Real.sqrt (qK K) := Real.one_le_sqrt.mpr
    (by linarith [qK_cast_ge_two (K:=K)])
  have hd : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast (Nat.sub_le n 1)
  have hp := pow_le_pow_right₀ scale1 (Nat.sub_le n 1)
  apply (abs_sub_le _ _ _).trans ((add_le_add F R).trans ?_)
  rw [pow_two, two_mul]
  simp only [mul_assoc]
  gcongr

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.reverse_gap
#print axioms SuperPolyChar2.Part64.mixed_power_error

