import SuperPolyChar2.Part61Branches

/-! # Summing the two marked-divisor ranges with a common error scale -/

namespace SuperPolyChar2.Part61

open Polynomial Finset Filter Part46f Part59 Part60 Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- The remaining layer after the exterior-power switch, on the original degrees. -/
structure JointRange (n j d : ℕ) : Prop where
  size : 20000 ≤ n
  left : 17*n/25 < j
  left_le : j ≤ n
  right : 17*n/25 < d
  right_le : d ≤ n

theorem JointRange.length {n j d : ℕ} (h : JointRange n j d) :
    9*n < 25*(j+d-n) ∧ j+d-n ≤ n ∧ 3 ≤ j+d-n ∧
      (n-d)+(n-j)+(j+d-n) = n := by
  rcases h with ⟨_, _, _, _, _⟩
  omega

/-- The factor from the complementary-divisor ranges is polynomial in n. -/
theorem graph_long_of_blocks {h : K[X]} (hm : h.Monic) (hs : Squarefree h)
    (hd : h.natDegree = 2) (hq : 4096 ≤ qK K) (hp : HookProgressions h)
    (deep : ∀ᶠ n : ℕ in atTop, ∀ j d : ℕ, JointRange n j d →
      |markedBlock h n j d| ≤ (7+(qK K:ℝ))*((n:ℝ)+1)^2*(qK K:ℝ)^n *
        ((qK K:ℝ)^(-(1:ℝ)/80000))^n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      |graphLong h n / (qK K:ℝ)^n| ≤
        A * ((n:ℝ)^6 * ((qK K:ℝ)^(-(1:ℝ)/80000))^n) := by
  obtain ⟨A,hA,HA⟩ := graph_cross hm hs hd hq hp
  let q := (qK K:ℝ)
  let B := A+4*(7+q)
  have hpq : 0 < q := by unfold q; exact_mod_cast (show 0 < qK K by omega)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  filter_upwards [HA, deep, eventually_ge_atTop (20000:ℕ)] with n ha hb hn
  let R := (q^(-(1:ℝ)/80000))^n
  have hR : 0 ≤ R := by unfold R; positivity
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hbound (j d : ℕ) (hjl : 17*n/25 < j) (hju : j ≤ n) (hdl : 1 ≤ d)
      (hdu : d ≤ n) : |markedBlock h n j d| ≤ B*(n:ℝ)^2*q^n*R := by
    rcases le_or_gt d (17*n/25) with small | large
    · refine (ha j d hjl hju hdl small).trans ?_
      have hAB : A ≤ B := by unfold B; linarith
      have hAn := hAB.trans (le_mul_of_one_le_right hB (one_le_pow₀ hn1 (n:=2)))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAn
        (pow_nonneg hpq.le n)) hR
    · refine (hb j d ⟨hn,hjl,hju,large,hdu⟩).trans ?_
      have step : (7+q)*((n:ℝ)+1)^2 ≤ B*(n:ℝ)^2 := by
        calc
          _ ≤ (7+q)*(2*(n:ℝ))^2 := by gcongr; linarith
          _ = 4*(7+q)*(n:ℝ)^2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold B; linarith) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right step
        (pow_nonneg hpq.le n)) hR
  let V := (n:ℝ)^2 * (B*(n:ℝ)^2*q^n*R)
  have hV : 0 ≤ V := by unfold V; positivity
  rw [abs_div, abs_of_pos (pow_pos hpq n), div_le_iff₀ (pow_pos hpq n)]
  unfold graphLong
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _j ∈ Ioc (17*n/25) n, ∑ _d ∈ Icc 1 n, V := by
      apply sum_le_sum
      intro j hj
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro d hD
      obtain ⟨hjl,hju⟩ := mem_Ioc.mp hj
      obtain ⟨hdl,hdu⟩ := mem_Icc.mp hD
      have hmul : (j:ℝ)*d ≤ (n:ℝ)^2 := by rw [sq]; gcongr
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)*d)]
      exact mul_le_mul hmul (hbound j d hjl hju hdl hdu) (abs_nonneg _) (sq_nonneg _)
    _ ≤ (n:ℝ)*((n:ℝ)*V) := by
      rw [sum_const, sum_const, Nat.card_Ioc, Nat.card_Icc, nsmul_eq_mul, nsmul_eq_mul]
      exact mul_le_mul (by exact_mod_cast Nat.sub_le n (17*n/25))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (show n+1-1 ≤ n by omega)) hV)
        (by positivity) (by positivity)
    _ = _ := by unfold V R q; ring

end
end SuperPolyChar2.Part61
