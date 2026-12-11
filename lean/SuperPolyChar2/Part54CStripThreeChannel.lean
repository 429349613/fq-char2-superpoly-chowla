import SuperPolyChar2.Part54CStripMajorant

/-! # Independent three-channel transfer for the exact local hit model -/
namespace SuperPolyChar2.Part54CStripThreeChannel
open Finset Part54CStripMajorant
open scoped Classical BigOperators

variable {I : Type*} [Fintype I]

noncomputable def meanChannel (u : I → ℝ) (f : (I→Bool) → ℝ) : ℝ :=
  ∑ x : I→Bool, f x * ∏ j : I, bernMass (u j) (x j)

theorem strip_three_channel (u : I → ℝ) (h0 : ∀ i, 0 ≤ u i)
    (h1 : ∀ i, u i ≤ 1/4) (f g w : (I→Bool) → ℝ)
    (hf : ∀ x, 0≤f x) (hg : ∀ x, 0≤g x) (hw : ∀ x, 0≤w x) :
    (∑ a : I→Bool, ∑ b : I→Bool, ∑ c : I→Bool,
      (f a*g b*w c) * ∏ j : I, hitMass (u j) (a j) (b j) (c j)) ≤
      (∏ j : I, (1+8*(u j)^2)) *
        (meanChannel u f * meanChannel u g * meanChannel u w) := by
  classical
  have m0 (j : I) (x y z : Bool) : 0 ≤ hitMass (u j) x y z := by
    have H : 0 ≤ 1-u j := by linarith [h1 j]
    have J : 0 ≤ 1-2*u j := by linarith [h1 j]
    cases x <;> cases y <;> cases z <;> simp only [hitMass]
    all_goals first | exact mul_nonneg H J | exact mul_nonneg (h0 j) H | exact sq_nonneg _ | exact le_rfl
  have B (a b c : I→Bool) :
      (f a*g b*w c) * ∏ j : I, hitMass (u j) (a j) (b j) (c j) ≤
        (∏ j : I, (1+8*(u j)^2)) *
        ((f a * ∏ j : I, bernMass (u j) (a j)) *
         (g b * ∏ j : I, bernMass (u j) (b j)) *
         (w c * ∏ j : I, bernMass (u j) (c j))) := by
    have P := Finset.prod_le_prod₀ (s := (Finset.univ : Finset I))
      (fun j _ => m0 j (a j) (b j) (c j))
      (fun j _ => atom_dominated (h0 j) (h1 j) (a j) (b j) (c j))
    have Q := mul_le_mul_of_nonneg_left P (mul_nonneg (mul_nonneg (hf a) (hg b)) (hw c))
    simp only [Finset.prod_mul_distrib] at Q
    convert Q using 1
    ring
  calc
    _ ≤ ∑ a : I→Bool, ∑ b : I→Bool, ∑ c : I→Bool,
        (∏ j : I, (1+8*(u j)^2)) *
        ((f a * ∏ j : I, bernMass (u j) (a j)) *
         (g b * ∏ j : I, bernMass (u j) (b j)) *
         (w c * ∏ j : I, bernMass (u j) (c j))) := by
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro b _
      apply sum_le_sum
      intro c _
      exact B a b c
    _ = _ := by
      let L (a b c : I→Bool) :=
        (∏ j : I, (1+8*(u j)^2)) *
          ((f a * ∏ j : I, bernMass (u j) (a j)) *
           (g b * ∏ j : I, bernMass (u j) (b j)) *
           (w c * ∏ j : I, bernMass (u j) (c j)))
      unfold meanChannel
      simp only [sum_mul, mul_sum]
      change (∑ a, ∑ b, ∑ c, L a b c) = ∑ c, ∑ b, ∑ a, L a b c
      calc
        _ = ∑ a, ∑ c, ∑ b, L a b c := by
          apply sum_congr rfl
          intro a _
          exact sum_comm
        _ = ∑ c, ∑ a, ∑ b, L a b c := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro c _
          exact sum_comm

end SuperPolyChar2.Part54CStripThreeChannel
#print axioms SuperPolyChar2.Part54CStripThreeChannel.strip_three_channel
