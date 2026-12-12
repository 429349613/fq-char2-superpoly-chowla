import SuperPolyChar2.Part62BinaryPrimeShift
import SuperPolyChar2.Part46m2PrimeNormalization
import SuperPolyChar2.Part58SingleWallReduction

/-!
# Comparing the remaining signed sum with the ordered pair count

For degrees greater than two, the shifted argument is monic of the
same degree. Removing the irreducible shifts leaves a signed sum on
composites. A positive lower bound for this sum is still required.
-/

namespace SuperPolyChar2.Part62
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part47h Part58
open scoped Classical Topology
noncomputable section

/-- The contribution of the shifted arguments outside the irreducibles. -/
def compositeSum (f : Pol → ℤ) (n : ℕ) : ℝ :=
  ∑ P ∈ monicIrredFinsetK K n, if Irreducible (P+shift) then 0 else (f (P+shift):ℝ)

/-- On every prime pair either sign is exactly minus one. -/
theorem composite_split {f : Pol → ℤ} (hf : SignFn f) (n : ℕ) :
    compositeSum f n - (twins n).card =
      ((∑ P ∈ monicIrredFinsetK K n, f (P+shift) : ℤ) : ℝ) := by
  have hs {A : Pol} (ha : Irreducible A) : f A = -1 := by
    rcases hf with rfl | rfl
    · exact muK_irreducible ha
    · rw [lambdaK_eq_muK_of_squarefree ha.squarefree, muK_irreducible ha]
  have ct : ((twins n).card:ℝ) =
      ∑ P ∈ monicIrredFinsetK K n, if Irreducible (P+shift) then (1:ℝ) else 0 := by
    rw [←sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [ct, compositeSum, ← sum_sub_distrib, Int.cast_sum]
  apply sum_congr rfl
  intro P _
  split
  · rename_i hp
    rw [hs hp]
    norm_num
  · rw [sub_zero]

private theorem signed_component_zero {f : Pol → ℤ} (hf : SignFn f) :
    Tendsto (fun n : ℕ => (n:ℝ)*primeMean f shift n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    ?_ binary_signed_below_prime_scale
  filter_upwards with n
  rw [Function.comp_apply,abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  rcases hf with rfl | rfl
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

/-- Replacing the ordered count by the composite sum changes its
normalized value by a quantity tending to zero. -/
theorem composite_tracks_twins {f : Pol → ℤ} (hf : SignFn f) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (compositeSum f n - (twins n).card) / (2:ℝ)^n)
      atTop (𝓝 0) := by
  have p : Tendsto (fun n : ℕ => (n:ℝ)*Iq K n/(2:ℝ)^n) atTop (𝓝 1) := by
    simpa only [qK,K,ZMod.card,Nat.cast_ofNat] using Part46m2.prime_ratio_one K
  have t := p.mul (signed_component_zero hf)
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (0:ℝ)<Iq K n := by
    have l := Iq_lower_bound (K:=K) hn
    exact_mod_cast (show 0<Iq K n by
      by_contra! hh
      rw [Nat.eq_zero_of_le_zero hh] at l
      have := pow_pos (show 0<qK K by simp [qK,K]) n
      omega)
  rw [composite_split hf,primeMean]
  field_simp

/-- The same residual sum that occurs in Part 58, now expressed
through the signed composite contribution. -/
theorem composite_minus_wall {f : Pol → ℤ} (hf : SignFn f) :
    Tendsto (fun n : ℕ => ((n:ℝ)^2 * compositeSum f n - quadrupleWall n) / (2:ℝ)^n)
      atTop (𝓝 S) := by
  have t := (composite_tracks_twins hf).add twins_minus_wall
  rw [zero_add] at t
  apply t.congr'
  filter_upwards with n
  ring

end
end SuperPolyChar2.Part62
