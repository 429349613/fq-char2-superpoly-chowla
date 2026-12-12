import SuperPolyChar2.Part58BExceptionCoverage
import SuperPolyChar2.Part58BExceptionBudget
import SuperPolyChar2.Part58BExceptionWronskian

/-! # Weighted assembly for the residual prime-square screen

The input is the six finite counting estimates on a specified set of
binary polynomial quadruples. The output includes the two degree sums,
the two weights, and the union over both prime and square-part degrees.
Neither the six counts nor bounds for other screens are asserted here.
-/

namespace SuperPolyChar2.Part58BExceptions
open Polynomial Finset Filter Part58 Part58BExceptionWronskian Part58BExceptionCoverage
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part36b1b Part46f
open scoped Classical Topology
noncomputable section

/-- Ordered complementary degrees after removing the common divisor. -/
def squareRange (n i j ℓ s : ℕ) : Prop :=
  i ≤ j ∧ j < n - 9*n/20 ∧ 1000*(i+j) ≤ 969*n ∧
    (3*n+999)/1000 < ℓ ∧ 2*s ≤ ((n-i-j+1999)/2000)/4

/-- Residual screen, excluding zero Wronskians and primes dividing bdH.
H denotes the reduced shift. A row is counted once even if it has several
prime-square witnesses of the indicated degree. -/
def squareRows (H : R) (n i j ℓ s : ℕ) : Finset (R × R × R × R) :=
  ((monics (ZMod 2) (n-i)) ×ˢ (monics (ZMod 2) i) ×ˢ
    (monics (ZMod 2) (n-j)) ×ˢ (monics (ZMod 2) j)).filter fun (a,b,c,d) =>
      a*b+H = c*d ∧ IsCoprime b d ∧ W d a ≠ 0 ∧ W b c ≠ 0 ∧
      (∃ g M : R, g.Monic ∧ g.natDegree = s ∧ Squarefree M ∧ d = g^2*M) ∧
      ∃ P : R, P.Monic ∧ Irreducible P ∧ P.natDegree = ℓ ∧
        ¬ P ∣ b*d*H ∧ P^2 ∣ W d a

/-- No disjointness of the prime-square witnesses is needed. -/
def squareBlock (H : R) (n i j : ℕ) : ℝ :=
  (((range (n+1)).biUnion fun ℓ => (range (n+1)).biUnion fun s =>
      if squareRange n i j ℓ s then squareRows H n i j ℓ s else ∅).card : ℝ)

/-- Uniform pointwise estimates. Each component allows a loss of n/1000
bits, including the costs of rounding and multiplicity. No estimate is
required from energy when the second-size hypothesis fails. -/
structure SixBounds (n v x t s y : ℝ) : Prop where
  common : y ≤ (2:ℝ)^(max (-x) (x-t/2) + n/1000)
  reversed : y ≤ (2:ℝ)^(v-x + n/1000)
  difference : y ≤ (2:ℝ)^(max (x-v) (max (-x) (x-(n-v)/2)) + n/1000)
  highest : y ≤ (2:ℝ)^(max (x-v) ((n-v)/2-x) + n/1000)
  collision : t/2-2*x+s < 0 → y ≤ (2:ℝ)^(energy v x t s + n/1000)
  derivative : y ≤ (2:ℝ)^(kernel n v x + n/1000)

/-- The six estimates concern the actual normalized number of rows. -/
def SquareEstimates (H : R) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ i ≤ n, ∀ j ≤ n, ∀ ℓ ≤ n, ∀ s ≤ n, squareRange n i j ℓ s →
    SixBounds n (j-i : ℕ) ℓ (n-i-j : ℕ) s ((squareRows H n i j ℓ s).card / (2:ℝ)^n)

def squareRate : ℝ := (2:ℝ)^(-1/500 : ℝ)

theorem squareRate_pos : 0 < squareRate := by unfold squareRate; positivity

theorem squareRate_lt : squareRate < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

/-- Exact exponential rate after the uniform loss. -/
theorem SixBounds.decay {n : ℕ} {v x t s y : ℝ} (six : SixBounds n v x t s y)
    (cov : Covered n v x t s) : y ≤ squareRate^n := by
  have pick {e : ℝ} (h : e ≤ -3*(n:ℝ)/1000) (he : y ≤ (2:ℝ)^(e+n/1000)) :
      y ≤ squareRate^n := by
    unfold squareRate
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    exact he.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  rcases cov with h | h | h | h | ⟨side,h⟩ | h
  · exact pick h six.common
  · exact pick h six.reversed
  · exact pick h six.difference
  · exact pick h six.highest
  · exact pick h (six.collision side)
  · exact pick h six.derivative

private theorem union_step {α : Type*} [DecidableEq α] {n : ℕ} {B : ℝ}
    (F : ℕ → Finset α) (hf : ∀ k ≤ n, (F k).card / (2:ℝ)^n ≤ B) :
    ((range (n+1)).biUnion F).card / (2:ℝ)^n ≤ ((n:ℝ)+1)*B := by
  calc
    _ ≤ ((∑ k ∈ range (n+1), (F k).card : ℕ) : ℝ) / (2:ℝ)^n :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (by positivity)
    _ ≤ ∑ _k ∈ range (n+1), B := by
      rw [Nat.cast_sum, sum_div]
      exact sum_le_sum fun k hk => hf k (Nat.le_of_lt_succ (mem_range.mp hk))
    _ = _ := by simp

/-- Summing both witness degrees costs at most (n+1)^2. -/
theorem square_block_decay {H : R} (bounds : SquareEstimates H) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≤ n, ∀ j ≤ n,
      squareBlock H n i j / (2:ℝ)^n ≤ ((n:ℝ)+1)^2*squareRate^n := by
  filter_upwards [bounds, eventually_ge_atTop (250:ℕ)] with n hb hn
  intro i hi j hj
  unfold squareBlock
  rw [sq, mul_assoc]
  apply union_step
  intro ℓ hℓ
  apply union_step
  intro s hs
  split_ifs with h
  · obtain ⟨hij,hj',ht,hx,hs'⟩ := h
    exact (hb i hi j hj ℓ hℓ s hs ⟨hij,hj',ht,hx,hs'⟩).decay
      (degree_coverage hn hij hj' ht hx hs')
  · rw [card_empty, Nat.cast_zero, zero_div]
    exact pow_nonneg squareRate_pos.le _

/-- Conditional negligible absolute mass for the specified prime-square
screen alone. This is not an estimate of the signed surviving rows. -/
theorem weighted_square_screen {H : R} (bounds : SquareEstimates H) :
    Tendsto (fun n : ℕ => blockMass (squareBlock H) n / (2:ℝ)^n) atTop (𝓝 0) := by
  apply weighted_exception_budget (C := 1) squareRate_pos.le squareRate_lt 2
  · intro n i j
    unfold squareBlock
    exact Nat.cast_nonneg _
  · simpa only [one_mul] using square_block_decay bounds

/-- Put the common degree back into the weights. In particular a zero
reduced cofactor degree does not lose the original positive weight. -/
def liftedSquareBlock (H : R) (g n i j : ℕ) : ℝ :=
  if g ≤ i ∧ g ≤ j then squareBlock H (n-g) (i-g) (j-g) else 0

theorem weighted_square_lift {H : R} (bounds : SquareEstimates H) (g : ℕ) :
    Tendsto (fun n : ℕ => blockMass (liftedSquareBlock H g) n / (2:ℝ)^n)
      atTop (𝓝 0) := by
  have bp := squareRate_pos
  apply weighted_exception_budget (C := (squareRate^g)⁻¹) bp.le squareRate_lt 2
  · intro n i j
    unfold liftedSquareBlock squareBlock
    split_ifs <;> positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 (square_block_decay bounds)
  filter_upwards [eventually_ge_atTop (N+g)] with n hn
  intro i hi j hj
  unfold liftedSquareBlock
  split_ifs
  · have norm := hN (n-g) (by omega) (i-g) (by omega) (j-g) (by omega)
    have row0 : 0 ≤ squareBlock H (n-g) (i-g) (j-g) := by
      unfold squareBlock; exact Nat.cast_nonneg _
    have cast : ((n-g : ℕ) : ℝ) ≤ (n:ℝ) := Nat.cast_le.mpr (Nat.sub_le n g)
    calc
      _ ≤ squareBlock H (n-g) (i-g) (j-g) / (2:ℝ)^(n-g) :=
        div_le_div_of_nonneg_left row0 (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n g))
      _ ≤ _ := norm
      _ ≤ ((n:ℝ)+1)^2*squareRate^(n-g) := by gcongr
      _ = _ := by
        rw [show squareRate^n = squareRate^(n-g)*squareRate^g by
          rw [←pow_add, Nat.sub_add_cancel (show g ≤ n by omega)]]
        field_simp
  · rw [zero_div]
    positivity

/-- The fixed shift has only finitely many common factors. We sum the
reduced counts at each such shift, retaining the original degree weights. -/
theorem weighted_square_all_reductions
    (bounds : ∀ g ∈ monicDivisorsK h, SquareEstimates (h/g)) :
    Tendsto (fun n : ℕ => (∑ g ∈ monicDivisorsK h,
        blockMass (liftedSquareBlock (h/g) g.natDegree) n) / (2:ℝ)^n)
      atTop (𝓝 0) := by
  simpa only [sum_div, sum_const_zero] using tendsto_finsetSum (monicDivisorsK h)
    (fun g hg => weighted_square_lift (bounds g hg) g.natDegree)

/-- Other screens may have a smaller exponential saving. Their separate
nonnegative majorant and uniform estimate remain explicit hypotheses. -/
theorem square_and_other_screens {H : R} (bounds : SquareEstimates H)
    {other : ℕ → ℕ → ℕ → ℝ} {C ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (A : ℕ)
    (nn : ∀ n i j, 0 ≤ other n i j)
    (row : ∀ᶠ n : ℕ in atTop, ∀ i ≤ n, ∀ j ≤ n,
        other n i j / (2:ℝ)^n ≤ C*((n:ℝ)+1)^A*ρ^n) :
    Tendsto (fun n : ℕ => (blockMass (squareBlock H) n + blockMass other n) / (2:ℝ)^n)
      atTop (𝓝 0) := by
  have h := (weighted_square_screen bounds).add (weighted_exception_budget hρ hρ' A nn row)
  simpa only [add_div, add_zero] using h

end
end SuperPolyChar2.Part58BExceptions

#print axioms SuperPolyChar2.Part58BExceptions.SixBounds.decay
#print axioms SuperPolyChar2.Part58BExceptions.square_block_decay
#print axioms SuperPolyChar2.Part58BExceptions.weighted_square_screen
#print axioms SuperPolyChar2.Part58BExceptions.square_and_other_screens
#print axioms SuperPolyChar2.Part58BExceptions.weighted_square_lift
#print axioms SuperPolyChar2.Part58BExceptions.weighted_square_all_reductions
