import SuperPolyChar2.Part53HayesBinary
import Char2Chowla.Part21a1RestrictedBoxAndCompletion

/-! # Cardinality of the actual binary mixed-frequency parameter boxes -/
namespace SuperPolyChar2.Part53ModeBudget
open Finset Polynomial Char2Chowla.Part27a1
open Part53HayesBinary
open scoped Classical
noncomputable section

abbrev F := ZMod 2
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

/-- Allow all numerators, so primitive/uniqueness conditions can only
reduce this count. The rational and top coordinates are independent. -/
theorem binary_parameter_count (d k : ℕ) :
    Fintype.card (MonicDegK F d × degreeLT F d × Digits k)=2^(2*d+k) := by
  have q : qK F=2 := by decide
  have C₁ := card_monicDegK (K:=F) d
  have C₂ := card_degreeLTK (K:=F) d
  rw [Fintype.card_eq_nat_card,q] at C₁ C₂
  rw [Fintype.card_prod,Fintype.card_prod,
    Fintype.card_eq_nat_card (α:=MonicDegK F d),
    Fintype.card_eq_nat_card (α:=degreeLT F d),C₁,C₂]
  have A : Fintype.card (Digits k)=2^k := by
    simp [Digits]
  rw [A,←pow_add,←pow_add]
  congr 1
  omega

/-- Over the full conductor window there are at most
(D+1)^2*2^(2D) rational/top-digit representations, before restriction
to disjoint actual additive frequencies. -/
theorem mixed_card_bound (D : ℕ) :
    (∑ d∈range (D+1), ∑ k∈range (D+1),
      if d+k≤D then Fintype.card (MonicDegK F d × degreeLT F d × Digits k) else 0) ≤
        (D+1)^2*(2:ℕ)^(2*D) := by
  calc
    _ ≤ ∑ _d∈range (D+1), ∑ _k∈range (D+1), (2:ℕ)^(2*D) := by
      apply sum_le_sum
      intro d _
      apply sum_le_sum
      intro k _
      by_cases h : d+k≤D
      · rw [ite_eq_left h,binary_parameter_count]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      · simp [h]
    _ = _ := by
      simp only [sum_const,card_range,nsmul_eq_mul,pow_two]
      exact (mul_assoc _ _ _).symm

end
end SuperPolyChar2.Part53ModeBudget
#print axioms SuperPolyChar2.Part53ModeBudget.mixed_card_bound

