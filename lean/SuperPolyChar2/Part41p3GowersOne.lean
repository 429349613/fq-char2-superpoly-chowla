import SuperPolyChar2.Part41pUniformity

/-! # The first Gowers norm in the same normalization as the higher orders -/
namespace SuperPolyChar2.Part41p
open Filter Polynomial Finset Char2Chowla.Part25d1 Char2Chowla.Part27a1
open Char2Chowla.Part27b2D Part32d Part35
open scoped Classical Topology
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

theorem first_gowers_power {G : Type*} [Fintype G] [AddCommGroup G] (f : G→ℝ) :
    gowersNormPow 1 f = ((∑ x : G, f x)/(Fintype.card G:ℝ))^2 := by
  classical
  have e₁ (x y : G) : (∏ ω : Fin 1 → Bool, f (x + ∑ i : Fin 1, if ω i then y else 0)) = f x*f (x+y) := by
    simp only [Fin.sum_univ_one]
    rw [←(Equiv.funUnique (Fin 1) Bool).symm.prod_comp]
    simp [Equiv.funUnique,Equiv.piUnique,mul_comm]
  have row (x : G) : (∑ H : Fin 1 → G, ∏ ω : Fin 1 → Bool, f (x+∑ i : Fin 1, if ω i then H i else 0)) =
      f x * ∑ y : G, f y := by
    rw [←(Equiv.funUnique (Fin 1) G).symm.sum_comp]
    change (∑ y : G, ∏ ω : Fin 1 → Bool, f (x+∑ i : Fin 1, if ω i then y else 0)) = _
    simp_rw [e₁]
    rw [← Finset.mul_sum]
    exact congrArg (f x * ·) (Equiv.sum_comp (Equiv.addLeft x) f)
  unfold gowersNormPow
  simp only [row,←Finset.sum_mul]
  ring

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem moving_first_gowers_exponential (k : ℕ) (hk : 1≤k) :
    ∀ᶠ n : ℕ in atTop, ∀ h : Fin k → K[X], Function.Injective h → (∀ i, (h i).natDegree<n) →
      Real.sqrt (gowersNormPow 1 (prodMuOnVnK K h n)) ≤ (qK K:ℝ)^(-(Part41k.interior k/2)*n) := by
  filter_upwards [Part41k.moving_chowla_exponential (K:=K) k hk] with n hn h hi hd
  rw [first_gowers_power,Real.sqrt_sq_eq_abs]
  have he := (monicOfDegLT (K:=K) n).sum_comp (fun F : MonicDegK K n => prodMuK K h F.1)
  have hh := hn h hi hd
  unfold fullSpaceCorrK at hh
  rw [Int.cast_sum,one_div_mul_eq_div] at hh
  rw [card_degreeLTK,Nat.cast_pow]
  exact (show |(∑ x : degreeLT K n, prodMuOnVnK K h n x)/(qK K:ℝ)^n| =
      |(∑ F : MonicDegK K n, prodMuK K h F.1)/(qK K:ℝ)^n| by rw [←he];rfl).le.trans hh

end SuperPolyChar2.Part41p
