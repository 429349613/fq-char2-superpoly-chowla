import SuperPolyChar2.Part63S85AxisCornerContract

/-! S85 P1: the frozen modulus uses only the squared row factors and the
two fixed moduli. No shift is a parameter of this construction. -/

namespace SuperPolyChar2.Part63

open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {ι : Type*}

def axisFreezeBase (S : Finset ι) (C : ι → K[X]) : K[X] :=
  X^2 * ∏ i ∈ S, (C i)^2

def s85FrozenModulus (S : Finset ι) (C : ι → K[X]) (E₀ E₁ : K[X]) : K[X] :=
  lcm (lcm (axisFreezeBase S C) E₀) E₁

theorem axisFreezeBase_monic (S : Finset ι) (C : ι → K[X])
    (hm : ∀ i ∈ S, (C i).Monic) : (axisFreezeBase S C).Monic := by
  unfold axisFreezeBase
  exact (monic_X.pow 2).mul
    (monic_prod_of_monic S (fun i => (C i)^2) (fun i hi => (hm i hi).pow 2))

theorem axisFreezeBase_natDegree (S : Finset ι) (C : ι → K[X])
    (hm : ∀ i ∈ S, (C i).Monic) :
    (axisFreezeBase S C).natDegree = 2 + 2 * ∑ i ∈ S, (C i).natDegree := by
  unfold axisFreezeBase
  have hp := monic_prod_of_monic S (fun i => (C i)^2) (fun i hi => (hm i hi).pow 2)
  rw [natDegree_mul ((monic_X : (X : K[X]).Monic).pow 2).ne_zero hp.ne_zero,
    natDegree_pow, natDegree_X, mul_one,
    natDegree_prod_of_monic S (fun i => (C i)^2) (fun i hi => (hm i hi).pow 2)]
  simp_rw [natDegree_pow, ← mul_sum]

theorem s85FrozenModulus_natDegree (S : Finset ι) (C : ι → K[X])
    (hm : ∀ i ∈ S, (C i).Monic) {E₀ E₁ : K[X]} (h₀ : E₀ ≠ 0) (h₁ : E₁ ≠ 0) :
    (s85FrozenModulus S C E₀ E₁).natDegree ≤
      2 + 2 * (∑ i ∈ S, (C i).natDegree) + E₀.natDegree + E₁.natDegree := by
  let A := axisFreezeBase S C
  let B := lcm A E₀
  have ha : A ≠ 0 := (axisFreezeBase_monic S C hm).ne_zero
  have hb : B ≠ 0 := ne_zero_of_dvd_ne_zero (mul_ne_zero ha h₀) (lcm_dvd_mul A E₀)
  have hB := natDegree_le_of_dvd (lcm_dvd_mul A E₀) (mul_ne_zero ha h₀)
  rw [natDegree_mul ha h₀] at hB
  calc
    (s85FrozenModulus S C E₀ E₁).natDegree ≤ (B * E₁).natDegree :=
      natDegree_le_of_dvd (lcm_dvd_mul B E₁) (mul_ne_zero hb h₁)
    _ = B.natDegree + E₁.natDegree := natDegree_mul hb h₁
    _ ≤ _ := by
      change B.natDegree ≤ A.natDegree + E₀.natDegree at hB
      have hA : A.natDegree = 2 + 2 * ∑ i ∈ S, (C i).natDegree := axisFreezeBase_natDegree S C hm
      omega

end
end SuperPolyChar2.Part63