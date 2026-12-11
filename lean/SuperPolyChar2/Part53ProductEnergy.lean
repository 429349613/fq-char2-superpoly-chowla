import SuperPolyChar2.Part53ExceptionalGate

/-! # Product energy for one principal and one exceptional component -/
namespace SuperPolyChar2.Part53ProductEnergy
open Finset
open scoped Classical

theorem fourth_three {x y z : ℝ} :
    (x+y+z)^4 ≤ 27*(x^4+y^4+z^4) := by
  have A : (x+y+z)^2≤3*(x^2+y^2+z^2) := by nlinarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  have B : (x^2+y^2+z^2)^2≤3*(x^4+y^4+z^4) := by
    nlinarith [sq_nonneg (x^2-y^2),sq_nonneg (x^2-z^2),sq_nonneg (y^2-z^2)]
  have C := pow_le_pow_left₀ (sq_nonneg (x+y+z)) A 2
  calc
    _ = ((x+y+z)^2)^2 := by ring
    _ ≤ (3*(x^2+y^2+z^2))^2 := C
    _ = 9*(x^2+y^2+z^2)^2 := by ring
    _ ≤ _ := by linarith only [B]

theorem product_bound {s p e r A B : ℝ}
    (hs : 0≤s) (hp : 0≤p) (he : 0≤e) (hr : 0≤r)
    (hA : |A|≤s*p+s*e+r) (hB : |B|≤s*p+s*e+r) :
    (A*B)^2≤27*(s^4*(p^4+e^4)+r^4) := by
  have X : 0≤s*p+s*e+r := by positivity
  rw [←sq_abs,abs_mul]
  have C : |A| * |B|≤(s*p+s*e+r)^2 := by
    rw [pow_two]
    exact mul_le_mul hA hB (abs_nonneg _) X
  calc
    _ ≤ ((s*p+s*e+r)^2)^2 := pow_le_pow_left₀ (by positivity) C _
    _ = (s*p+s*e+r)^4 := by ring
    _ ≤ 27*((s*p)^4+(s*e)^4+r^4) := fourth_three
    _ = _ := by ring

theorem sum_bound {I : Type*} (T : Finset I) (p e r A B : I→ℝ) {s : ℝ}
    (hs : 0≤s) (pos : ∀ i∈T, 0≤p i ∧ 0≤e i ∧ 0≤r i)
    (approx : ∀ i∈T, |A i|≤s*p i+s*e i+r i ∧ |B i|≤s*p i+s*e i+r i) :
    (∑ i∈T,(A i*B i)^2)≤
      27*(s^4*((∑ i∈T,(p i)^4)+(∑ i∈T,(e i)^4))+(∑ i∈T,(r i)^4)) := by
  calc
    _ ≤ ∑ i∈T,27*(s^4*((p i)^4+(e i)^4)+(r i)^4) := by
      apply sum_le_sum
      intro i hi
      exact product_bound hs (pos i hi).1 (pos i hi).2.1 (pos i hi).2.2
        (approx i hi).1 (approx i hi).2
    _ = _ := by rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_add_distrib]

end SuperPolyChar2.Part53ProductEnergy
#print axioms SuperPolyChar2.Part53ProductEnergy.sum_bound

