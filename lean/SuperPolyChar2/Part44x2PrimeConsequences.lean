import SuperPolyChar2.Part44xFieldQuarter
import SuperPolyChar2.Part42o3ArithmeticSemiprimes

/-! # Prime-pair normalization for the characteristic-two quarter band -/
namespace SuperPolyChar2.Part44x
open Polynomial Filter Char2Chowla.Part27a1
open Part40d Part42o
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- All positive prime degrees, the logarithmic threshold, and a positive short
proportion use the same bilinear exponent c. The prime counts occur in the
definition of primePairMean. The upper shift may have any nonzero leading coefficient. -/
def FieldPrimeQuarter (f : K[X]→ℤ) (ε : ℝ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B → (B:ℝ)≤(1/4-ε)*n →
    ∀ h : K[X], ((A+B=n ∧ h≠0 ∧ h.natDegree<A+B) ∨ (A+B+1=n ∧ h.natDegree=n)) →
    let q := (qK K:ℝ)
    let P := |primePairMean f h A B|
    P≤4*(A:ℝ)*B*(q^(-(B:ℝ)/2)+q^(-c*((A:ℝ)+B))) ∧
    (5*Real.log ((A:ℝ)+B)≤Real.log q*B →
      P≤(4/((3/20)*Real.log q))*q^(-(3/20)*(B:ℝ))+(32/(c*Real.log q)^2)*q^(-(c/2)*((A:ℝ)+B))) ∧
    ∀ θ : ℝ, 0<θ → θ*(n:ℝ)≤B → let r := min ((Real.log q/2)*θ) (c*Real.log q)/2
      P≤(16/r^2)*Real.exp (-(r/2)*(n:ℝ))

theorem field_prime_from_typeII {f : K[X]→ℤ} {ε : ℝ} (H : FieldQuarter f ε) :
    FieldPrimeQuarter f ε := by
  obtain ⟨c,hc,H⟩ := H
  refine ⟨c,hc,?_⟩
  filter_upwards [H] with n hn A B hA hB hband h hh q P
  have hq : 1<q := by dsimp only [q]; exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  have hq0 := zero_lt_one.trans hq
  have hl := Real.log_pos hq
  have hab : A+B≤n ∧ n≤A+B+1 := by rcases hh with ⟨he,_,_⟩|⟨he,_⟩ <;> omega
  have hr : (A:ℝ)+B≤n := by exact_mod_cast hab.1
  have Hc := hn A B hB hband h hh
  have hb : qWeightBound f h A B 1 c := by
    intro α β hα hβ
    apply (real_bound_of_complex f h A B Hc α β hα hβ).trans
    rw [one_mul]
    exact add_le_add_right (Real.rpow_le_rpow_of_exponent_le hq.le
      (mul_le_mul_of_nonpos_left hr (neg_nonpos.mpr hc.le))) _
  refine ⟨by simpa only [one_mul] using primePairMean_all_degrees hA hB hb,?_,?_⟩
  · intro hlog
    simpa only [mul_one] using primePairMean_five_log hA hB zero_le_one hc hlog hb
  · intro θ hθ hθn r
    have hrpos : 0<r := half_pos (lt_min (mul_pos (half_pos hl) hθ) (mul_pos hc hl))
    have hθ' := (mul_le_mul_of_nonneg_left hr hθ.le).trans hθn
    have hraw := primePairMean_linear_band (f:=f) (h:=h) hA hB (C:=1) zero_le_one (half_pos hl)
      (mul_pos hc hl) hθ hθ' (by
        intro α β hα hβ
        have hg := hb α β hα hβ
        change _ ≤ 1*(q^(-(B:ℝ)/2)+q^(-c*((A:ℝ)+B))) at hg
        rw [Real.rpow_def_of_pos hq0,Real.rpow_def_of_pos hq0] at hg
        have h₁ : Real.log q*(-(B:ℝ)/2)=-(Real.log q/2)*B := by ring
        have h₂ : Real.log q*(-c*((A:ℝ)+B))=-(c*Real.log q)*((A:ℝ)+B) := by ring
        rwa [h₁,h₂] at hg)
    change P≤16*1/r^2*Real.exp (-r*((A:ℝ)+B)) at hraw
    rw [mul_one] at hraw
    have hsize : (n:ℝ)≤2*((A:ℝ)+B) := by exact_mod_cast (by omega : n≤2*(A+B))
    exact hraw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hsize hrpos.le])) (by positivity))

/-- Low shifts and upper shifts of arbitrary leading coefficient, for Möbius. -/
theorem field_mobius_prime_quarter {ε : ℝ} (hε : 0<ε) : FieldPrimeQuarter (muK (K:=K)) ε :=
  field_prime_from_typeII (field_mobius_quarter hε)

/-- Low shifts and upper shifts of arbitrary leading coefficient, for Liouville. -/
theorem field_liouville_prime_quarter {ε : ℝ} (hε : 0<ε) : FieldPrimeQuarter (lambdaK (K:=K)) ε :=
  field_prime_from_typeII (field_liouville_quarter hε)

end SuperPolyChar2.Part44x
