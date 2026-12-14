import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Coprime.Lemmas

/-! Counting the representatives of a primitive rational label. -/
namespace SuperPolyChar2.Part63
open Polynomial
variable {K : Type*} [Field K]

theorem det_eq_pair_eq {p₀ m₀ p p' m m' : K[X]} {r : ℕ}
    (h0 : IsMonicOfDegree p₀ r) (hp : IsMonicOfDegree p r)
    (hp' : IsMonicOfDegree p' r) (hc : IsCoprime p₀ m₀)
    (h : p*m₀ - p₀*m = p'*m₀ - p₀*m') : p = p' ∧ m = m' := by
  have he : (p-p')*m₀ = p₀*(m-m') := by linear_combination h
  have hd : p₀ ∣ p-p' := hc.dvd_of_dvd_mul_right ⟨m-m', he⟩
  have hpp : p = p' := by
    by_cases hr : r = 0
    · subst r
      rw [isMonicOfDegree_zero_iff.mp hp, isMonicOfDegree_zero_iff.mp hp']
    · by_contra hne
      have hn : p-p' ≠ 0 := sub_ne_zero.mpr hne
      apply hn
      apply eq_zero_of_dvd_of_degree_lt hd
      rw [degree_eq_natDegree hn, degree_eq_natDegree h0.monic.ne_zero, h0.natDegree_eq]
      exact_mod_cast hp.natDegree_sub_lt hr hp'
  subst p'
  have hz : p₀*(m-m') = 0 := by simpa using he.symm
  exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h0.monic.ne_zero)⟩

theorem quotient_natDegree_lt {p₀ m₀ p m q B : K[X]} {r e : ℕ}
    (hp0 : IsMonicOfDegree p₀ r) (hm0 : IsMonicOfDegree m₀ e)
    (hp : IsMonicOfDegree p r) (hm : IsMonicOfDegree m e)
    (hq : q ≠ 0) (hB : B ≠ 0)
    (h : p*m₀ - p₀*m = q*B) : B.natDegree < r+e-q.natDegree := by
  have hleft : IsMonicOfDegree (p*m₀) (r+e) := hp.mul hm0
  have hright : IsMonicOfDegree (p₀*m) (r+e) := hp0.mul hm
  have hn : r+e ≠ 0 := by
    intro he
    have hx := isMonicOfDegree_zero_iff.mp (he ▸ hleft)
    have hy := isMonicOfDegree_zero_iff.mp (he ▸ hright)
    rw [hx,hy,sub_self] at h
    exact (mul_ne_zero hq hB) h.symm
  have hh := hleft.natDegree_sub_lt hn hright
  rw [h,natDegree_mul hq hB] at hh
  omega


def RatioWithQuotient (p₀ m₀ q : K[X]) (r e : ℕ) :=
  {t : K[X] × K[X] × K[X] // IsMonicOfDegree t.1 r ∧ IsMonicOfDegree t.2.1 e ∧
    t.1*m₀ - p₀*t.2.1 = q*t.2.2}

/-- Cardinality via a box of possible quotient coefficients; no triangle inequality
    over the individual primitive representatives. -/
theorem ratio_multiplicity_le [Fintype K] {p₀ m₀ q : K[X]} {r e : ℕ}
    (hp0 : IsMonicOfDegree p₀ r) (hm0 : IsMonicOfDegree m₀ e)
    (hc : IsCoprime p₀ m₀) (hq : q ≠ 0) :
    Nat.card (RatioWithQuotient p₀ m₀ q r e) ≤
      Fintype.card K ^ (r+e-q.natDegree) := by
  classical
  let code : RatioWithQuotient p₀ m₀ q r e → (Fin (r+e-q.natDegree) → K) :=
    fun t i => t.val.2.2.coeff i
  have narrow (t : RatioWithQuotient p₀ m₀ q r e) (j : ℕ)
      (hj : r+e-q.natDegree ≤ j) : t.val.2.2.coeff j = 0 := by
    by_cases hz : t.val.2.2 = 0
    · simp [hz]
    · exact coeff_eq_zero_of_natDegree_lt
        ((quotient_natDegree_lt hp0 hm0 t.property.1 t.property.2.1 hq hz
          t.property.2.2).trans_le hj)
  have hinj : Function.Injective code := by
    intro x y hxy
    have hB : x.val.2.2 = y.val.2.2 := by
      ext j
      by_cases hj : j < r+e-q.natDegree
      · exact congrFun hxy ⟨j,hj⟩
      · rw [narrow x j (le_of_not_gt hj), narrow y j (le_of_not_gt hj)]
    have hdet : x.val.1*m₀ - p₀*x.val.2.1 = y.val.1*m₀ - p₀*y.val.2.1 := by
      rw [x.property.2.2, y.property.2.2, hB]
    obtain ⟨hp,hm⟩ := det_eq_pair_eq hp0 x.property.1 y.property.1 hc hdet
    exact Subtype.ext (Prod.ext hp (Prod.ext hm hB))
  simpa [Nat.card_eq_fintype_card,Fintype.card_fun] using Nat.card_le_card_of_injective code hinj

end SuperPolyChar2.Part63
