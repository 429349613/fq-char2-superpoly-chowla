import SuperPolyChar2.Part32aAxisFrobeniusAndXC

/-! # Counting the simultaneous divisibility rows in the two dual boxes -/
namespace SuperPolyChar2.Part54CStripFrequency
open Finset Polynomial
open Char2Chowla.Part27a1 SuperPolyChar2.Part32a
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]

noncomputable local instance (k : Type*) [Field k] [Fintype k] (n : ℕ) :
    Fintype (degreeLT k n) := fintypeDegreeLTK k n

def multiples (n : ℕ) (s : K[X]) : Finset (degreeLT K n) :=
  univ.filter (fun x => s ∣ x.val)

theorem card_multiples (n : ℕ) {s : K[X]} (hs : s.Monic) :
    (multiples n s).card = (qK K)^(n-s.natDegree) := by
  by_cases h : s.natDegree ≤ n
  · have E := card_degreeLTK_modByMonic_eq hs h
      (⟨0,Submodule.zero_mem _⟩ : degreeLT K s.natDegree)
    have eq : multiples n s = univ.filter (fun x : degreeLT K n => x.val %ₘ s = 0) := by
      ext x
      simp only [multiples,mem_filter,mem_univ,true_and]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd hs).symm
    rw [eq]
    exact E
  · have E : multiples n s = {0} := by
      ext x
      simp only [multiples,mem_filter,mem_univ,true_and,mem_singleton]
      constructor
      · intro hx
        by_contra H
        have h0 : x.val ≠ 0 := fun e => H (Subtype.ext e)
        have H₁ := natDegree_le_of_dvd hx h0
        have H₂ := Polynomial.mem_degreeLT.mp x.2
        rw [degree_eq_natDegree h0] at H₂
        have H₂' : x.val.natDegree < n := WithBot.coe_lt_coe.mp H₂
        omega
      · rintro rfl
        exact dvd_zero _
    rw [E,card_singleton,Nat.sub_eq_zero_of_le (by omega),pow_zero]

def commonRows (a b : ℕ) (s : K[X]) :
    Finset (degreeLT K a × degreeLT K b) :=
  ((multiples a s) ×ˢ (multiples b s)).erase (0,0)

theorem card_commonRows (a b : ℕ) {s : K[X]} (hs : s.Monic) :
    (commonRows a b s).card =
      (qK K)^((a-s.natDegree)+(b-s.natDegree))-1 := by
  unfold commonRows
  rw [card_erase_of_mem,card_product,card_multiples a hs,card_multiples b hs,pow_add]
  simp [multiples]

/-- The denominator is the full pair of dual boxes, not its nonzero part.
This lemma needs no squarefree assumption on s or on the ambient modulus. -/
theorem card_commonRows_mul_pow_le (a b : ℕ) {s : K[X]} (hs : s.Monic) :
    (qK K)^s.natDegree * (commonRows a b s).card ≤ (qK K)^(a+b) := by
  rw [card_commonRows a b hs]
  by_cases ha : s.natDegree ≤ a
  · apply (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by exact Fintype.card_pos) (by omega)
  by_cases hb : s.natDegree ≤ b
  · apply (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by exact Fintype.card_pos) (by omega)
  rw [Nat.sub_eq_zero_of_le (by omega : a ≤ s.natDegree),
      Nat.sub_eq_zero_of_le (by omega : b ≤ s.natDegree)]
  simp

end
end SuperPolyChar2.Part54CStripFrequency
#print axioms SuperPolyChar2.Part54CStripFrequency.card_commonRows_mul_pow_le
