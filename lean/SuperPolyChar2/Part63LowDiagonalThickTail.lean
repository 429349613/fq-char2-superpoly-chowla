import SuperPolyChar2.Part63CompactAxisThick
import SuperPolyChar2.Part63CompactLongAxis

/-! Instantiation of the shared squarefull tail on each actual low
conductor. Only repeated primes need to be within the CRT range. -/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Part32a
open scoped Classical BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

/-- The two actual intercepts are units modulo their respective Q.
Neither h nor b* is required to be nonzero or monic beyond the unit
conditions on h that the moving low-corner already has. -/
theorem compactLow_thick_offset_units {π s₀ Q₀ e s₁ Q₁ f h : K[X]}
    (hsf₀ : Squarefree Q₀) (hsf₁ : Squarefree Q₁)
    (hπ : IsCoprime π ((s₁^2*Q₁)*(s₀^2*Q₀)*h))
    (hh₀ : IsCoprime (s₀^2*Q₀) h) (hh₁ : IsCoprime (s₁^2*Q₁) h)
    (hlift : (s₀^2*Q₀)*f = (s₁^2*Q₁)*e + h) :
    IsCoprime (axisD (π*Q₀) e) Q₀ ∧ IsCoprime (axisD (π*Q₁) f) Q₁ := by
  have h0 : Q₀ ∣ ((s₁^2*Q₁)*(s₀^2*Q₀)*h) := ⟨(s₁^2*Q₁)*s₀^2*h,by ring⟩
  have h1 : Q₁ ∣ ((s₁^2*Q₁)*(s₀^2*Q₀)*h) := ⟨s₁^2*(s₀^2*Q₀)*h,by ring⟩
  have hQ₀ := (hπ.of_isCoprime_of_dvd_right h0).symm
  have hQ₁ := (hπ.of_isCoprime_of_dvd_right h1).symm
  have hhQ₀ := hh₀.of_isCoprime_of_dvd_left (dvd_mul_left Q₀ (s₀^2))
  have hhQ₁ := hh₁.of_isCoprime_of_dvd_left (dvd_mul_left Q₁ (s₁^2))
  have hr : (s₁^2*Q₁)*e = (s₀^2*Q₀)*f+h := by rw [hlift,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have hC₀ := longConductor_coprime (U := (0:K[X])) hr hsf₀ hQ₀ hhQ₀
  have hC₁ := longConductor_coprime (U := (0:K[X])) hlift hsf₁ hQ₁ hhQ₁
  exact ⟨by simpa only [longConductor,mul_zero,zero_add] using hC₀.symm,
    by simpa only [longConductor,mul_zero,zero_add] using hC₁.symm⟩

/-- Thick squarefull part on the unconditioned monic U layer. Use the
repeated-prime version of the shared tail: an arbitrarily large
simple factor causes no failure. -/
theorem compactLow_thick_row_mean {a r k u H : ℕ} {π s Q e : K[X]}
    (hp : IsMonicOfDegree π r) (hs : s.Monic) (hQ : Q.Monic) (hk : r+a=2*k+1)
    (he : e.degree < ((2*s.natDegree+Q.natDegree+a:ℕ):WithBot ℕ))
    (hc : IsCoprime (axisD (π*Q) e) Q) (hsu : s.natDegree ≤ u)
    (hku : 3*u ≤ k) (hHu : 3*u ≤ H) (hfit : s.natDegree+Q.natDegree+2*u ≤ k) :
    (𝔼 U : MonicDegK K k,
      if H < (sqfullPartK (longConductor π s Q e U.val)).natDegree then (1:ℝ) else 0) ≤
        ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-s.natDegree) := by
  let S := (univ : Finset (MonicDegK K k)).filter
    fun U => H < (sqfullPartK (longConductor π s Q e U.val)).natDegree
  let T := compactAxisThickSet s Q (axisD (π*Q) e) k u
  have hsub : S ⊆ T := by
    intro U hU
    have hC := compact_axis_conductor_degree hs hQ hp U hk he
    obtain ⟨_,hV⟩ := mem_filter.mp hU
    refine mem_filter.mpr ⟨mem_univ _,hC.monic,hHu.trans_lt hV,?_⟩
    intro P _ _ hdiv
    change P^2 ∣ longConductor π s Q e U.val at hdiv
    have h := natDegree_le_of_dvd hdiv hC.monic.ne_zero
    rw [natDegree_pow, hC.natDegree_eq] at h
    omega
  have ht := (card_le_card hsub).trans (compact_axis_thick_count hs hc hsu hku)
  rw [expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    card_univ,card_monicDegK,Nat.cast_pow]
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hcN : (S.card:ℝ) ≤ ((k+1:ℕ):ℝ)*(qK K:ℝ)^(k+s.natDegree-u) := by
    exact_mod_cast ht
  refine (div_le_div_of_nonneg_right hcN (by positivity)).trans_eq ?_
  have heq : (qK K:ℝ)^k =
      (qK K:ℝ)^(k+s.natDegree-u)*(qK K:ℝ)^(u-s.natDegree) := by
    rw [← pow_add]
    congr 1
    omega
  rw [heq]
  field_simp

/-- Real two-conductor thick-tail average on U, with the offsets supplied
by Mb=Da+h. The degree requirements permit all the S68 low diagonal,
including b*=0. -/
theorem compactLow_true_thick_pair_mean {a r k u H : ℕ} {π s₀ Q₀ e s₁ Q₁ f h : K[X]}
    (hp : IsMonicOfDegree π r) (hk : r+a=2*k+1)
    (hs₀ : s₀.Monic) (hQ₀ : Q₀.Monic) (hs₁ : s₁.Monic) (hQ₁ : Q₁.Monic)
    (hsf₀ : Squarefree Q₀) (hsf₁ : Squarefree Q₁)
    (he : e.degree < ((2*s₀.natDegree+Q₀.natDegree+a:ℕ):WithBot ℕ))
    (hf : f.degree < ((2*s₁.natDegree+Q₁.natDegree+a:ℕ):WithBot ℕ))
    (hπ : IsCoprime π ((s₁^2*Q₁)*(s₀^2*Q₀)*h))
    (hh₀ : IsCoprime (s₀^2*Q₀) h) (hh₁ : IsCoprime (s₁^2*Q₁) h)
    (hlift : (s₀^2*Q₀)*f = (s₁^2*Q₁)*e + h)
    (hsu₀ : s₀.natDegree ≤ u) (hsu₁ : s₁.natDegree ≤ u)
    (hku : 3*u ≤ k) (hHu : 3*u ≤ H)
    (hfit₀ : s₀.natDegree+Q₀.natDegree+2*u ≤ k)
    (hfit₁ : s₁.natDegree+Q₁.natDegree+2*u ≤ k) :
    (𝔼 U : MonicDegK K k,
      if H < (sqfullPartK (longConductor π s₀ Q₀ e U.val)).natDegree ∨
          H < (sqfullPartK (longConductor π s₁ Q₁ f U.val)).natDegree
      then (1:ℝ) else 0) ≤
      ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-s₀.natDegree) +
      ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-s₁.natDegree) := by
  obtain ⟨hC₀,hC₁⟩ := compactLow_thick_offset_units hsf₀ hsf₁ hπ hh₀ hh₁ hlift
  calc
    _ ≤ 𝔼 U : MonicDegK K k,
        ((if H < (sqfullPartK (longConductor π s₀ Q₀ e U.val)).natDegree then (1:ℝ) else 0) +
          (if H < (sqfullPartK (longConductor π s₁ Q₁ f U.val)).natDegree then (1:ℝ) else 0)) := by
      apply expect_le_expect
      intro U _
      by_cases h0 : H < (sqfullPartK (longConductor π s₀ Q₀ e U.val)).natDegree <;>
        by_cases h1 : H < (sqfullPartK (longConductor π s₁ Q₁ f U.val)).natDegree <;> simp [h0,h1]
    _ ≤ _ := by
      rw [expect_add_distrib]
      exact add_le_add (compactLow_thick_row_mean hp hs₀ hQ₀ hk he hC₀ hsu₀ hku hHu hfit₀)
        (compactLow_thick_row_mean hp hs₁ hQ₁ hk hf hC₁ hsu₁ hku hHu hfit₁)

end
end SuperPolyChar2.Part63
