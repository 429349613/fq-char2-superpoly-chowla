import SuperPolyChar2.Part62Cells
import SuperPolyChar2.Part62CRTClass

/-!
# Exact change of variables inside one common-divisor class

Fix the second modulus g Y and impose that the first one Z B has exact
common divisor g with it. Writing Z B = g X removes precisely gcd(Z,g)
from the divisibility condition on X. All multiplicities are retained.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Part46f Part46h1
open scoped Classical Topology
noncomputable section

theorem group_screen_mul {Z g : Pol} (hg : g.Monic) :
    gcd Z g * screenQuot Z g = Z :=
  EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_right hg.ne_zero) (gcd_dvd_left Z g)

theorem group_screen_monic {Z g : Pol} (hz : Z.Monic) (hg : g.Monic) :
    (screenQuot Z g).Monic := by
  have hm : (gcd Z g).Monic :=
    (normalize_eq_self_iff_monic (gcd_ne_zero_of_right hg.ne_zero)).mp (_root_.normalize_gcd _ _)
  apply Monic.of_mul_monic_left hm
  rw [group_screen_mul hg]
  exact hz

theorem group_screen_le {Z g : Pol} (hz : Z.Monic) (hg : g.Monic) :
    (screenQuot Z g).natDegree ≤ Z.natDegree := by
  have h : screenQuot Z g ∣ Z := ⟨gcd Z g, by rw [mul_comm, group_screen_mul hg]⟩
  exact natDegree_le_of_dvd h hz.ne_zero

/-- The two quotients by the gcd are coprime even for nonsquarefree data. -/
theorem group_screen_dvd {Z g : Pol} (hg : g.Monic) (X₁ : Pol) :
    screenQuot Z g ∣ X₁ ↔ Z ∣ g*X₁ := by
  have gn : gcd Z g ≠ 0 := gcd_ne_zero_of_right hg.ne_zero
  have he : gcd Z g * (g / gcd Z g) = g :=
    EuclideanDomain.mul_div_cancel' gn (gcd_dvd_right Z g)
  have cop : IsCoprime (screenQuot Z g) (g / gcd Z g) :=
    isCoprime_div_gcd_div_gcd hg.ne_zero
  have div : Z ∣ g*X₁ ↔ screenQuot Z g ∣ g / gcd Z g * X₁ := by
    conv_rhs => rw [← mul_dvd_mul_iff_left gn, group_screen_mul hg, ← mul_assoc, he]
  rw [div]
  exact ⟨fun h => dvd_mul_of_dvd_right h _, cop.dvd_of_dvd_mul_left⟩

theorem group_gcd_iff {g Y : Pol} (hg : g.Monic) (hy : Y.Monic) (X₁ : Pol) :
    gcd (g*X₁) (g*Y) = g ↔ IsCoprime X₁ Y := by
  constructor
  · intro h
    have cop := isCoprime_div_gcd_div_gcd (p:=g*X₁) (hg.mul hy).ne_zero
    rw [h, mul_comm g X₁, mul_comm g Y, mul_div_cancel_right₀ _ hg.ne_zero,
      mul_div_cancel_right₀ _ hg.ne_zero] at cop
    exact cop
  · intro cop
    exact dvd_antisymm_of_normalize_eq (_root_.normalize_gcd _ _)
      ((normalize_eq_self_iff_monic hg.ne_zero).mpr hg) (crt_gcd_pair_dvd cop)
      (dvd_gcd (dvd_mul_right g X₁) (dvd_mul_right g Y))

/-- Reindex a whole common-divisor class with any weight on its first modulus. -/
theorem group_reindex {b u : ℕ} {Z g Y : Pol} (hz : Z.Monic) (hg : g.Monic) (hy : Y.Monic)
    (hb : b+Z.natDegree = g.natDegree+u) (f : Pol → ℝ) :
    (∑ B ∈ monics K b, if gcd (Z*B) (g*Y) = g then f (Z*B) else 0) =
      ∑ X₁ ∈ monics K u, if screenQuot Z g ∣ X₁ ∧ IsCoprime X₁ Y then f (g*X₁) else 0 := by
  have factor {B : Pol} (e : gcd (Z*B) (g*Y) = g) : g * (Z*B / g) = Z*B := by
    apply EuclideanDomain.mul_div_cancel' hg.ne_zero
    exact e ▸ gcd_dvd_left (Z*B) (g*Y)
  rw [← sum_filter, ← sum_filter]
  refine sum_bij (fun B _ => Z*B / g) ?_ ?_ ?_ ?_
  · intro B hB
    obtain ⟨hb', he⟩ := mem_filter.mp hB
    obtain ⟨bm, bd⟩ := mem_monic_layer.mp hb'
    have hx : (Z*B / g).Monic := by
      apply Monic.of_mul_monic_left hg
      rw [factor he]
      exact hz.mul bm
    have hd := congrArg Polynomial.natDegree (factor he)
    rw [hg.natDegree_mul hx, hz.natDegree_mul bm, bd] at hd
    refine mem_filter.mpr ⟨mem_monic_layer.mpr ⟨hx, by omega⟩, ?_, ?_⟩
    · rw [group_screen_dvd hg, factor he]
      exact dvd_mul_right ..
    · rw [← group_gcd_iff hg hy, factor he]
      exact he
  · intro B hB C hC he
    apply mul_left_cancel₀ hz.ne_zero
    rw [← factor (mem_filter.mp hB).2, ← factor (mem_filter.mp hC).2, he]
  · intro X₁ hX
    obtain ⟨hx, hs, hc⟩ := mem_filter.mp hX
    obtain ⟨xm, xd⟩ := mem_monic_layer.mp hx
    obtain ⟨B, he⟩ := (group_screen_dvd hg X₁).mp hs
    have bm := Monic.of_mul_monic_left hz (he ▸ hg.mul xm)
    have bd := congrArg Polynomial.natDegree he
    rw [hg.natDegree_mul xm, hz.natDegree_mul bm, xd] at bd
    refine ⟨B, mem_filter.mpr ⟨mem_monic_layer.mpr ⟨bm, by omega⟩, ?_⟩, ?_⟩
    · rw [← he]
      exact (group_gcd_iff hg hy _).mpr hc
    · rw [← he, mul_comm g X₁, mul_div_cancel_right₀ _ hg.ne_zero]
  · intro B hB
    rw [factor (mem_filter.mp hB).2]

end
end SuperPolyChar2.Part62
