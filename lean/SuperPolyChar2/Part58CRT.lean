import SuperPolyChar2.Part33aSelberg1DApModQ
import SuperPolyChar2.Part46fSignedReduction

/-! # Part 58: exact two-divisor CRT on a monic layer -/
namespace SuperPolyChar2.Part58CRT
open Polynomial Finset Char2Chowla.Part27a1 Part46f
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {a c : K[X]} {n : ℕ}
attribute [local instance] fintypeMonicDegK

omit [Fintype K] in
theorem lcm_degree_le (ha : a.Monic) (hc : c.Monic) :
    (lcm a c).natDegree ≤ a.natDegree + c.natDegree := by
  rw [← natDegree_mul ha.ne_zero hc.ne_zero]
  exact natDegree_le_of_dvd (lcm_dvd_mul a c) (ha.mul hc).ne_zero

omit [Fintype K] in
theorem compatible_iff (h : K[X]) :
    gcd a c ∣ h ↔ ∃ f : K[X], a ∣ f ∧ c ∣ f + h := by
  constructor
  · intro hd
    obtain ⟨u,hu⟩ := (dvd_gcd (EuclideanDomain.gcd_dvd_left a c)
      (EuclideanDomain.gcd_dvd_right a c)).trans hd
    rw [EuclideanDomain.gcd_eq_gcd_ab] at hu
    refine ⟨a * (-(EuclideanDomain.gcdA a c * u)), dvd_mul_right _ _, ?_⟩
    exact ⟨EuclideanDomain.gcdB a c * u, by rw [hu]; ring⟩
  · rintro ⟨f,hf,hg⟩
    exact (dvd_add_right ((gcd_dvd_left a c).trans hf)).mp ((gcd_dvd_right a c).trans hg)

/-- The formula includes noncoprime moduli and the boundary where the
combined congruence has exactly one monic representative. -/
theorem card_pair_lcm (ha : a.Monic) (hc : c.Monic) (h : K[X])
    (hn : (lcm a c).natDegree ≤ n) :
    ((monics K n).filter (fun f => a ∣ f ∧ c ∣ f + h)).card =
      if gcd a c ∣ h then qK K ^ (n - (lcm a c).natDegree) else 0 := by
  by_cases hd : gcd a c ∣ h
  · rw [ite_eq_left hd]
    obtain ⟨r,har,hcr⟩ := (compatible_iff h).mp hd
    have hl : lcm a c ≠ 0 := ne_zero_of_dvd_ne_zero (ha.mul hc).ne_zero (lcm_dvd_mul a c)
    have hm := monic_normalize hl
    have hdn : (normalize (lcm a c)).natDegree ≤ n := by
      rwa [natDegree_normalize]
    have eq (f : K[X]) :
        (a ∣ f ∧ c ∣ f + h) ↔ normalize (lcm a c) ∣ 1 * f + -r := by
      rw [normalize_dvd_iff,one_mul,←sub_eq_add_neg]
      constructor
      · rintro ⟨hd₁,hd₂⟩
        apply _root_.lcm_dvd (dvd_sub hd₁ har)
        rw [show f-r = (f+h)-(r+h) by ring]
        exact dvd_sub hd₂ hcr
      · intro H
        refine ⟨(dvd_sub_left har).mp ((dvd_lcm_left a c).trans H), ?_⟩
        apply (dvd_sub_left hcr).mp
        rw [show f+h-(r+h) = f-r by ring]
        exact (dvd_lcm_right a c).trans H
    rw [monics,filter_image,card_image_of_injective _ Subtype.val_injective]
    have H := Part33a.card_monicDegK_ap_dvd (C := -r) hm isCoprime_one_left hdn
    rw [natDegree_normalize] at H
    refine Eq.trans (congrArg Finset.card (Finset.filter_congr ?_)) H
    exact fun f _ => eq f.1
  · rw [ite_eq_right hd,Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    exact fun f hf => hd ((compatible_iff h).mpr ⟨f,(mem_filter.mp hf).2⟩)

theorem card_pair (ha : a.Monic) (hc : c.Monic) (h : K[X])
    (hn : a.natDegree + c.natDegree ≤ n) :
    ((monics K n).filter (fun f => a ∣ f ∧ c ∣ f + h)).card =
      if gcd a c ∣ h then qK K ^ (n - (lcm a c).natDegree) else 0 :=
  card_pair_lcm ha hc h ((lcm_degree_le ha hc).trans hn)

theorem real_card_pair_eq (ha : a.Monic) (hc : c.Monic) (h : K[X])
    (hn : a.natDegree + c.natDegree ≤ n) :
    (((monics K n).filter (fun f => a ∣ f ∧ c ∣ f + h)).card : ℝ) =
      (qK K:ℝ)^n * (if gcd a c ∣ h then 1 / (qK K:ℝ)^(lcm a c).natDegree else 0) := by
  rw [card_pair ha hc h hn]
  split
  · rw [Nat.cast_pow,mul_one_div,eq_div_iff,←pow_add,
        Nat.sub_add_cancel ((lcm_degree_le ha hc).trans hn)]
    exact pow_ne_zero _ (by exact_mod_cast (Fintype.card_ne_zero (α:=K)))
  · simp

end SuperPolyChar2.Part58CRT
#print axioms SuperPolyChar2.Part58CRT.card_pair_lcm
#print axioms SuperPolyChar2.Part58CRT.real_card_pair_eq
