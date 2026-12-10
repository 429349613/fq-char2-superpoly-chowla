import SuperPolyChar2.Part46hSeparatedSums
import SuperPolyChar2.Part47dPrimeRemainder

/-! # The elementary comparison with squarefree shifts of semiprimes -/

namespace SuperPolyChar2.Part46o
open Finset Polynomial UniqueFactorizationMonoid Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46a Part46b Part46d Part46f Part46g Part46h Part47d
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]

/-- A finite local test on the shift of the product of two irreducibles,
with the smaller-degree factor enumerated first. -/
noncomputable def markedPairs (K : Type*) [Field K] [Fintype K] (n z : ℕ)
    (p : K[X] → Prop) : ℕ :=
  ∑ d ∈ Icc z (n/2), (((monicIrredFinsetK K d) ×ˢ
    (monicIrredFinsetK K (n-d))).filter (fun b => p (b.1*b.2))).card

private theorem counted_strip {n z : ℕ} (hz : 1≤z) (p : K[X] → Prop) :
    ((stripPolynomials K n (z-1)).filter p).card ≤ markedPairs K n z p := by
  classical
  let T (d : ℕ) := ((monicIrredFinsetK K d) ×ˢ (monicIrredFinsetK K (n-d))).filter
    (fun b => p (b.1*b.2))
  have hs : (stripPolynomials K n (z-1)).filter p ⊆
      (Icc z (n/2)).biUnion (fun d => (T d).image (fun b => b.1*b.2)) := by
    intro F hF
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hF
    obtain ⟨d,hd,R⟩ := mem_biUnion.mp h₁
    obtain ⟨b,hb,hF⟩ := mem_image.mp R
    refine mem_biUnion.mpr ⟨d,?_,mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hF ▸ h₂⟩,hF⟩⟩
    simpa [show z-1+1=z by omega] using hd
  exact (card_le_card hs).trans (card_biUnion_le.trans
    (sum_le_sum fun _ _ => card_image_le))

omit [Fintype K] in
private theorem rough_count {F : K[X]} {z : ℕ} (h : Rough z F) :
    (normalizedFactors F).card*z ≤ F.natDegree := by
  have mem : ∀ x ∈ (normalizedFactors F).map natDegree, z ≤ x := by
    intro x hx
    obtain ⟨P,hP,rfl⟩ := Multiset.mem_map.mp hx
    exact h P hP
  simpa only [Multiset.card_map,nsmul_eq_mul,Nat.cast_id,sum_natDegree_normalizedFactors]
    using Multiset.card_nsmul_le_sum mem

/-- Only semiprimes whose shifted weight is nonzero need be counted.
This keeps the local squarefree density in the Möbius sign estimate. -/
theorem rough_prime_bound [CharP K 2] (f : K[X] → ℤ) (hf : ∀ x, |f x|≤1)
    (h : K[X]) (p : K[X] → Prop) (hp : ∀ F, f (F+h)≠0 → p F)
    {n z g : ℕ} (hz : 1≤z) (hn : n=3*z+g) (h4 : n<4*z) :
    |∑ P ∈ monicIrredFinsetK K n, f (P+h)| ≤
      |baseRough f h n z| + markedPairs K n z p + orderedTriprimes K z g := by
  classical
  let M := monics K n
  let V := M.filter fun F => Rough z F ∧ ¬ Irreducible F ∧ f (F+h) ≠ 0
  have cover : V ⊆ ((stripPolynomials K n (z-1)).filter p) ∪ tripleSupport K z g := by
    intro F hF
    obtain ⟨hM,hr,hI,hf'⟩ := mem_filter.mp hF
    obtain ⟨hm,hd⟩ := Part46h1.mem_monic_layer.mp hM
    have hnz := hm.ne_zero
    have degsum := rough_count hr
    have hcnt : (normalizedFactors F).card ≤ 3 := by
      by_contra! high
      have H := Nat.mul_le_mul_right z high
      omega
    have hpos : 0 < (normalizedFactors F).card := by
      by_contra! no
      have hempty := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero no)
      have he := sum_natDegree_normalizedFactors F
      rw [hempty] at he
      simp at he
      omega
    have hone : (normalizedFactors F).card ≠ 1 := by
      intro h₁
      obtain ⟨P, he⟩ := Multiset.card_eq_one.mp h₁
      have hP : P ∈ normalizedFactors F := by simp [he]
      have assoc := prod_normalizedFactors hnz
      rw [he,Multiset.prod_singleton] at assoc
      exact hI (assoc.irreducible_iff.mp (irreducible_of_normalized_factor _ hP))
    by_cases h₂ : (normalizedFactors F).card=2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_stripPolynomials.mpr
        ⟨hm,hd,h₂,(show z-1+1=z by omega) ▸ hr⟩,hp F hf'⟩)
    · exact mem_union_right _ (rough_three_mem hm (hd.trans hn) hr (by omega))
  have hcard := (card_le_card cover).trans (card_union_le ..)
  have full : baseRough f h n z =
      (∑ P ∈ monicIrredFinsetK K n, f (P+h)) + ∑ F ∈ V, f (F+h) := by
    change (∑ F ∈ M, roughIndicator z F*f (F+h)) = _
    have he : M.filter Irreducible = monicIrredFinsetK K n := rfl
    rw [← he]
    unfold V
    rw [sum_filter,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro F hF
    by_cases ir : Irreducible F
    · have hr : Rough z F := by
        intro P hP
        obtain ⟨hm,hd⟩ := Part46h1.mem_monic_layer.mp hF
        rw [normalizedFactors_irreducible ir,Multiset.mem_singleton] at hP
        rw [hP,natDegree_normalize,hd];omega
      simp [roughIndicator,ir,hr]
    · by_cases hr : Rough z F <;> by_cases h0 : f (F+h)=0 <;> simp [roughIndicator,ir,hr,h0]
  have H := abs_sub (baseRough f h n z) (∑ F ∈ V, f (F+h))
  have err : |∑ F ∈ V, f (F+h)| ≤ (V.card : ℤ) :=
    (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun F _ => hf (F+h)).trans_eq (by simp))
  have count : V.card ≤ markedPairs K n z p + orderedTriprimes K z g :=
    hcard.trans (Nat.add_le_add (counted_strip hz p) (triple_support_card (K:=K) z g))
  rw [full,add_sub_cancel_right] at H
  rw [← full] at H
  linarith only [H,err,(by exact_mod_cast count : (V.card:ℤ) ≤
    (markedPairs K n z p:ℤ)+(orderedTriprimes K z g:ℤ))]

end SuperPolyChar2.Part46o
