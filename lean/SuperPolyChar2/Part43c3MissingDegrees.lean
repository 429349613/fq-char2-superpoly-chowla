import SuperPolyChar2.Part43c2NaturalDenominator

/-! # Counting natural almost primes with no prime factor in a degree window -/

namespace SuperPolyChar2.Part43c

open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A SuperPolyChar2.Part32c
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]

noncomputable def missing (K : Type*) [Field K] [Fintype K] (s n lo hi : ℕ) : Finset K[X] :=
  (layer K n s).filter (fun F => ∀ P ∈ irredSuppK F, P.natDegree ∉ Icc lo hi)

omit [Fintype K] in
private theorem enumerate_factors {F : K[X]} (hm : F.Monic) {s : ℕ} (hs : bigOmega F=s) :
    ∃ p : Fin s → K[X], (∀ i, p i ∈ irredSuppK F) ∧ ∏ i,p i=F := by
  classical
  let l := (normalizedFactors F).toList
  have hl : l.length=s := (Multiset.length_toList _).trans hs
  rw [← hl]
  refine ⟨l.get,?_,?_⟩
  · intro i
    apply Multiset.mem_toFinset.mpr
    exact Multiset.mem_toList.mp (List.get_mem l i)
  · rw [← Fin.prod_ofFn,List.ofFn_get]
    simpa only [← Multiset.prod_coe,Multiset.coe_toList,l] using prod_normalizedFactors_monic hm

theorem missing_le_completions {s n lo hi : ℕ} (hshort : (s+1)*lo<n) :
    (missing K (s+1) n lo hi).card ≤
      (completions s n (primeRange K (Icc 1 (lo-1) ∪ Icc (hi+1) n)) (Icc (hi+1) n)).card := by
  classical
  let S := primeRange K (Icc 1 (lo-1) ∪ Icc (hi+1) n)
  let U := completions s n S (Icc (hi+1) n)
  have himg : missing K (s+1) n lo hi ⊆ U.image completedProduct := by
    intro F hF
    obtain ⟨hl,hnone⟩ := mem_filter.mp hF
    obtain ⟨hm,hn,hΩ⟩ := mem_layer.mp hl
    obtain ⟨p,hp,hprod⟩ := enumerate_factors hm hΩ
    have hpd : ∑ i,(p i).natDegree = n := by
      rw [← hn,← hprod,Polynomial.natDegree_prod_of_monic _ _ (fun i _ => monic_of_mem_irredSuppK (hp i))]
    obtain ⟨i,hiP⟩ : ∃ i, hi<(p i).natDegree := by
      by_contra! hall
      have hh (i) : (p i).natDegree ≤ lo := by
        have h := hnone _ (hp i)
        have := hall i
        rw [mem_Icc] at h
        omega
      have hx := Finset.sum_le_sum (s:=univ) (fun i _ => hh i)
      rw [hpd] at hx
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hx
      exact (not_le_of_gt hshort) (by simpa using hx)
    let Q := p i
    have hQm : Q.Monic := monic_of_mem_irredSuppK (hp i)
    have hQpr : Prime Q := prime_of_mem_irredSuppK (hp i)
    have hdiv : Q ∣ F := dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (hp i))
    obtain ⟨G,hG⟩ := hdiv
    have hGm := Polynomial.Monic.of_mul_monic_left hQm (hG ▸ hm)
    have hfactors : normalizedFactors F = {Q}+normalizedFactors G := by
      rw [hG,normalizedFactors_mul hQm.ne_zero hGm.ne_zero,normalizedFactors_irreducible hQpr.irreducible,
        hQm.normalize_eq_self]
    have hΩG : bigOmega G=s := by
      unfold bigOmega at hΩ ⊢
      rw [hfactors,Multiset.card_add,Multiset.card_singleton] at hΩ
      omega
    obtain ⟨v,hv,hvG⟩ := enumerate_factors hGm hΩG
    have hFg (j) : v j ∈ irredSuppK F := by
      apply Multiset.mem_toFinset.mpr
      rw [hfactors]
      exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_toFinset.mp (hv j)))
    have hpS (j) : v j ∈ S := by
      have hp' := prime_of_mem_irredSuppK (hFg j)
      have hvm := monic_of_mem_irredSuppK (hFg j)
      apply mem_primeRange.mpr ⟨hvm,hp'.irreducible,?_⟩
      have hbound := Polynomial.natDegree_le_of_dvd (dvd_of_mem_normalizedFactors
        (Multiset.mem_toFinset.mp (hFg j))) hm.ne_zero
      have hpos := hp'.irreducible.natDegree_pos
      have he := hnone _ (hFg j)
      rw [mem_Icc] at he
      rw [mem_union,mem_Icc,mem_Icc]
      omega
    have hsum : prefixDegree v=G.natDegree := by
      rw [←hvG, Polynomial.natDegree_prod_of_monic _ _ (fun j _ => monic_of_mem_irredSuppK (hv j))]
      rfl
    have hd : Q.natDegree+G.natDegree=n := by
      rw [←hn,hG,Polynomial.natDegree_mul hQm.ne_zero hGm.ne_zero]
    refine mem_image.mpr ⟨⟨v,Q⟩,mem_completions.mpr ⟨hpS,hQm,hQpr.irreducible,by omega,
      mem_Icc.mpr ⟨by change hi < Q.natDegree at hiP; omega,by omega⟩⟩,?_⟩
    change Q * ∏ j,v j = F
    rw [hvG,←hG]
  exact (card_le_card himg).trans card_image_le

/-- In every completion the last prime degree exceeds the upper endpoint;
all earlier factors can be summed independently by their reciprocal norms. -/
theorem completions_upper [CharP K 2] {s n hi : ℕ} (S : Finset K[X]) :
    (hi+1:ℝ)*((completions s n S (Icc (hi+1) n)).card:ℝ) ≤
      (qK K:ℝ)^n*(primeMass S)^s := by
  classical
  have hq := qK_cast_pos (K:=K)
  rw [completions,card_sigma,Nat.cast_sum,Finset.mul_sum,←prefix_mass,Finset.mul_sum]
  refine Finset.sum_le_sum (fun p _ => ?_)
  split_ifs with hd
  · have hr := mem_Icc.mp hd
    let d := n-prefixDegree p
    have hd' : 1≤d := by dsimp [d]; omega
    have he : d+prefixDegree p=n := by dsimp [d]; omega
    have hI : (d:ℝ)*(Iq K d:ℝ) ≤ (qK K:ℝ)^d := by exact_mod_cast Iq_upper_bound (K:=K) hd'
    change (hi+1:ℝ)*(Iq K d:ℝ) ≤ (qK K:ℝ)^n*(1/(qK K:ℝ)^(prefixDegree p))
    have hb : (hi+1:ℝ) ≤ d := by exact_mod_cast hr.1
    calc _ ≤ (qK K:ℝ)^d := (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)).trans hI
      _ = _ := by conv_rhs => rw [←he,pow_add]; field_simp
  · simp only [card_empty,Nat.cast_zero,mul_zero]
    positivity

theorem missing_mass_upper [CharP K 2] {n lo hi : ℕ} (hlo : 1≤lo) (hwin : lo≤hi) :
    primeMass (primeRange K (Icc 1 (lo-1) ∪ Icc (hi+1) n)) ≤
      Real.log lo+1+(n+1:ℝ)/(hi+1:ℝ) := by
  classical
  have hup (d : ℕ) (hd : 1≤d) : (Iq K d:ℝ)/(qK K:ℝ)^d ≤ 1/(d:ℝ) := by
    have hq := qK_cast_pos (K:=K)
    rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hd : (0:ℝ)<d),one_mul,mul_comm]
    exact_mod_cast Iq_upper_bound (K:=K) hd
  have dis : Disjoint (Icc 1 (lo-1)) (Icc (hi+1) n) := by
    apply disjoint_left.mpr
    intro i h1 h2
    have ha := (mem_Icc.mp h1).2
    have hb := (mem_Icc.mp h2).1
    omega
  rw [primeMass_range,Finset.sum_union dis]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∑ i ∈ Icc 1 (lo-1), (1:ℝ)/i := sum_le_sum (fun i hi => hup i (mem_Icc.mp hi).1)
         _ ≤ ∑ i ∈ Icc 1 lo, (1:ℝ)/i := sum_le_sum_of_subset_of_nonneg
              (fun i hi => mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans (Nat.sub_le ..)⟩)
              (fun _ _ _ => by positivity)
         _ ≤ _ := by simpa using (sum_inv_Icc_le_log (a:=1) (b:=lo) (by decide) hlo)
  · calc _ ≤ ∑ _i ∈ Icc (hi+1) n, (1:ℝ)/(hi+1:ℝ) := by
          apply sum_le_sum
          intro i hi'
          have h := (mem_Icc.mp hi').1
          exact (hup i (by omega)).trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h))
         _ ≤ _ := by
            simp only [sum_const,nsmul_eq_mul]
            have h : ((Icc (hi+1) n).card:ℝ) ≤ n+1 := by
              exact_mod_cast (show (Icc (hi+1) n).card ≤ n+1 by rw [Nat.card_Icc]; omega)
            simpa only [mul_one_div] using mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ)≤1/(hi+1:ℝ))

/-- Finite count for the omitted part of a degree window. -/
theorem missing_upper_finite [CharP K 2] {s n lo hi : ℕ}
    (hshort : (s+1)*lo<n) (hlo : 1≤lo) (hwin : lo≤hi) :
    (hi+1:ℝ)*((missing K (s+1) n lo hi).card:ℝ) ≤
      (qK K:ℝ)^n*(Real.log lo+1+(n+1:ℝ)/(hi+1:ℝ))^s := by
  let S := primeRange K (Icc 1 (lo-1) ∪ Icc (hi+1) n)
  have hcard := missing_le_completions (K:=K) (hi:=hi) hshort
  have hzero : 0≤primeMass S := sum_nonneg (fun _ _ => by positivity)
  have hpow := pow_le_pow_left₀ hzero (missing_mass_upper (K:=K) (n:=n) hlo hwin) s
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)).trans
    ((completions_upper (s:=s) (n:=n) (hi:=hi) S).trans (mul_le_mul_of_nonneg_left hpow (by positivity)))

end SuperPolyChar2.Part43c
