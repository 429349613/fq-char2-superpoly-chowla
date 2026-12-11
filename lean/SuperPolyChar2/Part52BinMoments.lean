import SuperPolyChar2.Part52ProductEnvelope
import SuperPolyChar2.Part46iSmallPrimeSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Exact Bernoulli moments for a Bonferroni bin -/
namespace SuperPolyChar2.Part52BinMoments

open Finset
open scoped Classical

noncomputable def bernoulliMass {ι : Type*} (s A : Finset ι) (p : ι→ℝ) : ℝ :=
  (∏ i ∈ A, p i)*(∏ i ∈ (s \ A), (1-p i))

theorem total_mass {ι : Type*} (s : Finset ι) (p : ι→ℝ) :
    ∑ A∈s.powerset,bernoulliMass s A p = 1 := by
  classical
  unfold bernoulliMass
  rw [←Finset.prod_add]
  simp

/-- The monomial of local divisibility indicators has expectation
exactly the product of the specified probabilities. -/
theorem containment_moment {ι : Type*} {s U : Finset ι} (hu : U⊆s) (p : ι→ℝ) :
    ∑ A∈s.powerset.filter (fun A => U⊆A),bernoulliMass s A p = ∏ i∈U,p i := by
  classical
  have eq :
      (∑ A∈s.powerset.filter (fun A => U⊆A),bernoulliMass s A p) =
      ∑ V∈(s\U).powerset, (∏ i∈U,p i)*bernoulliMass (s\U) V p := by
    refine sum_bij' (fun A _ => A\U) (fun V _ => U∪V) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      have aS := mem_powerset.mp (mem_filter.mp hA).1
      apply mem_powerset.mpr
      intro x hx
      exact mem_sdiff.mpr ⟨aS (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    · intro V hV
      have vs := mem_powerset.mp hV
      exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset hu (vs.trans sdiff_subset)),
        subset_union_left⟩
    · intro A hA
      have ua := (mem_filter.mp hA).2
      ext x
      simp only [mem_union,mem_sdiff]
      exact ⟨fun H => H.elim (fun g => ua g) And.left,fun H => by
        by_cases h : x∈U
        · exact Or.inl h
        · exact Or.inr ⟨H,h⟩⟩
    · intro V hV
      have vs := mem_powerset.mp hV
      ext x
      simp only [mem_sdiff,mem_union]
      constructor
      · rintro ⟨hu|hv,hn⟩
        · exact (hn hu).elim
        · exact hv
      · intro hv
        exact ⟨Or.inr hv,(mem_sdiff.mp (vs hv)).2⟩
    · intro A hA
      have ua := (mem_filter.mp hA).2
      have e : (s \ U) \ (A \ U) = s \ A := by
        ext x
        simp only [mem_sdiff]
        constructor
        · rintro ⟨⟨hs,nu⟩,na⟩
          exact ⟨hs,fun ha => na ⟨ha,nu⟩⟩
        · rintro ⟨hs,na⟩
          exact ⟨⟨hs,fun hu => na (ua hu)⟩,fun hc => na hc.1⟩
      unfold bernoulliMass
      rw [e,←mul_assoc,←prod_union (disjoint_sdiff : Disjoint U (A\U))]
      have ue : U ∪ (A \ U)=A := by
        ext i
        simp only [mem_union,mem_sdiff]
        exact ⟨fun H => H.elim (fun h => ua h) And.left,fun H => by tauto⟩
      rw [ue]
  rw [eq,←mul_sum,total_mass,mul_one]

/-- The expected kth binomial count is exactly the kth elementary
symmetric polynomial of the local probabilities. -/
theorem binomial_moment {ι : Type*} (s : Finset ι) (p : ι→ℝ) (k : ℕ) :
    (∑ A ∈ s.powerset, bernoulliMass s A p*(A.card.choose k:ℝ)) =
      ∑ U ∈ s.powersetCard k, ∏ i∈U,p i := by
  classical
  calc
    _ = ∑ A ∈ s.powerset, ∑ U ∈ s.powersetCard k,
          if U⊆A then bernoulliMass s A p else 0 := by
      apply sum_congr rfl
      intro A hA
      have eq : (s.powersetCard k).filter (fun U => U⊆A) = A.powersetCard k := by
        ext U
        simp only [mem_filter,mem_powersetCard]
        constructor
        · rintro ⟨⟨_,hc⟩,hu⟩
          exact ⟨hu,hc⟩
        · rintro ⟨hu,hc⟩
          exact ⟨⟨hu.trans (mem_powerset.mp hA),hc⟩,hu⟩
      rw [←sum_filter,eq,sum_const,nsmul_eq_mul,card_powersetCard,mul_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro U hU
      rw [←sum_filter]
      exact containment_moment (mem_powersetCard.mp hU).1 p

/-- The model expectation of the pointwise binomial gap in the
Bonferroni bracket is bounded by the corresponding factorial moment. -/
theorem model_gap_bound {ι : Type*} (s : Finset ι) (p : ι→ℝ)
    (h0 : ∀ i, 0≤p i) (k : ℕ) :
    (∑ A ∈ s.powerset, bernoulliMass s A p*(A.card.choose k:ℝ)) ≤
      (∑ i ∈ s,p i)^k/(k.factorial:ℝ) := by
  rw [binomial_moment]
  apply (le_div_iff₀ (by positivity : 0<(k.factorial:ℝ))).mpr
  rw [mul_comm]
  exact Part46i.subset_moment s p h0 k

noncomputable def binLower (v k : ℕ) : ℝ :=
  ∑ j∈range (2*k+2),(-1:ℝ)^j*(v.choose j:ℝ)

noncomputable def binUpper (v k : ℕ) : ℝ :=
  ∑ j∈range (2*k+3),(-1:ℝ)^j*(v.choose j:ℝ)

noncomputable def expect {ι : Type*} (s : Finset ι) (p : ι→ℝ) (f : ℕ→ℝ) : ℝ :=
  ∑ A∈s.powerset,bernoulliMass s A p*f A.card

/-- The actual upper and lower one-bin expansions bracket the product
law, and their expectation gap is bounded by the upper truncation
order's factorial moment. -/
theorem bin_model_spec {ι : Type*} (s : Finset ι) (p : ι→ℝ) (k : ℕ)
    (p0 : ∀ i, 0≤p i) (p1 : ∀ i∈s, p i≤1) :
    expect s p (fun v => binLower v k) ≤ (∏ i∈s, (1-p i)) ∧
    (∏ i∈s, (1-p i)) ≤ expect s p (fun v => binUpper v k) ∧
    expect s p (fun v => binUpper v k)-expect s p (fun v => binLower v k) ≤
      (∑ i∈s,p i)^(2*k+2)/(((2*k+2).factorial):ℝ) := by
  classical
  have non (A) (hA : A∈s.powerset) : 0≤bernoulliMass s A p := by
    unfold bernoulliMass
    exact mul_nonneg (prod_nonneg (fun i _ => p0 i))
      (prod_nonneg (fun i hi => sub_nonneg.mpr (p1 i (mem_sdiff.mp hi).1)))
  have mz : expect s p (fun v => if v=0 then 1 else 0) = ∏ i∈s,(1-p i) := by
    unfold expect
    rw [sum_eq_single (∅ : Finset ι)]
    · simp [bernoulliMass]
    · intro A _ hA
      simp [card_eq_zero,hA]
    · simp
  have spec (A : Finset ι) := Part52ProductEnvelope.bonferroni_bin A.card k
  refine ⟨?_,?_,?_⟩
  · rw [←mz]
    apply sum_le_sum
    intro A hA
    exact mul_le_mul_of_nonneg_left (spec A).1 (non A hA)
  · rw [←mz]
    apply sum_le_sum
    intro A hA
    exact mul_le_mul_of_nonneg_left (spec A).2.1 (non A hA)
  · unfold expect
    rw [←sum_sub_distrib]
    simp_rw [←mul_sub]
    have H (A : Finset ι) : binUpper A.card k-binLower A.card k=(A.card.choose (2*k+2):ℝ) :=
      (spec A).2.2
    simp_rw [H]
    exact model_gap_bound s p p0 (2*k+2)

/-- For dyadic bins of uniformly bounded local mass, the total
relative gap is geometrically small in the starting truncation depth. -/
theorem dyadic_model_gap {ι : Type*} (J : Finset ℕ) (bins : ℕ→Finset ι)
    (p : ι→ℝ) (k : ℕ) {C : ℝ} (C0 : 0≤C) (p0 : ∀ i, 0≤p i)
    (half : ∀ j∈J, ∀ i∈bins j, p i≤1/2)
    (mass : ∀ j∈J, (∑ i∈bins j,p i)≤C) :
    let L j := expect (bins j) p (fun v => binLower v (k+j))
    let U j := expect (bins j) p (fun v => binUpper v (k+j))
    let V j := ∏ i∈bins j,(1-p i)
    let E := (4/3:ℝ)*Real.exp (4*C)*(1/2:ℝ)^(2*k+2)
    (∏ j∈J,V j) ≤ Part52ProductEnvelope.upper J U ∧
    Part52ProductEnvelope.gap J L U ≤
      (∏ j∈J,V j)*Real.exp E*E := by
  classical
  intro L U V E
  let ε (j : ℕ) := Real.exp (4*C)*(1/2:ℝ)^(2*(k+j)+2)
  have Vlo (j) (hj : j∈J) : Real.exp (-2*C) ≤ V j := by
    have H := (Part52ProductEnvelope.log_product_bracket (bins j) p (half j hj)).1
    apply le_trans _ H
    apply Real.exp_le_exp.mpr
    have hsq : (∑ i∈bins j,(p i)^2) ≤ (1/2:ℝ)*∑ i∈bins j,p i := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have he := mul_nonneg (p0 i) (sub_nonneg.mpr (half j hj i hi))
      nlinarith only [he]
    linarith only [hsq,mass j hj]
  have V0 (j) (hj : j∈J) : 0≤V j := (Real.exp_pos _).le.trans (Vlo j hj)
  have bin (j) (hj : j∈J) := bin_model_spec (bins j) p (k+j) p0
    (fun i hi => (half j hj i hi).trans (by norm_num))
  have rel (j) (hj : j∈J) : U j-L j≤ε j*V j := by
    have eu : U j-L j ≤ C^(2*(k+j)+2)/(((2*(k+j)+2).factorial):ℝ) := by
      apply (bin j hj).2.2.trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (sum_nonneg fun i _ => p0 i) (mass j hj) _
    let M := 2*(k+j)+2
    have he := Real.pow_div_factorial_le_exp (2*C) (by positivity) M
    have hn : (C^M/(M.factorial:ℝ)) ≤ Real.exp (2*C)*(1/2:ℝ)^M := by
      have hp := mul_le_mul_of_nonneg_right he (by positivity : 0≤(1/2:ℝ)^M)
      rw [mul_pow] at hp
      have e : ((2:ℝ)^M*C^M/(M.factorial:ℝ))*(1/2:ℝ)^M =
          C^M/(M.factorial:ℝ) := by
        rw [div_mul_eq_mul_div, mul_right_comm,←mul_pow]
        norm_num
      rwa [e] at hp
    apply eu.trans (hn.trans _)
    have rhs : Real.exp (2*C)*(1/2:ℝ)^M = ε j*Real.exp (-2*C) := by
      dsimp [ε,M]
      rw [mul_right_comm,←Real.exp_add,show 4*C+(-2*C)=2*C by ring]
    rw [rhs]
    exact mul_le_mul_of_nonneg_left (Vlo j hj) (by positivity)
  have hε (j) : 0≤ε j := by dsimp [ε]; positivity
  have esum : ∑ j∈J,ε j≤E := by
    have e (j) : ε j = (Real.exp (4*C)*(1/2:ℝ)^(2*k+2))*(1/4:ℝ)^j := by
      dsimp [ε]
      rw [show 2*(k+j)+2=(2*k+2)+2*j by omega,pow_add,pow_mul]
      norm_num [mul_assoc]
    simp_rw [e,←mul_sum]
    have hgeo : (∑ j∈J,(1/4:ℝ)^j)≤4/3 := by
      have H := (hasSum_geometric_of_lt_one (by norm_num : 0≤(1/4:ℝ))
        (by norm_num : (1/4:ℝ)<1))
      have hh := H.summable.sum_le_tsum J (fun _ _ => by positivity)
      rw [H.tsum_eq] at hh
      norm_num at hh ⊢
      exact hh
    dsimp [E]
    rw [show (4/3:ℝ)*Real.exp (4*C)*(1/2:ℝ)^(2*k+2) =
      (Real.exp (4*C)*(1/2:ℝ)^(2*k+2))*(4/3) by ring]
    exact mul_le_mul_of_nonneg_left hgeo (by positivity)
  have bracket := Part52ProductEnvelope.relative_gap J L V U ε V0
    (fun j hj => (bin j hj).1) (fun j hj => (bin j hj).2.1) (fun j _ => hε j) rel
  refine ⟨prod_le_prod₀ V0 (fun j hj => (bin j hj).2.1), bracket.2.trans ?_⟩
  have non : 0≤∏ j∈J,V j := prod_nonneg V0
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr esum) non)
    esum (sum_nonneg fun j _ => hε j) (by positivity)

/-- Exact polynomial coefficients of the one-bin model expectation. -/
theorem alternating_expectation {ι : Type*} (s : Finset ι) (p : ι→ℝ) (k : ℕ) :
    expect s p (fun v => ∑ j∈range k,(-1:ℝ)^j*(v.choose j:ℝ)) =
      ∑ A∈s.powerset,(if A.card<k then (-1:ℝ)^A.card else 0)*(∏ i∈A,p i) := by
  classical
  let F := s.powerset.filter (fun A => A.card<k)
  let weight (A : Finset ι) := (-1:ℝ)^A.card*(∏ i∈A,p i)
  have map (A : Finset ι) (hA : A∈F) : A.card ∈ range k :=
    mem_range.mpr (mem_filter.mp hA).2
  have hs : (∑ A∈s.powerset,(if A.card<k then (-1:ℝ)^A.card else 0)*(∏ i∈A,p i))
      = ∑ A∈F,weight A := by
    simp only [F,sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases h : A.card<k <;> simp [h,weight]
  rw [hs,←sum_fiberwise_of_maps_to (t:=range k) map]
  unfold expect
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have sub : (F.filter (fun A => A.card=j))=s.powersetCard j := by
    ext A
    simp only [F,mem_filter,mem_powerset,mem_powersetCard]
    constructor
    · rintro ⟨⟨ha,_⟩,hd⟩
      exact ⟨ha,hd⟩
    · rintro ⟨ha,hd⟩
      exact ⟨⟨ha,hd ▸ mem_range.mp hj⟩,hd⟩
  rw [sub]
  calc
    _ = (-1:ℝ)^j * ∑ A∈s.powerset, bernoulliMass s A p*(A.card.choose j:ℝ) := by
      rw [mul_sum]; apply sum_congr rfl; intro _ _; ring
    _ = (-1:ℝ)^j * ∑ A∈s.powersetCard j, ∏ i∈A,p i := by rw [binomial_moment]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro A hA
      simp only [weight,(mem_powersetCard.mp hA).2]

end SuperPolyChar2.Part52BinMoments

#print axioms SuperPolyChar2.Part52BinMoments.total_mass
#print axioms SuperPolyChar2.Part52BinMoments.containment_moment
#print axioms SuperPolyChar2.Part52BinMoments.binomial_moment
#print axioms SuperPolyChar2.Part52BinMoments.model_gap_bound
#print axioms SuperPolyChar2.Part52BinMoments.bin_model_spec
#print axioms SuperPolyChar2.Part52BinMoments.dyadic_model_gap
#print axioms SuperPolyChar2.Part52BinMoments.alternating_expectation
