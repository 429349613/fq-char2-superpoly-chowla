import SuperPolyChar2.Part52BinExpansion
import SuperPolyChar2.Part52BinMoments
import SuperPolyChar2.Part52DyadicModel
import Char2Chowla.Part27b2CSplitAndRegimesFq
import SuperPolyChar2.Part48eTotientCofactors

/-! # Common coefficients for the actual and model dyadic sieve -/
namespace SuperPolyChar2.Part52DyadicCoefficients

open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open Part52BinExpansion Part52BinMoments Part52DyadicModel Part52LocalDensity
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]

noncomputable def term {ι : Type*} (c : ℕ) (A : Finset ι) : ℝ :=
  if A.card<c then (-1:ℝ)^A.card else 0

noncomputable def coeff (h : K[X]) (z : ℕ) (c : ℕ→ℕ) (A : Finset K[X]) : ℝ :=
  ∏ j∈range (z+1),term (c j) (A∩bin h z j)

noncomputable def actual (h : K[X]) (z : ℕ) (c : ℕ→ℕ) (G : K[X]) : ℝ :=
  ∏ j∈range (z+1), ∑ i∈range (c j),
    (-1:ℝ)^i * (((bin h z j).filter (·∣G)).card.choose i:ℝ)

noncomputable def model (h : K[X]) (z : ℕ) (c : ℕ→ℕ) : ℝ :=
  ∏ j∈range (z+1), expect (bin h z j) badProbability
    (fun v => ∑ i∈range (c j), (-1:ℝ)^i * (v.choose i:ℝ))

theorem actual_expansion (h : K[X]) (z : ℕ) (c : ℕ→ℕ) (G : K[X]) :
    actual h z c G =
      ∑ A∈(densityPrimes h z).powerset,
        if (∏ P∈A,P)∣G then coeff h z c A else 0 := by
  classical
  let E := (densityPrimes h z).filter (·∣G)
  have e (j : ℕ) :
      (∑ i∈range (c j),(-1:ℝ)^i * (((bin h z j).filter (·∣G)).card.choose i:ℝ)) =
      ∑ A∈(bin h z j).powerset, if A⊆E then term (c j) A else 0 := by
    have eq : (bin h z j).filter (·∣G) = bin h z j ∩ E := by
      ext P
      simp only [E,bin,mem_filter,mem_inter]
      tauto
    rw [eq]
    refine (alternating_event_expansion (bin h z j) E (c j)).trans ?_
    apply sum_congr rfl
    intro A _
    by_cases ha : A⊆E <;> simp [ha,term]
  unfold actual
  simp_rw [e]
  have H := expand_bin_events (range (z+1)) (bin h z)
      (fun i _ j _ hn => bins_disjoint h z hn) (fun j => term (c j)) E
  rw [bins_partition h z] at H
  refine H.trans ?_
  apply sum_congr rfl
  intro A hA
  have sA := mem_powerset.mp hA
  have iff : A⊆E ↔ (∏ P∈A,P)∣G := by
    have pm (P : K[X]) (hp : P∈A) : P.Monic ∧ Irreducible P := by
      obtain ⟨j,_,hP⟩ := mem_biUnion.mp (mem_filter.mp (sA hp)).1
      exact ⟨(mem_monicIrredFinsetK_iff.mp hP).1,(mem_monicIrredFinsetK_iff.mp hP).2.1⟩
    rw [prod_monic_primes_dvd_iff_K (fun P hp => (pm P hp).1)
      (fun P hp => (pm P hp).2.prime) G]
    exact ⟨fun hh P hp => (mem_filter.mp (hh hp)).2,
      fun hh P hp => mem_filter.mpr ⟨sA hp,hh P hp⟩⟩
  by_cases ha : A⊆E
  · simp [ha,iff.mp ha,coeff]
  · simp [ha,mt iff.mpr ha]

theorem model_expansion (h : K[X]) (z : ℕ) (c : ℕ→ℕ) :
    model h z c =
      ∑ A∈(densityPrimes h z).powerset, coeff h z c A*(∏ P∈A,badProbability P) := by
  classical
  unfold model
  simp_rw [alternating_expectation]
  have H := expand_bin_moments (range (z+1)) (bin h z)
    (fun i _ j _ hn => bins_disjoint h z hn) (fun j => term (c j)) badProbability
  rw [bins_partition h z] at H
  exact H

theorem coeff_le_one (h : K[X]) (z : ℕ) (c : ℕ→ℕ) (A : Finset K[X]) :
    |coeff h z c A|≤1 := by
  classical
  unfold coeff
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _j∈range (z+1),(1:ℝ) := by
      apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro j _
      unfold term
      split_ifs <;> simp [abs_pow]
    _ = _ := by simp

theorem coeff_degree (h : K[X]) (z k : ℕ) (c : ℕ→ℕ) (A : Finset K[X])
    (hA : A⊆densityPrimes h z)
    (hc : ∀ j∈range (z+1), c j≤2*(k+j)+3)
    (ne : coeff h z c A≠0) :
    (∑ P∈A,P.natDegree)≤4*(k+2)*z := by
  classical
  apply dyadic_support_degree h z k A hA
  intro j hj
  have gt : (A∩bin h z j).card<c j := by
    by_contra! he
    apply ne
    unfold coeff
    apply prod_eq_zero hj
    simp [term,he]
  have cap := hc j hj
  omega

private theorem supported_prime {h : K[X]} {z : ℕ} {A : Finset K[X]}
    (sub : A⊆densityPrimes h z) {P : K[X]} (hp : P∈A) :
    P.Monic ∧ Irreducible P ∧ ¬P∣h := by
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp (mem_filter.mp (sub hp)).1
  obtain ⟨pm,pi,_⟩ := mem_monicIrredFinsetK_iff.mp hj
  exact ⟨pm,pi,(mem_filter.mp (sub hp)).2.1⟩

/-- The concrete coefficient is supported on squarefree moduli coprime
to the shift, with the advertised deterministic support bound. -/
theorem supported_modulus {h : K[X]} {z k : ℕ} {c : ℕ→ℕ} {A : Finset K[X]}
    (sub : A⊆densityPrimes h z) (hc : ∀ j∈range (z+1), c j≤2*(k+j)+3)
    (ne : coeff h z c A≠0) :
    (∏ P∈A,P).Monic ∧ Squarefree (∏ P∈A,P) ∧ IsCoprime h (∏ P∈A,P) ∧
      (∏ P∈A,P).natDegree≤4*(k+2)*z := by
  have hm (P) (hp : P∈A) : P.Monic := (supported_prime sub hp).1
  have pr (P) (hp : P∈A) : Prime P := (supported_prime sub hp).2.1.prime
  refine ⟨monic_prod_of_monic _ _ hm,squarefree_of_monic_prod_primes_K A hm pr,?_,?_⟩
  · apply IsCoprime.prod_right
    intro P hp
    exact ((supported_prime sub hp).2.1.coprime_iff_not_dvd.mpr
      (supported_prime sub hp).2.2).symm
  · rw [natDegree_prod_of_monic A _ hm]
    exact coeff_degree h z k c A sub hc ne

/-- Distinct prime subsets cannot give the same monic sieve modulus. -/
theorem modulus_injective_on_density (h : K[X]) (z : ℕ) :
    Set.InjOn (fun A : Finset K[X] => ∏ P∈A,P) (densityPrimes h z).powerset := by
  intro A hA B hB eq
  have aa : irredSuppK (∏ P∈A,P)=A :=
    irredSuppK_prod_monic_primes A (fun P hP =>
      ⟨(supported_prime (mem_powerset.mp hA) hP).1,
        (supported_prime (mem_powerset.mp hA) hP).2.1.prime⟩)
  have bb : irredSuppK (∏ P∈B,P)=B :=
    irredSuppK_prod_monic_primes B (fun P hP =>
      ⟨(supported_prime (mem_powerset.mp hB) hP).1,
        (supported_prime (mem_powerset.mp hB) hP).2.1.prime⟩)
  exact aa.symm.trans ((congrArg irredSuppK eq).trans bb)

open Part47e Part46l5

attribute [local instance] fintypeDegreeLTK

/-- For a squarefree sieve modulus the local probability product is
exactly the reciprocal of its reduced residue count. -/
theorem local_product_eq_totient {h : K[X]} {z : ℕ} {A : Finset K[X]}
    (sub : A⊆densityPrimes h z) :
    (∏ P∈A,badProbability P) = 1/(residueUnitCount (∏ P∈A,P):ℝ) := by
  classical
  have pr (P) (hp : P∈A) : P.Monic ∧ Irreducible P :=
    ⟨(supported_prime sub hp).1,(supported_prime sub hp).2.1⟩
  have count (S : Finset K[X]) (hpr : ∀ P∈S, P.Monic ∧ Irreducible P) :
      residueUnitCount (∏ P∈S,P) = ∏ P∈S,(qK K^P.natDegree-1) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [prod_empty,prod_empty,residueUnitCount]
      rw [filter_true_of_mem (fun _ _ => isCoprime_one_right),card_univ,card_degreeLTK,natDegree_one,pow_zero]
    | @insert P S hnot ih =>
      have hP := hpr P (mem_insert_self ..)
      have hS (Q) (hq : Q∈S) := hpr Q (mem_insert_of_mem hq)
      have cop : IsCoprime P (∏ Q∈S,Q) := IsCoprime.prod_right (fun Q hQ =>
        hP.2.coprime_iff_not_dvd.mpr (fun hd =>
          hnot ((monic_prime_dvd_prime_eq hP.1 (hS Q hQ).1 hP.2.prime (hS Q hQ).2.prime hd) ▸ hQ)))
      have base : residueUnitCount P = qK K^P.natDegree-1 := by
        simpa only [pow_one,one_mul,Nat.sub_self,pow_zero] using
          Part48e.totient_prime_power hP.1 hP.2 (e:=1) (by decide)
      rw [prod_insert hnot,prod_insert hnot,residue_unit_mul hP.1
        (monic_prod_of_monic _ _ (fun Q hQ => (hS Q hQ).1)) cop,base,ih hS]
  rw [count A pr,Nat.cast_prod]
  unfold badProbability
  have e (P : K[X]) : (qK K:ℝ)^P.natDegree-1=((qK K^P.natDegree-1:ℕ):ℝ) := by
    have one : 1≤qK K^P.natDegree := Nat.one_le_pow _ _ (Fintype.card_pos (α:=K))
    rw [Nat.cast_sub one,Nat.cast_pow,Nat.cast_one]
  simp_rw [e,one_div,prod_inv_distrib]

end SuperPolyChar2.Part52DyadicCoefficients

#print axioms SuperPolyChar2.Part52DyadicCoefficients.actual_expansion
#print axioms SuperPolyChar2.Part52DyadicCoefficients.model_expansion
#print axioms SuperPolyChar2.Part52DyadicCoefficients.coeff_le_one
#print axioms SuperPolyChar2.Part52DyadicCoefficients.coeff_degree
#print axioms SuperPolyChar2.Part52DyadicCoefficients.supported_modulus
#print axioms SuperPolyChar2.Part52DyadicCoefficients.modulus_injective_on_density
#print axioms SuperPolyChar2.Part52DyadicCoefficients.local_product_eq_totient
