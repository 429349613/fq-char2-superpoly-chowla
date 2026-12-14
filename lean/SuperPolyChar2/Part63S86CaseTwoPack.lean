import SuperPolyChar2.Part63S86CaseTwoRankin
import Char2Chowla.Part27b2CSplitAndRegimesFq

/-! An actual short polynomial witness for the contribution of the large
Fourier factors in S86. The bin witness is a divisor of the polynomial
being weighted, not an abstract input density. -/

namespace SuperPolyChar2.Part63.S86CaseTwo
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

theorem distinct_degree_le {F : K[X]} (f0 : F ≠ 0) {S : Finset K[X]}
    (hs : S ⊆ irredSuppK F) :
    (∑ P ∈ S, P.natDegree) ≤ F.natDegree := by
  have sm (P : K[X]) (hp : P∈S) := monic_of_mem_irredSuppK (hs hp)
  have sd : (∏ P ∈ S,P) ∣ F :=
    (prod_monic_primes_dvd_iff_K sm (fun P hp => prime_of_mem_irredSuppK (hs hp)) F).mpr
      (fun P hp => (mem_irredSuppK_iff f0).mp (hs hp) |>.2.2)
  have he := natDegree_prod_of_monic S id sm
  simp only [id_eq] at he
  rw [←he]
  exact natDegree_le_of_dvd sd f0

private theorem prime_dvd_list_member {P : K[X]} (hp : Prime P) {l : List K[X]}
    (hd : P∣l.prod) : ∃ B∈l, P∣B := by
  induction l with
  | nil => rw [List.prod_nil] at hd; exact (hp.not_isUnit (isUnit_of_dvd_one hd)).elim
  | cons a l ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_or_dvd hd with hl | hr
    · exact ⟨a,List.mem_cons_self,hl⟩
    · obtain ⟨B,hB,hD⟩ := ih hr
      exact ⟨B,List.mem_cons_of_mem _ hB,hD⟩

/-- Among primes all of degree ≤ n/100, one monic divisor of degree
≤ n/100 has at least 1/202 of their number. This version also handles
the empty support (choose 1). -/
theorem short_pack_divisor {F : K[X]} (fm : F.Monic) {S : Finset K[X]}
    (hs : S ⊆ irredSuppK F) (sz : ∀ P∈S, P.natDegree ≤ F.natDegree/100) :
    ∃ D : K[X], D.Monic ∧ Squarefree D ∧ D∣F ∧ D.natDegree ≤ F.natDegree/100 ∧
      irredSuppK D ⊆ S ∧ S.card ≤ 202*(irredSuppK D).card := by
  let W := F.natDegree/100
  let Ps := S.toList
  let Bs := greedyBinPackK W Ps
  have mon (P : K[X]) (hp : P ∈ Ps) := monic_of_mem_irredSuppK (hs (mem_toList.mp hp))
  have pr (P : K[X]) (hp : P ∈ Ps) := prime_of_mem_irredSuppK (hs (mem_toList.mp hp))
  have hprod : Ps.prod = ∏ P ∈ S,P := by simp [Ps,Finset.prod_toList]
  have hdvd : Bs.prod ∣ F := by
    rw [show Bs.prod = Ps.prod from greedyBinPackK_prod W Ps,hprod]
    exact (prod_monic_primes_dvd_iff_K (fun P hp => mon P (mem_toList.mpr hp))
      (fun P hp => pr P (mem_toList.mpr hp)) F).mpr
      (fun P hp => ((mem_irredSuppK_iff fm.ne_zero).mp (hs hp)).2.2)
  have Le : Bs.length ≤ 202 := by
    apply card_greedyBinPackK_le_two_mul_s (s:=101) (by decide) mon
    have degree : (Ps.map natDegree).sum ≤ F.natDegree := by
      rw [show (Ps.map natDegree).sum = ∑ P ∈ S,P.natDegree by
        simp [Ps]]
      exact distinct_degree_le fm.ne_zero hs
    dsimp only [W]
    omega
  have cov : S ⊆ Bs.toFinset.biUnion irredSuppK := by
    intro P hp
    have hp1 : P ∈ Ps := mem_toList.mpr hp
    have hpd : P ∣ Bs.prod := by
      rw [show Bs.prod = Ps.prod from greedyBinPackK_prod W Ps]
      exact List.dvd_prod hp1
    obtain ⟨D,hd,hPD⟩ := prime_dvd_list_member (pr P hp1) hpd
    exact mem_biUnion.mpr ⟨D,List.mem_toFinset.mpr hd,
      (mem_irredSuppK_iff (greedyBinPackK_monic mon D hd).ne_zero).mpr
        ⟨mon P hp1,(pr P hp1).irreducible,hPD⟩⟩
  by_cases h : Bs.toFinset.Nonempty
  · obtain ⟨D,hd,hl⟩ := exists_max_image Bs.toFinset (fun U => (irredSuppK U).card) h
    have hd' := List.mem_toFinset.mp hd
    have hDs : Squarefree D := by
      apply (squarefree_of_monic_prod_primes_K S (fun P hp => mon P (mem_toList.mpr hp))
        (fun P hp => pr P (mem_toList.mpr hp))).squarefree_of_dvd
      rw [←hprod,←greedyBinPackK_prod W Ps]
      exact List.dvd_prod hd'
    refine ⟨D,greedyBinPackK_monic mon D hd',hDs,(List.dvd_prod hd').trans hdvd,
      greedyBinPackK_cap mon (fun P hp => sz P (mem_toList.mp hp)) D hd',
      (fun P hp => mem_toList.mp (greedyBinPackK_irredSuppK_subset mon pr D hd' P hp)),?_⟩
    calc
      _ ≤ (Bs.toFinset.biUnion irredSuppK).card := card_le_card cov
      _ ≤ Bs.toFinset.card*(irredSuppK D).card := card_biUnion_le_card_mul _ _ _ hl
      _ ≤ _ := Nat.mul_le_mul_right _ ((List.toFinset_card_le (l:=Bs)).trans Le)
  · have hB : Bs.toFinset = ∅ := not_nonempty_iff_eq_empty.mp h
    have hS : S = ∅ := by simpa [hB] using cov
    exact ⟨1,monic_one,squarefree_one,one_dvd _,by simp,by simp [irredSuppK],by simp [hS]⟩

/-- Larger primes, each of degree > n/100, cost at most 99 factors. -/
theorem high_factor_card {F : K[X]} (f0 : F ≠ 0) {S : Finset K[X]}
    (hs : S ⊆ irredSuppK F) (sz : ∀ P∈S, F.natDegree/100 < P.natDegree) :
    S.card ≤ 99 := by
  by_contra! h
  have hc : (F.natDegree/100+1)*S.card ≤ ∑ P∈S,P.natDegree := by
    calc
      _ = ∑ _P ∈ S, (F.natDegree/100+1) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun P hp => sz P hp
  have H : 100*(F.natDegree/100+1) ≤ (F.natDegree/100+1)*S.card := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ h
  have E := (H.trans hc).trans (distinct_degree_le f0 hs)
  omega

/-- The large-factor majorant for actual primes. For a constant factor cap
`B`, each heavy degree or dyadic Fourier band uses a short divisor D and
a constant large-prime charge. Here `u` is the actual per-prime weight. -/
theorem large_factor_pack {F : K[X]} (fm : F.Monic) {S : Finset K[X]}
    (ss : S ⊆ irredSuppK F) {B : ℝ} (hB : 1 ≤ B) (u : K[X] → ℝ)
    (u0 : ∀ P ∈ S, 0 ≤ u P) (uB : ∀ P ∈ S, u P ≤ B) :
    ∃ D : K[X], D.Monic ∧ Squarefree D ∧ D ∣ F ∧ D.natDegree ≤ F.natDegree/100 ∧
      irredSuppK D ⊆ S ∧ (∏ P∈S,u P) ≤ B^99*(B^202)^(irredSuppK D).card := by
  let T := S.filter (fun P => P.natDegree ≤ F.natDegree/100)
  let U := S.filter (fun P => ¬P.natDegree ≤ F.natDegree/100)
  obtain ⟨D,hd,hDs,hD,hdg,hDT,H⟩ := short_pack_divisor fm
    (fun P hp => ss (mem_filter.mp hp).1) (fun P hp => (mem_filter.mp hp).2)
  have hu : U.card ≤ 99 := high_factor_card fm.ne_zero
    (fun P hp => ss (mem_filter.mp hp).1) (fun P hp => Nat.lt_of_not_ge (mem_filter.mp hp).2)
  refine ⟨D,hd,hDs,hD,hdg,hDT.trans (filter_subset _ _),?_⟩
  have hs : S.card = T.card+U.card := (card_filter_add_card_filter_not (s:=S) _).symm
  calc
    _ ≤ ∏ _P∈S,B := prod_le_prod₀ u0 uB
    _ = B^S.card := by simp
    _ ≤ B^(99+202*(irredSuppK D).card) :=
      pow_le_pow_right₀ hB (by dsimp only [T] at hs; omega)
    _ = _ := by rw [pow_add,pow_mul]

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.short_pack_divisor
#print axioms SuperPolyChar2.Part63.S86CaseTwo.large_factor_pack
