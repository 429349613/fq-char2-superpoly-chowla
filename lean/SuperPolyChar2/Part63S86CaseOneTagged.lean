import SuperPolyChar2.Part63S86CaseOneLow
namespace SuperPolyChar2.Part63.S86.CaseOne
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part63.S86CaseTwo
open SuperPolyChar2.Part52BinMoments SuperPolyChar2.Part52JointBinBound
open SuperPolyChar2.Part52BinnedEventPolynomial SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52InputBins SuperPolyChar2.Part52LocalDensity
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K]


/-- Split the signed modulus into a positive large-prime tag and a
Bonferroni subset made of primes of degree at most z. -/
def highSets (D : K[X]) (n z : ℕ) : Finset (Finset K[X]) :=
  (tags K n z).filter (fun T => IsCoprime D (tagPoly T))

def tagged (TS : Finset K[X] × Finset K[X]) : K[X] := tagPoly (TS.1 ∪ TS.2)

def pairs (D : K[X]) (n z : ℕ) (u : K[X] → ℝ) :=
  highSets D n z ×ˢ lowSets D z u

def moduli (D : K[X]) (n z : ℕ) (u : K[X] → ℝ) :=
  (pairs D n z u).image tagged

def recoverPair (z : ℕ) (M : K[X]) :=
  ((irredSuppK M).filter (fun P => z < P.natDegree),
    (irredSuppK M).filter (fun P => P.natDegree ≤ z))

def upperCoeff (D : K[X]) (z : ℕ) (u : K[X] → ℝ) (M : K[X]) : ℝ :=
  (2:ℝ)^(qK K+99) * ((2:ℝ)^202)^(recoverPair z M).1.card *
    lowCoeff D z u (recoverPair z M).2

theorem pair_spec {D : K[X]} {n z : ℕ} {u : K[X] → ℝ} {T S : Finset K[X]}
    (h : (T,S) ∈ pairs D n z u) :
    (∀ P ∈ T ∪ S, P.Monic ∧ Irreducible P) ∧
    (∀ P ∈ T, z < P.natDegree) ∧ (∀ P ∈ S, P.natDegree ≤ z) ∧ Disjoint T S := by
  obtain ⟨ht,hs⟩ := mem_product.mp h
  have ht' := (mem_filter.mp ht).1
  have hs' := (lowSets_spec hs).1
  have htd (P) (hp : P ∈ T) : z < P.natDegree :=
    (band_spec (mem_powerset.mp (mem_filter.mp ht').1 hp)).2.2.1
  have hsd (P) (hp : P ∈ S) : P.natDegree ≤ z := (hs' P hp).2.2.2.1
  refine ⟨?_,htd,hsd,disjoint_left.mpr (fun {P} hP hS => not_lt_of_ge (hsd P hS) (htd P hP))⟩
  intro P hp
  rcases mem_union.mp hp with hP|hP
  · exact tagMembers ht' P hP
  · exact ⟨(hs' P hP).1,(hs' P hP).2.1⟩

theorem pair_recover {D : K[X]} {n z : ℕ} {u : K[X] → ℝ} {TS : Finset K[X] × Finset K[X]}
    (h : TS ∈ pairs D n z u) : recoverPair z (tagged TS) = TS := by
  rcases TS with ⟨T,S⟩
  obtain ⟨hs,htd,hsd,_⟩ := pair_spec h
  have he : irredSuppK (tagged (T,S)) = (T∪S) := irredSuppK_prod_monic_primes _
    (fun P hp => ⟨(hs P hp).1,(hs P hp).2.prime⟩)
  unfold recoverPair
  rw [he]
  apply Prod.ext
  · ext P
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨ht|hs,hdeg⟩
      · exact ht
      · exact (not_lt_of_ge (hsd P hs) hdeg).elim
    · exact fun ht => ⟨Or.inl ht,htd P ht⟩
  · ext P
    simp only [mem_filter,mem_union]
    constructor
    · rintro ⟨ht|hs,hdeg⟩
      · exact (not_lt_of_ge hdeg (htd P ht)).elim
      · exact hs
    · exact fun hs => ⟨Or.inr hs,hsd P hs⟩

theorem pair_inj (D : K[X]) (n z : ℕ) (u : K[X] → ℝ) :
    Set.InjOn (tagged (K:=K)) ↑(pairs D n z u) := by
  intro x hx y hy he
  exact (pair_recover hx).symm.trans ((congrArg (recoverPair z) he).trans (pair_recover hy))

theorem pair_dvd {D : K[X]} {n z : ℕ} {u : K[X] → ℝ} {T S : Finset K[X]}
    (h : (T,S) ∈ pairs D n z u) (Y : K[X]) :
    tagged (T,S) ∣ Y ↔ tagPoly T ∣ Y ∧ tagPoly S ∣ Y := by
  have hp := (pair_spec h).1
  have e := prod_monic_primes_dvd_iff_K (S:=T∪S)
    (fun P hP => (hp P hP).1) (fun P hP => (hp P hP).2.prime) Y
  have ht (P) (hP : P ∈ T) := hp P (mem_union_left S hP)
  have hs (P) (hP : P ∈ S) := hp P (mem_union_right T hP)
  change tagPoly (T ∪ S) ∣ Y ↔ _
  unfold tagPoly
  rw [e, prod_monic_primes_dvd_iff_K (fun P hP => (ht P hP).1)
    (fun P hP => (ht P hP).2.prime), prod_monic_primes_dvd_iff_K
    (fun P hP => (hs P hP).1) (fun P hP => (hs P hP).2.prime)]
  simp only [mem_union]
  grind

theorem modulus_spec {D M : K[X]} {n z : ℕ} {u : K[X] → ℝ}
    (hm : M ∈ moduli D n z u) :
    M.Monic ∧ IsCoprime D M ∧ M.natDegree ≤ n/100 + 12*z := by
  obtain ⟨⟨T,S⟩,hp,rfl⟩ := mem_image.mp hm
  obtain ⟨ht,hs⟩ := mem_product.mp hp
  obtain ⟨htd,hcop⟩ := mem_filter.mp ht
  have hst := lowSets_spec hs
  have hsm : ∀ P∈S, P.Monic := fun P hP => (hst.1 P hP).1
  have hmon : (tagPoly S).Monic := monic_prod_of_monic _ _ hsm
  have hcs : IsCoprime D (tagPoly S) := IsCoprime.prod_right (fun P hP =>
    ((hst.1 P hP).2.1.coprime_iff_not_dvd.mpr (hst.1 P hP).2.2.2.2).symm)
  have eq : tagged (T,S) = tagPoly T * tagPoly S := prod_union (pair_spec hp).2.2.2
  rw [eq]
  refine ⟨(tagPoly_monic htd).mul hmon,hcop.mul_right hcs,?_⟩
  rw [(tagPoly_monic htd).natDegree_mul hmon,tagPoly_degree htd]
  apply Nat.add_le_add (mem_filter.mp htd).2
  exact (natDegree_prod_of_monic S id hsm).le.trans hst.2

def tagWeight (T : Finset K[X]) : ℝ := (2:ℝ)^(qK K+99) * ((2:ℝ)^202)^T.card

theorem tagWeight_nonneg (T : Finset K[X]) : 0 ≤ tagWeight T := by
  unfold tagWeight
  positivity

theorem coeff_tag {D : K[X]} {n z : ℕ} {u : K[X] → ℝ} {T S : Finset K[X]}
    (h : (T,S) ∈ pairs D n z u) :
    upperCoeff D z u (tagged (T,S)) = tagWeight T * lowCoeff D z u S := by
  rw [upperCoeff, pair_recover h]
  rfl

theorem expansion_eq (D Y : K[X]) (n z : ℕ) (u : K[X] → ℝ) :
    expansion (moduli D n z u) (upperCoeff D z u) Y =
      (∑ T ∈ highSets D n z, if tagPoly T ∣ Y then tagWeight T else 0) *
        ∑ S ∈ lowSets D z u, if tagPoly S ∣ Y then lowCoeff D z u S else 0 := by
  rw [expansion,moduli,sum_image (pair_inj D n z u),pairs,sum_product,sum_mul]
  apply sum_congr rfl
  intro T ht
  rw [mul_sum]
  apply sum_congr rfl
  intro S hs
  have hp : (T,S) ∈ pairs D n z u := mem_product.mpr ⟨ht,hs⟩
  rw [pair_dvd hp,coeff_tag hp]
  by_cases hd : tagPoly T ∣ Y <;> by_cases he : tagPoly S ∣ Y <;> simp [hd,he]

variable [CharP K 2]

theorem pack_upper {D Y : K[X]} (hY : Y.Monic) (hc : IsCoprime D Y)
    (z : ℕ) {u : K[X] → ℝ} (hu : ∀ P, 0 ≤ u P) (hu2 : ∀ P, u P ≤ 2)
    (hsmall : ∀ P ∈ primeBand K 2 z, u P ≤ 1) :
    (∏ P ∈ irredSuppK Y, u P) ≤
      expansion (moduli D Y.natDegree z u) (upperCoeff D z u) Y := by
  obtain ⟨T,hT,hdiv,hdeg,ht⟩ := actual_pack_factor hY z u (B:=2) (by norm_num) hu hu2
  have H (P : K[X]) (hp : P ∈ T) : P.Monic := (band_spec (hT hp)).1
  have htag : T ∈ highSets D Y.natDegree z := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hT,?_⟩,
      hc.of_isCoprime_of_dvd_right hdiv⟩
    have e := natDegree_prod_of_monic T id H
    simp only [id_eq] at e
    rwa [← e]
  have hn (T : Finset K[X]) (_ : T ∈ highSets D Y.natDegree z) :
      0 ≤ if tagPoly T ∣ Y then tagWeight T else 0 := by
    split
    · exact tagWeight_nonneg T
    · exact le_rfl
  have hupper := single_le_sum hn htag
  rw [ite_eq_left (show tagPoly T ∣ Y from hdiv)] at hupper
  have hlo : 0 ≤ ∏ P ∈ primeBand K 2 z, divFactor u Y P := by
    apply prod_nonneg
    intro P _
    unfold divFactor
    split; exact hu P; norm_num
  rw [expansion_eq]
  exact ht.trans (mul_le_mul hupper (low_pointwise D Y z hu hsmall)
    hlo (sum_nonneg hn))

omit [CharP K 2] in
theorem shifted_box_spec {h U : K[X]} {n r : ℕ} {d : Fin r → ℕ} {P : Fin r → K[X]}
    (hh : h.degree < n) (hum : U.Monic) (hc : IsCoprime h U)
    (he : U.natDegree + ∑ i, d i = n) (hp : P ∈ primeBox h d) :
    let Y := U * (∏ i, P i) + h
    Y.Monic ∧ Y.natDegree = n ∧ IsCoprime (h*U) Y := by
  have H (i) := mem_filter.mp (Fintype.mem_piFinset.mp hp i)
  have I (i) := mem_monicIrredFinsetK_iff.mp (H i).1
  have hm (i) (_ : i∈univ) := (I i).1
  have m := monic_prod_of_monic univ P hm
  have m' := hum.mul m
  have hd : (U * ∏ i, P i).natDegree = n := by
    rw [hum.natDegree_mul m,natDegree_prod_of_monic univ P hm]
    rw [show (∑ i, (P i).natDegree) = ∑ i, d i from sum_congr rfl (fun i _ => (I i).2.2)]
    exact he
  have hlt : h.degree < (U * ∏ i, P i).degree := by
    rwa [degree_eq_natDegree m'.ne_zero,hd]
  have hcop : IsCoprime h (∏ i, P i) :=
    IsCoprime.prod_right (fun i _ => ((I i).2.1.coprime_iff_not_dvd.mpr (H i).2).symm)
  refine ⟨m'.add_of_left hlt, (natDegree_add_eq_left_of_degree_lt hlt).trans hd, ?_⟩
  apply IsCoprime.mul_left
  · simpa only [mul_one] using (hc.mul_right hcop).add_mul_left_right 1
  · rw [add_comm]
    exact hc.symm.add_mul_left_right _

theorem shifted_box_sieve {h U : K[X]} {n r : ℕ} {d : Fin r → ℕ}
    (hh : h.degree < n) (hum : U.Monic) (hc : IsCoprime h U)
    (he : U.natDegree + ∑ i, d i = n)
    (z : ℕ) {u : K[X] → ℝ} (hu : ∀ P, 0 ≤ u P) (hu2 : ∀ P, u P ≤ 2)
    (hsmall : ∀ P ∈ primeBand K 2 z, u P ≤ 1) (P) (hp : P ∈ primeBox h d) :
    let Y := U * (∏ i, P i) + h
    (∏ Q ∈ irredSuppK Y, u Q) ≤
      expansion (moduli (h*U) n z u) (upperCoeff (h*U) z u) Y := by
  obtain ⟨hm,hdeg,hcop⟩ := shifted_box_spec hh hum hc he hp
  have H := pack_upper hm hcop z hu hu2 hsmall
  rwa [hdeg] at H

end
end SuperPolyChar2.Part63.S86.CaseOne

#print axioms SuperPolyChar2.Part63.S86.CaseOne.pair_spec
#print axioms SuperPolyChar2.Part63.S86.CaseOne.pair_recover
#print axioms SuperPolyChar2.Part63.S86.CaseOne.pair_inj
#print axioms SuperPolyChar2.Part63.S86.CaseOne.pair_dvd
#print axioms SuperPolyChar2.Part63.S86.CaseOne.modulus_spec
#print axioms SuperPolyChar2.Part63.S86.CaseOne.tagWeight_nonneg
#print axioms SuperPolyChar2.Part63.S86.CaseOne.coeff_tag
#print axioms SuperPolyChar2.Part63.S86.CaseOne.expansion_eq
#print axioms SuperPolyChar2.Part63.S86.CaseOne.pack_upper
#print axioms SuperPolyChar2.Part63.S86.CaseOne.shifted_box_spec
#print axioms SuperPolyChar2.Part63.S86.CaseOne.shifted_box_sieve