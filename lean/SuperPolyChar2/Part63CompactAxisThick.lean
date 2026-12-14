import SuperPolyChar2.Part63CompactAxisGcd
import SuperPolyChar2.Part63CompactAxisPacking
import SuperPolyChar2.Part63CompactAxisBlocks

/-!
# Large squarefull conductor parts on the *unconditioned* U-box

A single minimal-degree divisor B of the square root of the square
part handles small and large repeated primes at once. The arbitrary
gcd of B with s is paid by deg s in the congruence count. No gcd loss
from Q is needed, by the actual first-row congruence.
-/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A Char2Chowla.Part27b2A Part36b1b Part34 Part32a
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK

variable {K : Type*} [Field K] {F : K[X]} {u k : ℕ}

/-- Every e≥2 satisfies e≤3⌊e/2⌋, with equality possible at e=3. -/
theorem compact_sqfull_degree_le (F : K[X]) :
    (sqfullPartK F).natDegree ≤ 3*(sqPartK F).natDegree := by
  unfold sqfullPartK sqPartK
  rw [natDegree_prod_of_monic _ _ (fun _ h => (monic_of_mem_irredSuppK
      (mem_filter.mp h).1).pow _),
    natDegree_prod_of_monic _ _ (fun _ h => (monic_of_mem_irredSuppK h).pow _),
    mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset
    (fun P => 2 ≤ multK F P) (irredSuppK F)) (fun _ _ _ => Nat.zero_le _))
  refine sum_le_sum fun P hP => ?_
  have h := (mem_filter.mp hP).2
  rw [natDegree_pow,natDegree_pow,←mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

variable [Fintype K]

/-- Find a divisor above u by degree minimality. If a prime factor has
degree ≤u, the quotient has degree ≤u by minimality. If it has degree
>u, the prime itself is such a divisor. Multiplicities are retained. -/
theorem compact_square_medium {L : ℕ}
    (hF : F.Monic) (hu : u < F.natDegree) (hL : 2*u ≤ L)
    (hp : ∀ P : K[X], P.Monic → Irreducible P → P ∣ F → P.natDegree ≤ L) :
    ∃ B : K[X], B.Monic ∧ B ∣ F ∧ u < B.natDegree ∧ B.natDegree ≤ L := by
  let S := (monicDivisorsK F).filter (fun B => u < B.natDegree)
  have hS : S.Nonempty := ⟨F,mem_filter.mpr
    ⟨(mem_monicDivisorsK hF.ne_zero).mpr ⟨hF,dvd_refl _⟩,hu⟩⟩
  obtain ⟨B,hB,hmin⟩ := S.exists_min_image natDegree hS
  obtain ⟨hB',hb⟩ := mem_filter.mp hB
  obtain ⟨hm,hd⟩ := (mem_monicDivisorsK hF.ne_zero).mp hB'
  have hnu : ¬ IsUnit B := by
    intro h
    have := natDegree_eq_zero_of_isUnit h
    omega
  obtain ⟨P,hP,hPB⟩ := WfDvdMonoid.exists_irreducible_factor hnu hm.ne_zero
  let p := normalize P
  have hpm : p.Monic := monic_normalize hP.ne_zero
  have hpi : Irreducible p := (associated_normalize P).irreducible hP
  have hpd : p ∣ B := (associated_normalize P).symm.dvd.trans hPB
  have hpf := hpd.trans hd
  by_cases ht : u < p.natDegree
  · exact ⟨p,hpm,hpf,ht,hp _ hpm hpi hpf⟩
  obtain ⟨V,hV⟩ := hpd
  have hv : V.Monic := Monic.of_mul_monic_left hpm (hV ▸ hm)
  have hdeg : B.natDegree = p.natDegree+V.natDegree :=
    (congrArg natDegree hV).trans (hpm.natDegree_mul hv)
  have hvd : V ∣ F := dvd_trans (show V ∣ B by rw [hV]; exact dvd_mul_left _ _) hd
  have hvu : V.natDegree ≤ u := by
    by_contra! hbig
    have := hmin V (mem_filter.mpr
      ⟨(mem_monicDivisorsK hF.ne_zero).mpr ⟨hv,hvd⟩,hbig⟩)
    have := hpi.natDegree_pos
    omega
  exact ⟨B,hm,hd,hb,by omega⟩

/-- Convert an excessively thick squarefull part into one B² divisor.
The upper degree restriction on repeated primes is used only for large
single-prime obstructions. -/
theorem compact_sqfull_square_dvd {L : ℕ}
    (hF : F.Monic) (hu : 3*u < (sqfullPartK F).natDegree) (hL : 2*u ≤ L)
    (hp : ∀ P : K[X], P.Monic → Irreducible P → P^2 ∣ F → P.natDegree ≤ L) :
    ∃ B : K[X], B.Monic ∧ B^2 ∣ F ∧ u < B.natDegree ∧ B.natDegree ≤ L := by
  obtain ⟨hs,_,_,he⟩ := sqPartK_props hF
  have hd : (sqPartK F)^2 ∣ F := ⟨_,he⟩
  have hh := compact_sqfull_degree_le F
  obtain ⟨B,hm,hb,hlo,hhi⟩ := compact_square_medium (u:=u) hs (by omega) hL
    (fun P h₁ h₂ h₃ => hp P h₁ h₂ ((pow_dvd_pow_of_dvd h₃ 2).trans hd))
  exact ⟨B,hm,(pow_dvd_pow_of_dvd hb 2).trans hd,hlo,hhi⟩

/-- The complete tuple divides F. Every irreducible factor therefore
comes either from the tuple or from the residual degree. -/
theorem compact_axis_witness_prime_cap {J L : ℕ} {ρ : Fin J → ℕ} {D : K[X]}
    (hF : F.Monic) (hZ : axisDivisorCount ρ D F ≠ 0)
    (hp : ∀ i, ρ i ≤ L) (hd : F.natDegree ≤ (∑ i, ρ i)+L)
    (P : K[X]) (_hm : P.Monic) (hi : Irreducible P) (hdvd : P ∣ F) :
    P.natDegree ≤ L := by
  obtain ⟨p,hp',hpF⟩ : ∃ p ∈ axisTuples ρ D, (∏ i, p i) ∣ F := by
    by_contra! hnone
    exact hZ (sum_eq_zero fun p h => ite_eq_right (hnone p h))
  obtain ⟨hpi,hPm,hPdeg,_⟩ := axisTuple_stats hp'
  obtain ⟨G,hG⟩ := hpF
  have hGm := Monic.of_mul_monic_left hPm (hG ▸ hF)
  rw [hG] at hdvd
  rcases hi.prime.dvd_or_dvd hdvd with ht | hg
  · obtain ⟨i,_,hdiv⟩ := (hi.prime.dvd_finsetProd_iff _).mp ht
    exact (natDegree_le_of_dvd hdiv (hpi i).1.ne_zero).trans
      ((hpi i).2.2.1.le.trans (hp i))
  · rw [hG,hPm.natDegree_mul hGm,hPdeg] at hd
    exact (natDegree_le_of_dvd hg hGm.ne_zero).trans (by omega)

/-- A thick part without any repeated prime larger than k-u. -/
def compactAxisThickSet (s Q c : K[X]) (k u : ℕ) : Finset (MonicDegK K k) :=
  univ.filter fun U =>
    let F := s*Q*U.val+c
    F.Monic ∧ 3*u < (sqfullPartK F).natDegree ∧
      ∀ P : K[X], P.Monic → Irreducible P → P^2 ∣ F → P.natDegree ≤ k-u

/-- All possible roots B of degree j are counted, not only irreducible
ones. We sacrifice deg s to allow (s,B)>1. Since (Q,c)=1, no such
sacrifice involving Q is necessary. -/
theorem compact_axis_thick_count {s Q c : K[X]} (hs : s.Monic)
    (hc : IsCoprime c Q) (hb : s.natDegree ≤ u) (hu : 3*u ≤ k) :
    (compactAxisThickSet s Q c k u).card ≤ (k+1)*qK K^(k+s.natDegree-u) := by
  let I := (range (k+1)).filter (fun j => u < j ∧ j ≤ k-u)
  let A := fun j (B : MonicDegK K j) =>
    (univ : Finset (MonicDegK K k)).filter (fun U => B.val^2 ∣ s*Q*U.val+c)
  let T := fun j => (univ : Finset (MonicDegK K j)).biUnion (A j)
  have hsub : compactAxisThickSet s Q c k u ⊆ I.biUnion T := by
    intro U hU
    obtain ⟨hm,hbig,hp⟩ := (mem_filter.mp hU).2
    obtain ⟨B,hB,hd,hl,hh⟩ := compact_sqfull_square_dvd hm hbig (by omega : 2*u ≤ k-u) hp
    refine mem_biUnion.mpr ⟨B.natDegree,mem_filter.mpr ⟨mem_range.mpr (by omega),hl,hh⟩,
      mem_biUnion.mpr ⟨⟨B,hB,rfl⟩,mem_univ _,mem_filter.mpr ⟨mem_univ _,hd⟩⟩⟩
  have hT (j) (hj : j ∈ I) : (T j).card ≤ qK K^(k+s.natDegree-u) := by
    obtain ⟨hlo,hhi⟩ := (mem_filter.mp hj).2
    have hB (B : MonicDegK K j) (_ : B ∈ univ) :
        (A j B).card ≤ qK K^(k-(j+u-s.natDegree)) := by
      refine compact_axis_gcd_ap_bound k hs (B.property.1.pow 2) hc ?_
      rw [natDegree_pow,B.property.2]
      omega
    refine card_biUnion_le.trans ((sum_le_sum hB).trans ?_)
    rw [sum_const,card_univ,card_monicDegK,smul_eq_mul,← pow_add]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  refine (card_le_card hsub).trans (card_biUnion_le.trans ((sum_le_sum hT).trans ?_))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (card_range _).le)

end
end SuperPolyChar2.Part63
