import SuperPolyChar2.Part54CTransitionCover
import SuperPolyChar2.Part54CStripBinaryBox

/-! # Finite binary balanced-semiprime box cover -/
namespace SuperPolyChar2.Part54CStripPairCover

open Polynomial Finset Part46d Part46f Part54CStripBinaryBox
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
attribute [local instance] fintypeMonicDegK

noncomputable def primePairRow (n A : ℕ) : Finset (F[X] × F[X]) :=
  monicIrredFinsetK F A ×ˢ monicIrredFinsetK F (n-A)

noncomputable def unitMonics (A : ℕ) : Finset F[X] :=
  (monics F A).filter (fun P => AdjoinRoot.mk shift P=1)

noncomputable def unitPairRow (n A : ℕ) : Finset (F[X] × F[X]) :=
  unitMonics A ×ˢ unitMonics (n-A)

section Generic
variable {K : Type*} [Field K] [Fintype K]
private theorem monics_iff {A : ℕ} {P : K[X]} :
    P∈monics K A ↔ P.Monic ∧ P.natDegree=A := by
  constructor
  · intro hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact x.2
  · rintro ⟨m,d⟩
    exact mem_image.mpr ⟨⟨P,m,d⟩,mem_univ _,rfl⟩

private theorem generic_strip_cover {n y : ℕ} {G : K[X]} (hG : G ∈ stripPolynomials K n y) :
    ∃ A ∈ Icc (y+1) (n/2),
      ∃ p ∈ (monicIrredFinsetK K A ×ˢ monicIrredFinsetK K (n-A)), p.1*p.2=G := by
  obtain ⟨A,hA,row⟩ := mem_biUnion.mp hG
  obtain ⟨p,hp,eq⟩ := mem_image.mp row
  exact ⟨A,hA,p,hp,eq⟩
end Generic

/-- The product cover retains squares in the equal-degree row. -/
theorem strip_cover {n y : ℕ} {G : F[X]} (hG : G ∈ stripPolynomials F n y) :
    ∃ A ∈ Icc (y+1) (n/2), ∃ p ∈ primePairRow n A, p.1*p.2=G := by
  exact generic_strip_cover hG

theorem primePair_units {n A y : ℕ} (hy : 2≤y) (hA : A∈Icc (y+1) (n/2))
    {p : F[X] × F[X]} (hp : p∈primePairRow n A) :
    AdjoinRoot.mk shift p.1=1 ∧ AdjoinRoot.mk shift p.2=1 := by
  obtain ⟨hP,hQ⟩ := mem_product.mp hp
  obtain ⟨_,iP,dP⟩ := mem_monicIrredFinsetK_iff.mp hP
  obtain ⟨_,iQ,dQ⟩ := mem_monicIrredFinsetK_iff.mp hQ
  obtain ⟨low,high⟩ := mem_Icc.mp hA
  have cop (P : F[X]) (ip : Irreducible P) (big : 2<P.natDegree) :
      AdjoinRoot.mk shift P=1 := by
    apply (coprime_shift_iff_mk P).mp
    apply IsCoprime.symm
    apply ip.coprime_iff_not_dvd.mpr
    intro hd
    have D := natDegree_le_of_dvd hd shift_monic.ne_zero
    rw [shift_natDegree] at D
    omega
  exact ⟨cop _ iP (by omega), cop _ iQ (by omega)⟩

theorem primePair_subset_unitPair {n A y : ℕ} (hy : 2≤y) (hA : A∈Icc (y+1) (n/2)) :
    primePairRow n A ⊆ unitPairRow n A := by
  classical
  intro p hp
  obtain ⟨hP,hQ⟩ := mem_product.mp hp
  obtain ⟨mP,_,dP⟩ := mem_monicIrredFinsetK_iff.mp hP
  obtain ⟨mQ,_,dQ⟩ := mem_monicIrredFinsetK_iff.mp hQ
  obtain ⟨uP,uQ⟩ := primePair_units hy hA hp
  exact mem_product.mpr
    ⟨mem_filter.mpr ⟨monics_iff.mpr ⟨mP,dP⟩,uP⟩,
      mem_filter.mpr ⟨monics_iff.mpr ⟨mQ,dQ⟩,uQ⟩⟩

theorem weighted_strip_cover (n y : ℕ) (H : F[X] → ℝ) (hH : ∀ G, 0≤H G) :
    (∑ G ∈ stripPolynomials F n y, H (G+shift)) ≤
      ∑ A ∈ Icc (y+1) (n/2), ∑ p ∈ primePairRow n A, H (p.1*p.2+shift) := by
  let T : Finset (Σ _A : ℕ, F[X] × F[X]) :=
    (Icc (y+1) (n/2)).sigma (primePairRow n)
  let product (p : Σ _A : ℕ, F[X] × F[X]) : F[X] := p.2.1*p.2.2
  have hh := Part54CTransitionCover.sum_over_cover (stripPolynomials F n y) T product
    (fun G => H (G+shift)) (fun G => hH (G+shift)) (fun G hG => by
      obtain ⟨A,hA,p,hp,eq⟩ := strip_cover hG
      exact ⟨⟨A,p⟩,mem_sigma.mpr ⟨hA,hp⟩,eq⟩)
  simpa only [T,product,sum_sigma'] using hh

/-- Auxiliary weights may be substituted after an explicit check that
they are nonnegative on the full monic boxes and at least one on primes. -/
theorem weighted_strip_aux_cover {n y : ℕ} (hy : 2≤y) (H U : F[X] → ℝ)
    (hH : ∀ G, 0≤H G) (hU : ∀ P, P.Monic → 0≤U P)
    (major : ∀ A∈Icc (y+1) (n/2), ∀ p∈primePairRow n A, 1≤U p.1 ∧ 1≤U p.2) :
    (∑ G ∈ stripPolynomials F n y, H (G+shift)) ≤
      ∑ A ∈ Icc (y+1) (n/2), ∑ p ∈ unitPairRow n A, U p.1*U p.2*H (p.1*p.2+shift) := by
  classical
  refine (weighted_strip_cover n y H hH).trans (sum_le_sum ?_)
  intro A hA
  calc
    _ ≤ ∑ p ∈ primePairRow n A, U p.1*U p.2*H (p.1*p.2+shift) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hP,hQ⟩ := major A hA p hp
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (mul_le_mul hP hQ (by norm_num) (by linarith)) (hH _)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (primePair_subset_unitPair hy hA)
      intro p hp _
      obtain ⟨hP,hQ⟩ := mem_product.mp hp
      have mP := (monics_iff.mp (mem_filter.mp hP).1).1
      have mQ := (monics_iff.mp (mem_filter.mp hQ).1).1
      exact mul_nonneg (mul_nonneg (hU _ mP) (hU _ mQ)) (hH _)

end SuperPolyChar2.Part54CStripPairCover

#print axioms SuperPolyChar2.Part54CStripPairCover.primePair_units
#print axioms SuperPolyChar2.Part54CStripPairCover.weighted_strip_cover
#print axioms SuperPolyChar2.Part54CStripPairCover.weighted_strip_aux_cover
