import SuperPolyChar2.Part54CTransitionCover
import SuperPolyChar2.Part47dPrimeRemainder

/-! # Actual finite rough-triprime two-box cover -/
namespace SuperPolyChar2.Part54CTriprimeBoxCover

open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part46a Part46f Part47d
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

/-- The public support's finite image has exactly the intended properties,
also on repeated irreducible factors. -/
theorem support_facts {F : K[X]} {z g : ℕ} (hF : F ∈ tripleSupport K z g) :
    F.Monic ∧ F.natDegree=3*z+g ∧ Rough z F ∧ (normalizedFactors F).card=3 := by
  unfold tripleSupport at hF
  obtain ⟨i,hi,t⟩ := mem_biUnion.mp hF
  obtain ⟨j,hj,t⟩ := mem_biUnion.mp t
  obtain ⟨⟨⟨P,Q⟩,R⟩,ht,rfl⟩ := mem_image.mp t
  have H := mem_product.mp ht
  have H' := mem_product.mp H.1
  obtain ⟨mp,ip,dp⟩ := mem_monicIrredFinsetK_iff.mp H'.1
  obtain ⟨mq,iq,dq⟩ := mem_monicIrredFinsetK_iff.mp H'.2
  obtain ⟨mr,ir,dr⟩ := mem_monicIrredFinsetK_iff.mp H.2
  change P.natDegree=z+i at dp
  change Q.natDegree=z+j at dq
  change R.natDegree=z+(g-i-j) at dr
  have hf : normalizedFactors (P*Q*R) = {P,Q,R} := by
    rw [normalizedFactors_mul (mp.mul mq).ne_zero mr.ne_zero,
      normalizedFactors_mul mp.ne_zero mq.ne_zero, normalizedFactors_irreducible ip,
      normalizedFactors_irreducible iq, normalizedFactors_irreducible ir,
      mp.normalize_eq_self, mq.normalize_eq_self, mr.normalize_eq_self]
    simp
  refine ⟨(mp.mul mq).mul mr, ?_, ?_, by simp [hf]⟩
  · rw [(mp.mul mq).natDegree_mul mr, mp.natDegree_mul mq, dp, dq, dr]
    simp only [mem_range] at hi hj
    omega
  · intro T hT
    rw [hf] at hT
    have hs : T=P ∨ T=Q ∨ T=R := by simpa using hT
    rcases hs with rfl | rfl | rfl <;> omega

noncomputable def roughMonics (K : Type*) [Field K] [Fintype K] (z A : ℕ) : Finset K[X] :=
  (monics K A).filter (Rough z)

theorem mem_roughMonics {F : K[X]} {z A : ℕ} :
    F ∈ roughMonics K z A ↔ F.Monic ∧ F.natDegree=A ∧ Rough z F := by
  change (F ∈ (monics K A).filter (Rough z)) ↔ _
  rw [mem_filter]
  constructor
  · rintro ⟨hm,hr⟩
    obtain ⟨P,_,rfl⟩ := mem_image.mp hm
    exact ⟨P.2.1,P.2.2,hr⟩
  · rintro ⟨hm,hd,hr⟩
    exact ⟨mem_image.mpr ⟨⟨F,hm,hd⟩,mem_univ _,rfl⟩,hr⟩

noncomputable def roughPairRow (K : Type*) [Field K] [Fintype K] (z n A : ℕ) :
    Finset (K[X] × K[X]) :=
  roughMonics K z A ×ˢ roughMonics K z (n-A)

theorem tripleSupport_cover {n z g : ℕ} (hn : n=3*z+g) {F : K[X]}
    (hF : F ∈ tripleSupport K z g) :
    ∃ A ∈ Icc z (n/3), ∃ p ∈ roughPairRow K z n A, p.1*p.2=F := by
  obtain ⟨mono,degree,rough,count⟩ := support_facts hF
  obtain ⟨P,V,hprod,hP,_,hV,hz,hle,hd,hVR⟩ :=
    Part54CTransitionCover.rough_three_can_group mono rough count
  have Fdeg := degree.trans hn.symm
  refine ⟨P.natDegree,mem_Icc.mpr ⟨hz,by omega⟩,(P,V),mem_product.mpr ?_,hprod.symm⟩
  refine ⟨mem_roughMonics.mpr ⟨hP,rfl,?_⟩,mem_roughMonics.mpr ⟨hV,hd.trans (by rw [Fdeg]),hVR⟩⟩
  intro p hp
  apply rough
  rw [hprod, normalizedFactors_mul hP.ne_zero hV.ne_zero, Multiset.mem_add]
  exact Or.inl hp

/-- Both rough inputs are units modulo a fixed monic lower-degree shift.
The small-degree coprimality proof follows Part53GeneralFixedBoxes. -/
theorem pairRow_coprime {z n A : ℕ} {h : K[X]} (hm : h.Monic) (small : h.natDegree < z)
    {p : K[X] × K[X]} (hp : p ∈ roughPairRow K z n A) :
    IsCoprime p.1 h ∧ IsCoprime p.2 h := by
  have cop {F : K[X]} (fm : F.Monic) (hz : Rough z F) : IsCoprime F h := by
    have H (S : Multiset K[X]) (hs : ∀ P ∈ S, Irreducible P ∧ z ≤ P.natDegree) :
        IsCoprime S.prod h := by
      induction S using Multiset.induction_on with
      | empty => exact isCoprime_one_left
      | @cons P S ih =>
        have p' := hs P (Multiset.mem_cons_self _ _)
        have cop' : IsCoprime P h := p'.1.coprime_iff_not_dvd.mpr (fun d => by
          have hd := natDegree_le_of_dvd d hm.ne_zero
          omega)
        rw [Multiset.prod_cons]
        exact cop'.mul_left (ih (fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ)))
    rw [←prod_normalizedFactors_monic fm]
    exact H _ (fun P hP => ⟨irreducible_of_normalized_factor P hP,hz P hP⟩)
  obtain ⟨hP,hV⟩ := mem_product.mp hp
  have hP' := mem_roughMonics.mp hP
  have hV' := mem_roughMonics.mp hV
  exact ⟨cop hP'.1 hP'.2.2,cop hV'.1 hV'.2.2⟩

/-- Nonnegative weighted triprime support is covered by the actual rough
rows, with just one sum over short degrees. -/
theorem weighted_triple_cover {n z g : ℕ} (hn : n=3*z+g)
    (H : K[X] → ℝ) (h : K[X]) (hH : ∀ F, 0≤H F) :
    (∑ F ∈ tripleSupport K z g, H (F+h)) ≤
      ∑ A ∈ Icc z (n/3), ∑ p ∈ roughPairRow K z n A, H (p.1*p.2+h) := by
  let T : Finset (Σ _A : ℕ, K[X] × K[X]) :=
    (Icc z (n/3)).sigma (roughPairRow K z n)
  let product (p : Σ _A : ℕ, K[X] × K[X]) : K[X] := p.2.1*p.2.2
  have H' := Part54CTransitionCover.sum_over_cover (tripleSupport K z g) T product
    (fun F => H (F+h)) (fun F => hH (F+h)) (fun F hF => by
      obtain ⟨A,hA,p,hp,he⟩ := tripleSupport_cover hn hF
      exact ⟨⟨A,p⟩,mem_sigma.mpr ⟨hA,hp⟩,he⟩)
  simpa only [T,product,sum_sigma'] using H'

end SuperPolyChar2.Part54CTriprimeBoxCover

#print axioms SuperPolyChar2.Part54CTriprimeBoxCover.support_facts
#print axioms SuperPolyChar2.Part54CTriprimeBoxCover.tripleSupport_cover
#print axioms SuperPolyChar2.Part54CTriprimeBoxCover.pairRow_coprime
#print axioms SuperPolyChar2.Part54CTriprimeBoxCover.weighted_triple_cover
