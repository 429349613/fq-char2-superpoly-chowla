import SuperPolyChar2.Part53ActualU3Twins

/-! # Moving shifts and degree-n binary Goldbach targets count the same pairs -/
namespace SuperPolyChar2.Part53GoldbachShift
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part53ActualU3Twins
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] in
theorem add_eq_iff_eq_shift (P Q h : K[X]) : P+Q=h ↔ Q=P+h := by
  have z : P+P=0 := CharTwo.add_self_eq_zero P
  constructor <;> intro e
  · calc
      Q = (P+P)+Q := by rw [z,zero_add]
      _ = P+h := by rw [add_assoc,e]
  · rw [e,←add_assoc,z,zero_add]

def goldbachPairs (n : ℕ) (h : K[X]) : Finset (K[X] × K[X]) :=
  (monicIrredFinsetK K n ×ˢ monicIrredFinsetK K n).filter (fun p => p.1+p.2=h)

/-- Shift counting is exactly ordered binary Goldbach counting, with
no assumption on the degree-n primes beyond the actual degree layer. -/
theorem goldbach_card_eq_twin {n : ℕ} {h : K[X]}
    (hd : h=0 ∨ h.natDegree<n) :
    (goldbachPairs n h).card=(twinShift n h).card := by
  let e : K[X] ↪ K[X] × K[X] := ⟨fun P => (P,P+h), fun _ _ he => congrArg Prod.fst he⟩
  have S : (twinShift n h).map e=goldbachPairs n h := by
    ext p
    constructor
    · intro hp
      obtain ⟨P,hP,rfl⟩ := mem_map.mp hp
      obtain ⟨ht,hq⟩ := mem_filter.mp hP
      obtain ⟨pm,pi,pd⟩ := mem_monicIrredFinsetK_iff.mp ht
      have hm : (P+h).Monic := by
        rcases hd with rfl|hn
        · simpa using pm
        · exact pm.add_of_left (degree_lt_degree (pd ▸ hn))
      have pe : (P+h).natDegree=n := by
        rcases hd with rfl|hn
        · simpa using pd
        · exact (natDegree_add_eq_left_of_natDegree_lt (pd ▸ hn)).trans pd
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ht,
        mem_monicIrredFinsetK_iff.mpr ⟨hm,hq,pe⟩⟩,(add_eq_iff_eq_shift P (P+h) h).mpr rfl⟩
    · intro hp
      obtain ⟨ht,he⟩ := mem_filter.mp hp
      obtain ⟨hP,hQ⟩ := mem_product.mp ht
      have q := (add_eq_iff_eq_shift p.1 p.2 h).mp he
      refine mem_map.mpr ⟨p.1,mem_filter.mpr ⟨hP,?_⟩,?_⟩
      · exact q ▸ (mem_monicIrredFinsetK_iff.mp hQ).2.1
      · exact Prod.ext rfl q.symm
  rw [←S,card_map]

end
end SuperPolyChar2.Part53GoldbachShift
#print axioms SuperPolyChar2.Part53GoldbachShift.goldbach_card_eq_twin
