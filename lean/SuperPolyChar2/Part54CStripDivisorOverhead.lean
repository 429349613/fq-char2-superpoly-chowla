import SuperPolyChar2.Part54CStripGcd
import SuperPolyChar2.Part36b1bRarePairsAndDivisors

/-! # Uniform divisor overhead for the squarefree-completion error -/
namespace SuperPolyChar2.Part54CStripDivisorOverhead
open Finset Polynomial UniqueFactorizationMonoid Part36b1b
open scoped Classical BigOperators
variable {K : Type*} [Field K] [Fintype K]

theorem omega_shifted_bound {c : K[X]} (hm : c.Monic) (hs : Squarefree c) (B : ℕ) :
    B*(normalizedFactors c).toFinset.card ≤
      c.natDegree + B*(monicDegLeFinsetK K B).card := by
  let S := (normalizedFactors c).toFinset
  let L := S.filter (fun p => B ≤ p.natDegree)
  let R := S.filter (fun p => ¬B ≤ p.natDegree)
  have nodes := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
  have E : (∏ p ∈ S,p) = c := by
    unfold S Finset.prod
    rw [Multiset.toFinset_val,Multiset.map_id',Multiset.dedup_eq_self.mpr nodes]
    exact (prod_normalizedFactors_eq hm.ne_zero).trans hm.normalize_eq_self
  have mon (p : K[X]) (hp : p ∈ S) : p.Monic :=
    ((Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp (Multiset.mem_toFinset.mp hp)).2.1
  have sumdeg : (∏ p ∈ S,p).natDegree = ∑ p ∈ S,p.natDegree := by
    simpa only [id_eq] using (natDegree_prod_of_monic S id mon)
  rw [E] at sumdeg
  have partition : L.card + R.card = S.card :=
    Finset.card_filter_add_card_filter_not (s:=S) (p:=fun p => B ≤ p.natDegree)
  have capL : B*L.card ≤ c.natDegree := by
    calc
      _ = ∑ p ∈ L, B := by simp [mul_comm]
      _ ≤ ∑ p ∈ L, p.natDegree :=
        sum_le_sum fun p hp => (mem_filter.mp hp).2
      _ ≤ ∑ p ∈ S, p.natDegree :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := sumdeg.symm
  have capR : R.card ≤ (monicDegLeFinsetK K B).card := by
    apply card_le_card
    intro p hp
    obtain ⟨h,m⟩ := mem_filter.mp hp
    exact mem_monicDegLeFinsetK.mpr ⟨mon p h, (Nat.lt_of_not_ge m).le⟩
  change B*S.card ≤ _
  rw [← partition,mul_add]
  exact add_le_add capL (Nat.mul_le_mul_left _ capR)

theorem omega_le_const_add_div {c : K[X]} (hm : c.Monic) (hs : Squarefree c)
    {B : ℕ} (hB : 0 < B) :
    (normalizedFactors c).toFinset.card ≤ (monicDegLeFinsetK K B).card + c.natDegree / B := by
  have q := omega_shifted_bound hm hs B
  have E : B * ((normalizedFactors c).toFinset.card - (monicDegLeFinsetK K B).card)
      ≤ c.natDegree := by
    rw [Nat.mul_sub]
    omega
  have d : (normalizedFactors c).toFinset.card - (monicDegLeFinsetK K B).card ≤
      c.natDegree / B :=
    (Nat.le_div_iff_mul_le hB).mpr (by simpa only [mul_comm] using E)
  omega

end SuperPolyChar2.Part54CStripDivisorOverhead
#print axioms SuperPolyChar2.Part54CStripDivisorOverhead.omega_le_const_add_div
