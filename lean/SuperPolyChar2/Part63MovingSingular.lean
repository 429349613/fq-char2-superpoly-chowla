import SuperPolyChar2.Part63EulerRelative
import Char2Chowla.Part27b2ABinPackAndRankinFq
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-! Actual degree-ordered singular product for every fixed even
characteristic field, bounded below uniformly in the admissible target. -/
namespace SuperPolyChar2.Part63
open Filter Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open EulerRelative
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def movingPrimePrefix (K : Type*) [Field K] [Fintype K] (d : ℕ) : Finset K[X] :=
  (range (d+1)).biUnion (monicIrredFinsetK K)

omit [CharP K 2] in
theorem mem_movingPrimePrefix {d : ℕ} {P : K[X]} :
    P ∈ movingPrimePrefix K d ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d := by
  unfold movingPrimePrefix
  rw [mem_biUnion]
  constructor
  · rintro ⟨e,he,hP⟩
    obtain ⟨pm,pi,pd⟩ := mem_monicIrredFinsetK_iff.mp hP
    exact ⟨pm,pi,pd.le.trans (Nat.lt_succ_iff.mp (mem_range.mp he))⟩
  · rintro ⟨pm,pi,pd⟩
    exact ⟨P.natDegree,mem_range.mpr (Nat.lt_succ_of_le pd),
      mem_monicIrredFinsetK_iff.mpr ⟨pm,pi,rfl⟩⟩

def movingPrefixProduct (d : ℕ) (h : K[X]) : ℝ :=
  ∏ P ∈ movingPrimePrefix K d, sigma (size P) (P ∣ h)

def movingSingular (h : K[X]) : ℝ :=
  ⨅ k : ℕ, movingPrefixProduct (h.natDegree+k) h

theorem movingPrefixProduct_ge_ninth (d : ℕ) {h : K[X]}
    (hadm : qK K = 2 → X*(X+1) ∣ h) : (1:ℝ)/9 ≤ movingPrefixProduct d h := by
  apply prod_sigma_ge_ninth (fun P hP => (mem_movingPrimePrefix.mp hP).1)
  intro P hP
  obtain ⟨pm,pi,_⟩ := mem_movingPrimePrefix.mp hP
  exact allowed_of_irreducible pi (hit_at_two pm pi hadm)

theorem movingSingular_ge_ninth {h : K[X]}
    (hadm : qK K = 2 → X*(X+1) ∣ h) : (1:ℝ)/9 ≤ movingSingular h :=
  le_ciInf fun k => movingPrefixProduct_ge_ninth (h.natDegree+k) hadm

theorem movingPrefixProduct_antitone_after {h : K[X]} (h0 : h ≠ 0)
    (hadm : qK K = 2 → X*(X+1) ∣ h) :
    Antitone (fun k => movingPrefixProduct (h.natDegree+k) h) := by
  intro a b hab
  let A := movingPrimePrefix K (h.natDegree+a)
  let B := movingPrimePrefix K (h.natDegree+b)
  have hs : A ⊆ B := by
    intro P hP
    obtain ⟨hm,hi,hd⟩ := mem_movingPrimePrefix.mp hP
    exact mem_movingPrimePrefix.mpr ⟨hm,hi,hd.trans (Nat.add_le_add_left hab _)⟩
  have htail : (∏ P ∈ B \ A, sigma (size P) (P∣h)) ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro P hP
      obtain ⟨hm,hi,_⟩ := mem_movingPrimePrefix.mp (mem_sdiff.mp hP).1
      exact (sigma_pos (allowed_of_irreducible hi (hit_at_two hm hi hadm))).le
    · intro P hP
      obtain ⟨hm,hi,_⟩ := mem_movingPrimePrefix.mp (mem_sdiff.mp hP).1
      have hmiss : ¬ P ∣ h := fun hp =>
        (mem_sdiff.mp hP).2 (mem_movingPrimePrefix.mpr
          ⟨hm,hi,(natDegree_le_of_dvd hp h0).trans (Nat.le_add_right ..)⟩)
      rw [sigma,ite_eq_right hmiss]
      exact sub_le_self _ (by positivity)
  change (∏ P ∈ B, sigma (size P) (P∣h)) ≤ movingPrefixProduct (h.natDegree+a) h
  rw [← Finset.prod_sdiff hs, mul_comm]
  exact mul_le_of_le_one_right ((by norm_num : 0 ≤ (1:ℝ)/9).trans
    (movingPrefixProduct_ge_ninth _ hadm)) htail

theorem movingPrefixProduct_tendsto {h : K[X]} (h0 : h ≠ 0)
    (hadm : qK K = 2 → X*(X+1) ∣ h) :
    Tendsto (fun d => movingPrefixProduct d h) atTop (𝓝 (movingSingular h)) := by
  let d := h.natDegree
  have bd : BddBelow (Set.range (fun k : ℕ => movingPrefixProduct (d+k) h)) := by
    refine ⟨(1:ℝ)/9, ?_⟩
    intro x hx
    obtain ⟨k,hk⟩ := hx
    rw [← hk]
    exact movingPrefixProduct_ge_ninth (d+k) hadm
  have H : Tendsto (fun k => movingPrefixProduct (d+k) h) atTop (𝓝 (movingSingular h)) :=
    tendsto_atTop_ciInf (movingPrefixProduct_antitone_after h0 hadm) bd
  have shift : Tendsto (fun n : ℕ => n-d) atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop (j+d)] with n hn
    omega
  apply (H.comp shift).congr'
  filter_upwards [eventually_ge_atTop d] with n hn
  change movingPrefixProduct (d+(n-d)) h= movingPrefixProduct n h
  rw [Nat.add_sub_of_le hn]

end
end SuperPolyChar2.Part63
