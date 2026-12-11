import SuperPolyChar2.Part52LocalDensity
import SuperPolyChar2.Part52BinMoments

/-! # Concrete dyadic bins and their model gap -/
namespace SuperPolyChar2.Part52DyadicModel

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part52LocalDensity Part52BinMoments Part52ProductEnvelope
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def lo (z j : ℕ) : ℕ := z/2^(j+1)+1
def hi (z j : ℕ) : ℕ := z/2^j

noncomputable def bin (h : K[X]) (z j : ℕ) : Finset K[X] :=
  densityPrimes h z ∩ primeBand K (lo z j) (hi z j)

noncomputable def badProbability (P : K[X]) : ℝ :=
  1/((qK K:ℝ)^P.natDegree-1)

omit [CharP K 2] in
private theorem supported_meta {h P : K[X]} {z : ℕ} (hp : P∈densityPrimes h z) :
    1≤P.natDegree ∧ P.natDegree≤z ∧ P∈monicIrredFinsetK K P.natDegree := by
  obtain ⟨d,hd,hP⟩ := mem_biUnion.mp (mem_filter.mp hp).1
  have dp := (mem_monicIrredFinsetK_iff.mp hP).2.2
  rw [dp]
  exact ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2,hP⟩

omit [CharP K 2] in
private theorem bin_iff {h P : K[X]} {z j : ℕ} :
    P∈bin h z j ↔ P∈densityPrimes h z ∧ lo z j≤P.natDegree ∧ P.natDegree≤hi z j := by
  constructor
  · intro hp
    obtain ⟨d,hd,hP⟩ := mem_biUnion.mp (mem_inter.mp hp).2
    have dp := (mem_monicIrredFinsetK_iff.mp hP).2.2
    rw [dp]
    exact ⟨(mem_inter.mp hp).1,(mem_Icc.mp hd).1,(mem_Icc.mp hd).2⟩
  · rintro ⟨hp,hl,hh⟩
    exact mem_inter.mpr ⟨hp,mem_biUnion.mpr ⟨P.natDegree,mem_Icc.mpr ⟨hl,hh⟩,
      (supported_meta hp).2.2⟩⟩

omit [CharP K 2] in
theorem bins_partition (h : K[X]) (z : ℕ) :
    (range (z+1)).biUnion (bin h z) = densityPrimes h z := by
  classical
  ext P
  constructor
  · intro hp
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
    exact (bin_iff.mp hj).1
  · intro hp
    obtain ⟨dp,dz,_⟩ := supported_meta hp
    have witness : z/2^(z+1)<P.natDegree := by
      rw [Nat.div_eq_of_lt (Nat.lt_two_pow_self.trans
        (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : z<z+1)))]
      omega
    let H : ∃ j : ℕ, z/2^(j+1)<P.natDegree := ⟨z,witness⟩
    let j := Nat.find H
    have jz : j≤z := Nat.find_min' H witness
    have jl : lo z j≤P.natDegree := Nat.find_spec H
    have ju : P.natDegree≤hi z j := by
      cases ej : j with
      | zero => simp [hi,dz]
      | succ i =>
        have hne := Nat.find_min H (show i<j by omega)
        exact le_of_not_gt hne
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),bin_iff.mpr ⟨hp,jl,ju⟩⟩

omit [CharP K 2] in
theorem bins_disjoint (h : K[X]) (z : ℕ) {i j : ℕ} (hne : i≠j) :
    Disjoint (bin h z i) (bin h z j) := by
  have H {u v : ℕ} (lt : u<v) : Disjoint (bin h z u) (bin h z v) := by
    apply disjoint_left.mpr
    intro P hp hq
    have low := (bin_iff.mp hp).2.1
    have up := (bin_iff.mp hq).2.2
    have bound : hi z v≤z/2^(u+1) :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by positivity)
    dsimp [lo] at low
    omega
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact H hh
  · exact (H hh).symm

theorem bin_mass (h : K[X]) (z j : ℕ) :
    (∑ P∈bin h z j,badProbability P)≤3 := by
  by_cases hl : lo z j≤hi z j
  · have ratio : hi z j≤2*lo z j := by
      unfold hi lo
      rw [pow_succ,←Nat.div_div_eq_div_mul]
      omega
    exact degree_bin_mass h z (lo z j) (hi z j) (Nat.succ_le_succ (Nat.zero_le _)) hl ratio
  · have e : bin h z j=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro P hP
      exact hl ((bin_iff.mp hP).2.1.trans (bin_iff.mp hP).2.2)
    simp [e]

theorem bin_model_gap (h : K[X]) (z k : ℕ) :
    let J := range (z+1)
    let L j := expect (bin h z j) badProbability (fun v => binLower v (k+j))
    let U j := expect (bin h z j) badProbability (fun v => binUpper v (k+j))
    let E := (4/3:ℝ)*Real.exp 12*(1/2:ℝ)^(2*k+2)
    densityProduct h z ≤ upper J U ∧
      gap J L U ≤ densityProduct h z * Real.exp E * E := by
  classical
  have non (P : K[X]) : 0≤badProbability P := by
    unfold badProbability
    apply div_nonneg (by norm_num)
    exact sub_nonneg.mpr (one_le_pow₀ (by linarith [qK_cast_ge_two (K:=K)]))
  have half (j : ℕ) (_ : j∈range (z+1)) (P : K[X]) (hp : P∈bin h z j) :
      badProbability P≤1/2 := by
    have big : (4:ℝ)≤(qK K:ℝ)^P.natDegree := by
      exact_mod_cast (mem_filter.mp (bin_iff.mp hp).1).2.2
    unfold badProbability
    apply (div_le_iff₀ (by linarith : 0<(qK K:ℝ)^P.natDegree-1)).mpr
    linarith only [big]
  have H := dyadic_model_gap (range (z+1)) (bin h z) badProbability k
    (by norm_num : (0:ℝ)≤3) non half (fun j _ => bin_mass h z j)
  have V : (∏ j∈range (z+1), ∏ P∈bin h z j, (1-badProbability P)) = densityProduct h z := by
    rw [←prod_biUnion (fun i _ j _ hne => bins_disjoint h z hne),bins_partition]
    rfl
  dsimp only at H ⊢
  rw [V] at H
  norm_num at H
  exact H

/-- The concrete dyadic lower model has a positive dimension-one
mass once the explicit relative gap is at most one half. -/
theorem lower_model_positive {h : K[X]} (h0 : h≠0) {z k : ℕ}
    (hz : max 2 (h.natDegree+1)≤z)
    (small : let E := (4/3:ℝ)*Real.exp 12*(1/2:ℝ)^(2*k+2); Real.exp E*E≤1/2) :
    let J := range (z+1)
    let L j := expect (bin h z j) badProbability (fun v => binLower v (k+j))
    let U j := expect (bin h z j) badProbability (fun v => binUpper v (k+j))
    Real.exp (-(Real.log ((max 2 (h.natDegree+1):ℕ):ℝ)+16))/(2*(z:ℝ))
      ≤ upper J U-gap J L U := by
  dsimp only at small ⊢
  obtain ⟨hU,hgap⟩ := bin_model_gap h z k
  have low := (density_bounds h0 hz).1
  have zpos : 0<(z:ℝ) := by exact_mod_cast (show 0<z by omega)
  have V0 : 0≤densityProduct h z := (div_nonneg (Real.exp_pos _).le zpos.le).trans low
  let E := (4/3:ℝ)*Real.exp 12*(1/2:ℝ)^(2*k+2)
  have scale : densityProduct h z * Real.exp E * E ≤ densityProduct h z*(1/2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left small V0
  have ghalf := hgap.trans scale
  have denom (x : ℝ) : x/(2*(z:ℝ)) = (x/(z:ℝ))/2 := by ring
  rw [denom]
  linarith only [low,hU,ghalf]

private theorem dyadic_sum (k r : ℕ) :
    (∑ j∈range r, ((k+j+1:ℕ):ℝ)/(2:ℝ)^j)≤2*((k:ℝ)+2) := by
  induction r generalizing k with
  | zero => simp; positivity
  | succ r ih =>
    rw [sum_range_succ']
    have tail :
        (∑ j∈range r, ((k+(j+1)+1:ℕ):ℝ)/(2:ℝ)^(j+1)) =
          (1/2:ℝ)*∑ j∈range r, ((k+1+j+1:ℕ):ℝ)/(2:ℝ)^j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [pow_succ,show k+(j+1)+1=k+1+j+1 by omega]
      ring
    rw [tail]
    simp only [pow_zero,div_one,Nat.cast_add,Nat.cast_one] at ⊢
    have H := ih (k+1)
    push_cast at H
    linarith only [H]

omit [CharP K 2] in
/-- Every subset allowed by the concrete dyadic local truncations
has total prime degree at most four times the cutoff times the
starting depth plus two. This applies to the gap terms as well. -/
theorem dyadic_support_degree (h : K[X]) (z k : ℕ) (A : Finset K[X])
    (sub : A⊆densityPrimes h z)
    (cap : ∀ j∈range (z+1), (A∩bin h z j).card≤2*(k+j)+2) :
    (∑ P∈A,P.natDegree)≤4*(k+2)*z := by
  classical
  let J := range (z+1)
  let S (j : ℕ) := A∩bin h z j
  have part : J.biUnion S=A := by
    ext P
    constructor
    · intro hp
      obtain ⟨j,_,hh⟩ := mem_biUnion.mp hp
      exact (mem_inter.mp hh).1
    · intro hp
      have H : P∈J.biUnion (bin h z) := by rw [show J.biUnion (bin h z)=_ from bins_partition h z]; exact sub hp
      obtain ⟨j,hj,hh⟩ := mem_biUnion.mp H
      exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hp,hh⟩⟩
  have split : (∑ P∈A,P.natDegree) = ∑ j∈J, ∑ P∈S j,P.natDegree := by
    rw [←part,Finset.sum_biUnion]
    intro i _ j _ hne
    exact (bins_disjoint h z hne).mono inter_subset_right inter_subset_right
  have termBound (j) (hj : j∈J) : (∑ P∈S j,P.natDegree)≤(2*(k+j)+2)*hi z j := by
    calc
      _ ≤ ∑ _P∈S j,hi z j := sum_le_sum (fun P hP =>
        (bin_iff.mp (mem_inter.mp hP).2).2.2)
      _ = (S j).card*hi z j := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (cap j hj)
  have castHi (j) : (hi z j:ℝ)≤(z:ℝ)/(2:ℝ)^j := by
    apply (le_div_iff₀ (by positivity : 0<(2:ℝ)^j)).mpr
    exact_mod_cast Nat.div_mul_le_self z (2^j)
  rw [split]
  apply (sum_le_sum termBound).trans
  have r : ((∑ j∈J,(2*(k+j)+2)*hi z j : ℕ):ℝ) ≤ (4:ℝ)*((k:ℝ)+2)*(z:ℝ) := by
    push_cast
    calc
      _ ≤ ∑ j∈J, (2*(k+j)+2:ℝ)*((z:ℝ)/(2:ℝ)^j) :=
        sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (castHi j) (by positivity))
      _ = (2*(z:ℝ))*∑ j∈J, ((k+j+1:ℕ):ℝ)/(2:ℝ)^j := by
        rw [mul_sum]; apply sum_congr rfl; intro j _; push_cast; ring
      _ ≤ (2*(z:ℝ))*(2*((k:ℝ)+2)) :=
        mul_le_mul_of_nonneg_left (dyadic_sum k (z+1)) (by positivity)
      _ = _ := by ring
  exact_mod_cast r

end SuperPolyChar2.Part52DyadicModel

#print axioms SuperPolyChar2.Part52DyadicModel.bins_partition
#print axioms SuperPolyChar2.Part52DyadicModel.bins_disjoint
#print axioms SuperPolyChar2.Part52DyadicModel.bin_model_gap
#print axioms SuperPolyChar2.Part52DyadicModel.lower_model_positive
#print axioms SuperPolyChar2.Part52DyadicModel.dyadic_support_degree
