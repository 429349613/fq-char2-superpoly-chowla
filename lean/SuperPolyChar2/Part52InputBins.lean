import SuperPolyChar2.Part52DyadicModel
import SuperPolyChar2.Part52ActualJointModel

/-! # The full input sieve bins, including the binary linear places -/
namespace SuperPolyChar2.Part52InputBins
open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part52LocalDensity Part52DyadicModel Part52ActualJointModel
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]

noncomputable def inputBin (K : Type*) [Field K] [Fintype K] (z j : ℕ) : Finset K[X] :=
  primeBand K 1 z ∩ primeBand K (lo z j) (hi z j)

private theorem supported_meta {P : K[X]} {z : ℕ} (hp : P∈primeBand K 1 z) :
    1≤P.natDegree ∧ P.natDegree≤z ∧ P∈monicIrredFinsetK K P.natDegree := by
  obtain ⟨d,hd,hP⟩ := mem_biUnion.mp hp
  have dp := (mem_monicIrredFinsetK_iff.mp hP).2.2
  rw [dp]
  exact ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2,hP⟩

private theorem bin_iff {P : K[X]} {z j : ℕ} :
    P∈inputBin K z j ↔ P∈primeBand K 1 z ∧ lo z j≤P.natDegree ∧ P.natDegree≤hi z j := by
  constructor
  · intro hp
    obtain ⟨d,hd,hP⟩ := mem_biUnion.mp (mem_inter.mp hp).2
    have dp := (mem_monicIrredFinsetK_iff.mp hP).2.2
    rw [dp]
    exact ⟨(mem_inter.mp hp).1,(mem_Icc.mp hd).1,(mem_Icc.mp hd).2⟩
  · rintro ⟨hp,hl,hh⟩
    exact mem_inter.mpr ⟨hp,mem_biUnion.mpr ⟨P.natDegree,mem_Icc.mpr ⟨hl,hh⟩,
      (supported_meta hp).2.2⟩⟩

theorem bins_partition (K : Type*) [Field K] [Fintype K] (z : ℕ) :
    (range (z+1)).biUnion (inputBin K z) = primeBand K 1 z := by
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

theorem bins_disjoint (K : Type*) [Field K] [Fintype K] (z : ℕ) {i j : ℕ} (hne : i≠j) :
    Disjoint (inputBin K z i) (inputBin K z j) := by
  have H {u v : ℕ} (lt : u<v) : Disjoint (inputBin K z u) (inputBin K z v) := by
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

/-- Every subset allowed by the concrete dyadic local truncations
has total prime degree at most four times the cutoff times the
starting depth plus two. This applies to the gap terms as well. -/
theorem input_support_degree (z k : ℕ) (A : Finset K[X])
    (sub : A⊆primeBand K 1 z)
    (cap : ∀ j∈range (z+1), (A∩inputBin K z j).card≤2*(k+j)+2) :
    (∑ P∈A,P.natDegree)≤4*(k+2)*z := by
  classical
  let J := range (z+1)
  let S (j : ℕ) := A∩inputBin K z j
  have part : J.biUnion S=A := by
    ext P
    constructor
    · intro hp
      obtain ⟨j,_,hh⟩ := mem_biUnion.mp hp
      exact (mem_inter.mp hh).1
    · intro hp
      have H : P∈J.biUnion (inputBin K z) := by rw [show J.biUnion (inputBin K z)=_ from bins_partition K z]; exact sub hp
      obtain ⟨j,hj,hh⟩ := mem_biUnion.mp H
      exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hp,hh⟩⟩
  have split : (∑ P∈A,P.natDegree) = ∑ j∈J, ∑ P∈S j,P.natDegree := by
    rw [←part,Finset.sum_biUnion]
    intro i _ j _ hne
    exact (bins_disjoint K z hne).mono inter_subset_right inter_subset_right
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

private theorem band_sum (a z : ℕ) (f : ℕ→ℝ) :
    ∑ P ∈ primeBand K a z, f P.natDegree =
      ∑ j ∈ Icc a z, (Iq K j:ℝ)*f j := by
  classical
  unfold primeBand
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro j _
    rw [sum_congr rfl (fun P hP => congrArg f (mem_monicIrredFinsetK_iff.mp hP).2.2)]
    simp [Iq,nsmul_eq_mul]
  · intro i _ j _ hne
    apply disjoint_left.mpr
    intro P hi hj
    exact hne ((mem_monicIrredFinsetK_iff.mp hi).2.2.symm.trans
      (mem_monicIrredFinsetK_iff.mp hj).2.2)

variable [CharP K 2]

theorem input_mass (z j : ℕ) :
    (∑ P∈inputBin K z j,localProb P)≤2 := by
  let a := lo z j
  let b := hi z j
  have ap : 1≤a := by unfold a lo; exact Nat.succ_le_succ (Nat.zero_le _)
  by_cases h : a≤b
  · have ratio : b≤2*a := by
      unfold b a hi lo
      rw [pow_succ,←Nat.div_div_eq_div_mul]
      omega
    let q : ℝ := qK K
    have qp : 0<q := qK_cast_pos
    have harmon : (∑ d∈Icc a b,(1:ℝ)/(d:ℝ))≤2 := by
      have H := Part32c.sum_inv_Icc_le_log ap h
      have a' : (0:ℝ)<a := by exact_mod_cast (show 0<a by omega)
      have b' : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
      have r : (b:ℝ)/(a:ℝ)≤2 := (div_le_iff₀ a').mpr (by exact_mod_cast ratio)
      have l := Real.log_le_log (div_pos b' a') r
      have lg := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      have ai : (1:ℝ)/(a:ℝ)≤1 := (div_le_one a').mpr (by exact_mod_cast ap)
      linarith only [H,l,lg,ai]
    apply (sum_le_sum_of_subset_of_nonneg
      (show inputBin K z j⊆primeBand K a b from inter_subset_right)
      (fun _ _ _ => by unfold localProb; positivity)).trans
    unfold localProb
    rw [band_sum]
    apply le_trans _ harmon
    apply sum_le_sum
    intro d hd
    have dp := (mem_Icc.mp hd).1
    have dpos : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
    rw [inv_pow,←div_eq_mul_inv]
    apply (div_le_div_iff₀ (pow_pos qp _) dpos).mpr
    rw [one_mul,mul_comm]
    dsimp [q]
    exact_mod_cast Iq_upper_bound (K:=K) (by omega : 0<d)
  · have e : inputBin K z j=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro P hp
      have H := bin_iff.mp hp
      exact h (H.2.1.trans H.2.2)
    rw [e,sum_empty]
    norm_num

/-- The ordinary input survival product has size O(1/z), with all
linear primes retained. -/
theorem survival_upper (z : ℕ) (hz : 1≤z) :
    (∏ P∈primeBand K 1 z,(1-localProb P))≤Real.exp 4/(z:ℝ) := by
  let S := primeBand K 1 z
  let q : ℝ := qK K
  have zp : 0<(z:ℝ) := by exact_mod_cast hz
  have q1 : 1≤q := by dsimp [q]; exact_mod_cast (Fintype.card_pos (α:=K))
  have lower : Real.log (z:ℝ)-4≤∑ P∈S,localProb P := by
    unfold S localProb
    simp only [inv_pow]
    rw [band_sum 1 z (fun d => ((qK K:ℝ)^d)⁻¹)]
    have H := Part32c.sum_Iq_div_qpow_ge (K:=K) (show 1≤(1:ℕ) by decide) hz
    simp only [Nat.cast_one,div_eq_mul_inv,inv_one,mul_one] at H
    have L := Real.log_le_log zp (show (z:ℝ)≤((z+1:ℕ):ℝ) by exact_mod_cast Nat.le_succ z)
    linarith only [H,L]
  have p1 (P : K[X]) : localProb P≤1 := by
    unfold localProb
    apply pow_le_one₀ (by positivity)
    exact (inv_le_one₀ (by linarith : 0<q)).mpr q1
  calc
    _ ≤ ∏ P∈S,Real.exp (-localProb P) := prod_le_prod₀
      (fun P _ => sub_nonneg.mpr (p1 P))
      (fun P _ => by simpa only [sub_eq_add_neg,add_comm (1:ℝ)] using Real.add_one_le_exp (-localProb P))
    _ = Real.exp (-(∑ P∈S,localProb P)) := by rw [←Real.exp_sum,sum_neg_distrib]
    _ ≤ Real.exp (4-Real.log (z:ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_sub,Real.exp_log zp]

end SuperPolyChar2.Part52InputBins
#print axioms SuperPolyChar2.Part52InputBins.input_support_degree

#print axioms SuperPolyChar2.Part52InputBins.survival_upper
