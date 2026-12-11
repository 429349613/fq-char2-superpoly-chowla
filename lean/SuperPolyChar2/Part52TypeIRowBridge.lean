import SuperPolyChar2.Part52ConcreteDivisors
import SuperPolyChar2.Part52WeightedTypeIAtScale
import SuperPolyChar2.Part32d1aAxisSubgroupsAndCrossColl

/-! # Type I rows in the signed numerator are the weighted joint rows -/
namespace SuperPolyChar2.Part52TypeIRowBridge
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46a Part46f Part46h1 Part52ActualInputRows Part52WeightedTypeIExpansion
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
private theorem shift_monic {n : ℕ} (h : K[X]) (hd : h.natDegree<n) (F : K[X])
    (hF : F∈monics K n) : F+h∈monics K n := by
  have H := mem_monic_layer.mp hF
  have d : (F+h).natDegree=n := by
    rw [natDegree_add_eq_left_of_natDegree_lt (H.2 ▸ hd),H.2]
  have lt : h.degree<F.degree := by
    rw [degree_eq_natDegree H.1.ne_zero,H.2]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hd)
  have m : (F+h).Monic := H.1.add_of_left lt
  exact mem_monic_layer.mpr ⟨m,d⟩

omit [CharP K 2] in
theorem shift_sum (h : K[X]) {n : ℕ} (hd : h.natDegree<n) (w : K[X]→ℝ) :
    (∑ F∈monics K n,w (F+h)) = ∑ F∈monics K n,w F := by
  classical
  apply sum_bij (fun F _ => F+h)
  · exact fun F hF => shift_monic h hd F hF
  · intro _ _ _ _ h
    exact add_right_cancel h
  · intro F hF
    have dneg : (-h).natDegree<n := by simpa only [natDegree_neg] using hd
    exact ⟨F+(-h),shift_monic (-h) dneg F hF,by abel⟩
  · intros; rfl

omit [CharP K 2] in
theorem unmarked_row (n u k : ℕ) (h : K[X]) (hd : h.natDegree<n)
    (S : Finset K[X]) (v : K[X]→ℝ) (f : K[X]→ℤ) :
    replacedRow (fun F => (f (F+h):ℝ)*divisorWeight S v (F+h)) n u k =
      ∑ F∈monics K n,
        divisorWeight (Part52ConcreteDivisors.inModuli K u k)
          (Part52ConcreteDivisors.coeffOf (Part52ConcreteDivisors.inCoeff u k)) (F-h)*
        divisorWeight S v F*(f F:ℝ) := by
  rw [←shift_sum h hd]
  unfold replacedRow
  apply sum_congr rfl
  intro F _
  rw [add_sub_cancel_right,←Part52ConcreteDivisors.in_expansion]
  ring

omit [CharP K 2] in
private theorem band_of_prime_dvd {P F : K[X]} (fm : F.Monic) {lo hi d : ℕ}
    (hd : d∈Icc lo hi) (hP : P∈monicIrredFinsetK K d) (hdiv : P∣F) :
    P∈band lo hi F := by
  obtain ⟨pm,pi,pd⟩ := mem_monicIrredFinsetK_iff.mp hP
  apply mem_filter.mpr
  exact ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff fm.ne_zero).mpr
    ⟨pi,pm,hdiv⟩),by simpa only [pd] using mem_Icc.mp hd⟩

omit [CharP K 2] in
private theorem marked_by_division (n u k lo hi : ℕ) (hy : hi≤n)
    (w : K[X]→ℝ) (cop : ∀ D∈Icc lo hi,∀ P∈monicIrredFinsetK K D,
      ∀ m∈Part52ConcreteDivisors.inModuli K u k,IsCoprime P m) :
    replacedMarkedRow w n u k lo hi =
      ∑ D∈Icc lo hi,∑ P∈monicIrredFinsetK K D,∑ F∈monics K n,
        if P∣F then inputWeight u k F*w F else 0 := by
  unfold replacedMarkedRow replacedRow
  rw [←marked_swap (fun P F => inputWeight u k F*w (P*F)) hy]
  rw [show (∑ D∈Icc lo hi,∑ P∈monicIrredFinsetK K D,∑ F∈monics K n,
      if P∣F then inputWeight u k F*w F else 0) =
      ∑ F∈monics K n,∑ D∈Icc lo hi,∑ P∈monicIrredFinsetK K D,
        if P∣F then inputWeight u k F*w F else 0 by
    rw [sum_comm]
    apply sum_congr rfl
    intro D _
    rw [sum_comm]]
  apply sum_congr rfl
  intro F hF
  have fm := (mem_monic_layer.mp hF).1
  have pic (P : K[X]) (hp : P∈band lo hi F) :
      ∃ D∈Icc lo hi,P∈monicIrredFinsetK K D := by
    obtain ⟨hf,hr⟩ := mem_filter.mp hp
    obtain ⟨i,m,_⟩ := (Polynomial.mem_normalizedFactors_iff fm.ne_zero).mp
      (Multiset.mem_toFinset.mp hf)
    exact ⟨P.natDegree,mem_Icc.mpr hr,mem_monicIrredFinsetK_iff.mpr ⟨m,i,rfl⟩⟩
  have pe (P : K[X]) (hp : P∈band lo hi F) : P*(F/P)=F := by
    obtain ⟨_,_,x,e⟩ := (Polynomial.mem_normalizedFactors_iff fm.ne_zero).mp
      (Multiset.mem_toFinset.mp (mem_filter.mp hp).1)
    rw [e,mul_div_cancel_left₀ x (mem_monicIrredFinsetK_iff.mp (pic P hp).choose_spec.2).1.ne_zero]
  have U (P : K[X]) (hp : P∈band lo hi F) : inputWeight u k (F/P)=inputWeight u k F := by
    obtain ⟨D,hD,hP⟩ := pic P hp
    simp only [Part52ConcreteDivisors.in_expansion,divisorWeight]
    apply sum_congr rfl
    intro m hm
    have h : m∣F ↔ m∣F/P := by
      conv_lhs => rw [←pe P hp]
      exact ⟨(cop D hD P hP m hm).symm.dvd_of_dvd_mul_left,
        fun H => dvd_mul_of_dvd_right H P⟩
    simp only [h]
  have eq : (∑ P∈band lo hi F,inputWeight u k (F/P)*w (P*(F/P))) =
      ∑ P∈band lo hi F,inputWeight u k F*w F :=
    sum_congr rfl (fun P hp => by rw [U P hp,pe P hp])
  rw [eq]
  have hu : (Icc lo hi).biUnion (fun D => (monicIrredFinsetK K D).filter (·∣F)) =
      band lo hi F := by
    ext P
    constructor
    · intro hp
      obtain ⟨D,hD,hP⟩ := mem_biUnion.mp hp
      exact band_of_prime_dvd fm hD (mem_filter.mp hP).1 (mem_filter.mp hP).2
    · intro hp
      obtain ⟨D,hD,hP⟩ := pic P hp
      refine mem_biUnion.mpr ⟨D,hD,mem_filter.mpr ⟨hP,?_⟩⟩
      exact ⟨F/P,(pe P hp).symm⟩
  rw [←hu,sum_biUnion]
  · simp only [sum_filter]
  · intro D _ E _ ne
    apply disjoint_left.mpr
    intro P hD hE
    exact ne ((mem_monicIrredFinsetK_iff.mp (mem_filter.mp hD).1).2.2.symm.trans
      (mem_monicIrredFinsetK_iff.mp (mem_filter.mp hE).1).2.2)

omit [CharP K 2] in
theorem marked_row (n u k lo hi : ℕ) (hy : hi≤n) (h : K[X]) (hd : h.natDegree<n)
    (S : Finset K[X]) (v : K[X]→ℝ) (f : K[X]→ℤ)
    (cop : ∀ D∈Icc lo hi,∀ P∈monicIrredFinsetK K D,∀ m∈Part52ConcreteDivisors.inModuli K u k,
      IsCoprime P m) :
    replacedMarkedRow (fun F => (f (F+h):ℝ)*divisorWeight S v (F+h)) n u k lo hi =
      ∑ D∈Icc lo hi,∑ P∈monicIrredFinsetK K D,∑ F∈monics K n,
        if P∣F-h then
          divisorWeight (Part52ConcreteDivisors.inModuli K u k)
            (Part52ConcreteDivisors.coeffOf (Part52ConcreteDivisors.inCoeff u k)) (F-h)*
          divisorWeight S v F*(f F:ℝ) else 0 := by
  rw [marked_by_division _ _ _ _ _ hy _ cop]
  apply sum_congr rfl
  intro D _
  apply sum_congr rfl
  intro P _
  conv_rhs => rw [←shift_sum h hd]
  apply sum_congr rfl
  intro F _
  rw [add_sub_cancel_right,←Part52ConcreteDivisors.in_expansion]
  split_ifs <;> ring

end SuperPolyChar2.Part52TypeIRowBridge
#print axioms SuperPolyChar2.Part52TypeIRowBridge.unmarked_row
#print axioms SuperPolyChar2.Part52TypeIRowBridge.marked_row
