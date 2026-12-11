import SuperPolyChar2.Part56DiagonalDoublePole

/-! # Möbius symmetries of the genuine normalized three-pole sum -/
namespace SuperPolyChar2.Part56ThreePoleSymmetry

open Finset Char2Chowla.Part1 Char2Chowla.Part27a1 Part56DiagonalDoublePole
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def domain (K : Type*) [Field K] [Fintype K] : Finset K :=
  univ.filter fun u => u≠0 ∧ u≠1

noncomputable def threeSum (a b c : K) : ℤ :=
  ∑ u ∈ domain K, signZ2 (trK (a/u+b/(u+1)+c*u))

omit [CharP K 2] in
private theorem reindex_involution (f : K→ℤ) (p : K→K)
    (inv : Function.Involutive p) (stable : ∀ u ∈ domain K, p u ∈ domain K) :
    (∑ u∈domain K,f u) = ∑ u∈domain K,f (p u) := by
  refine sum_bij (fun u _=>p u) stable ?_ ?_ ?_
  · intro u _ v _ h
    exact inv.injective h
  · intro v hv
    exact ⟨p v,stable v hv,inv v⟩
  · intro u _
    rw [inv u]

theorem swap_finite (a b c : K) :
    threeSum a b c = signZ2 (trK c)*threeSum b a c := by
  have two (u : K) : u+1+1=u := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have stable (u : K) (hu : u∈domain K) : u+1∈domain K := by
    have H := (mem_filter.mp hu).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro e
      exact H.2 (by simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left e)
    · intro e
      exact H.1 (add_right_cancel (e.trans (zero_add (1:K)).symm))
  unfold threeSum
  rw [reindex_involution _ (fun u=>u+1) two stable,mul_sum]
  refine sum_congr rfl (fun u _ => ?_)
  rw [two]
  have E : a/(u+1)+b/u+c*(u+1)=(b/u+a/(u+1)+c*u)+c := by ring
  rw [E,map_add,signZ2_add,mul_comm]

omit [Fintype K] in
private theorem inverse_phase (a b c u : K) (u0 : u≠0) (u1 : u≠1) :
    a/u⁻¹+b/(u⁻¹+1)+c*u⁻¹=(c/u+b/(u+1)+a*u)+b := by
  have h1 : u+1≠0 := fun j => u1
    (by simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left j)
  have H : u⁻¹+1=(u+1)/u := by field_simp; ring
  have I : b/((u+1)/u)=b+b/(u+1) := by
    rw [div_div_eq_mul_div]
    field_simp
    linear_combination -(CharP.cast_eq_zero K 2)*b
  rw [H,I,div_inv_eq_mul,div_eq_mul_inv c u]
  ring

theorem swap_zero_infty (a b c : K) :
    threeSum a b c = signZ2 (trK b)*threeSum c b a := by
  have stable (u : K) (hu : u∈domain K) : u⁻¹∈domain K := by
    have H := (mem_filter.mp hu).2
    refine mem_filter.mpr ⟨mem_univ _, inv_ne_zero H.1, ?_⟩
    intro e
    exact H.2 (by simpa using congrArg Inv.inv e)
  unfold threeSum
  rw [reindex_involution _ Inv.inv inv_inv stable,mul_sum]
  refine sum_congr rfl (fun u hu => ?_)
  have H := (mem_filter.mp hu).2
  change signZ2 (trK (a/u⁻¹+b/(u⁻¹+1)+c*u⁻¹)) = _
  rw [inverse_phase a b c u H.1 H.2,map_add,signZ2_add,mul_comm]

private theorem abs_phase_cast (x : ZMod 2) : |(signZ2 x : ℝ)|=1 := by
  rcases (by decide : ∀ q : ZMod 2,q=0 ∨ q=1) x with H|H
  · simp [H,signZ2_zero]
  · simp [H,signZ2_one]

theorem abs_swap_finite (a b c : K) :
    |(threeSum a b c:ℝ)|=|(threeSum b a c:ℝ)| := by
  rw [swap_finite a b c,Int.cast_mul,abs_mul,abs_phase_cast,one_mul]

theorem abs_swap_zero_infty (a b c : K) :
    |(threeSum a b c:ℝ)|=|(threeSum c b a:ℝ)| := by
  rw [swap_zero_infty a b c,Int.cast_mul,abs_mul,abs_phase_cast,one_mul]

/-- On the whole repeated-normalized-coefficient locus, the sharp
constant follows from the diagonal elliptic decomposition. There
is no conclusion for the three-way distinct locus. -/
theorem bound_of_repeated (a b c : K) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (eq : a=b ∨ a=c ∨ b=c) :
    |(threeSum a b c:ℝ)|≤4*Real.sqrt (Fintype.card K:ℝ) := by
  rcases eq with ab|ac|bc
  · subst b
    exact diagonal_bound _ _ ha hc
  · subst c
    rw [abs_swap_finite a b a,abs_swap_zero_infty b a a]
    exact diagonal_bound _ _ ha hb
  · subst c
    rw [abs_swap_zero_infty a b b]
    exact diagonal_bound _ _ hb ha

end SuperPolyChar2.Part56ThreePoleSymmetry
#print axioms SuperPolyChar2.Part56ThreePoleSymmetry.swap_finite
#print axioms SuperPolyChar2.Part56ThreePoleSymmetry.swap_zero_infty
#print axioms SuperPolyChar2.Part56ThreePoleSymmetry.bound_of_repeated