import SuperPolyChar2.Part55OrdinaryRIWindows

/-! # Uniform negligible error from partially consumed degree ties -/
namespace SuperPolyChar2.Part55OrdinaryRITies

open Filter Finset Polynomial Part47e Char2Chowla.Part27b1A Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part55OrdinaryRIWindows Part55SwitchProfile Part55SwitchSieveAssembly
open Part55OrdinaryRosserMass Part55OrdinaryDegreeMeasure
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false

private theorem prod_ge_one_sub_sum {α : Type*} (S : Finset α) (f : α→ℝ)
    (good : ∀ p ∈ S, 0≤f p ∧ f p≤1) :
    1 - (∑ p ∈ S, f p) ≤ ∏ p ∈ S, (1-f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have ap := good p (mem_insert_self _ _)
    have aq (q : α) (hq : q∈S) := good q (mem_insert_of_mem hq)
    have H := mul_le_mul_of_nonneg_left (ih aq) (sub_nonneg.mpr ap.2)
    rw [prod_insert hp,sum_insert hp]
    have C : 0≤∑ q∈S,f q := sum_nonneg fun q hq => (aq q hq).1
    nlinarith [mul_nonneg ap.1 C]

private theorem Vpos (z : ℕ) (h : K[X]) : 0<localSieveProduct z h := by
  unfold localSieveProduct
  apply prod_pos
  intro p hp
  rw [sievePlaces_filter] at hp
  have U : (1:ℝ)<residueUnitCount p := by exact_mod_cast (mem_filter.mp hp).2.2
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ U)

theorem late_degree_product (h : K[X]) :
    ∃ N : ℕ, ∀ d : ℕ, N≤d →
      (1-2/(d:ℝ))*localSieveProduct d h ≤ localSieveProduct (d+1) h := by
  obtain ⟨w,C⟩ := eventually_atTop.mp
    ((scaled_mass_tends (K:=K)).eventually_le_const (by norm_num : (1:ℝ)<2))
  refine ⟨max 1 w,?_⟩
  intro d hd
  have dp : (0:ℝ)<d := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 w).trans hd))
  have dw : w≤d := (le_max_right 1 w).trans hd
  have D : densityMass K d ≤ 2/d := (le_div_iff₀ dp).mpr (by simpa only [mul_comm] using C d dw)
  let E := (sievePlaces (d+1) h).filter (fun p=>p.natDegree=d)
  have ds : Disjoint (sievePlaces d h) E := by
    rw [Finset.disjoint_left]
    intro p a b
    have L := (mem_filter.mp b).2
    unfold sievePlaces at a
    exact (mem_filter.mp a).2.1.ne L
  have sp : sievePlaces d h ∪ E = sievePlaces (d+1) h := by
    ext p
    simp only [E,mem_union,mem_filter,sievePlaces_filter,mem_allPlaces]
    constructor
    · rintro (⟨⟨m,i,l⟩,c⟩ | ⟨⟨⟨m,i,l⟩,c⟩,_⟩)
      · exact ⟨⟨m,i,by omega⟩,c⟩
      · exact ⟨⟨m,i,l⟩,c⟩
    · rintro ⟨⟨m,i,l⟩,c⟩
      by_cases ld : p.natDegree<d
      · exact Or.inl ⟨⟨m,i,ld⟩,c⟩
      · exact Or.inr ⟨⟨⟨m,i,l⟩,c⟩,by omega⟩
  have U (p : K[X]) (hp : p∈E) : 0≤localDensity p ∧ localDensity p≤1 := by
    have H := (mem_filter.mp hp).1
    rw [sievePlaces_filter] at H
    have U : (1:ℝ)<residueUnitCount p := by exact_mod_cast (mem_filter.mp H).2.2
    exact ⟨by unfold localDensity; positivity,(inv_lt_one_of_one_lt₀ U).le⟩
  have mass : (∑ p∈E,localDensity p) ≤ densityMass K d := by
    unfold densityMass
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hP,deg⟩ := mem_filter.mp hp
      rw [sievePlaces_filter] at hP
      obtain ⟨m,i,l⟩ := mem_allPlaces.mp (mem_filter.mp hP).1
      exact mem_monicIrredFinsetK_iff.mpr ⟨m,i,deg⟩
    · intro p hp _
      unfold localDensity
      positivity
  have H := prod_ge_one_sub_sum E localDensity U
  have B : 1-2/(d:ℝ) ≤ ∏ p ∈ E, (1-localDensity p) := (sub_le_sub_left (mass.trans D) 1).trans H
  unfold localSieveProduct
  rw [←sp,prod_union ds]
  exact (mul_le_mul_of_nonneg_right B (Vpos d h).le).trans_eq (mul_comm _ _)

theorem late_suffix_ties_negligible (h : K[X]) :
    ∃ N : ℕ, ∀ d : ℕ, N≤d → ∀ L : List K[X], L.Nodup →
      IsEulerWindow h d L →
      1-2/(d:ℝ) ≤ euler localDensity L/localSieveProduct d h ∧
        euler localDensity L/localSieveProduct d h ≤ 1 := by
  obtain ⟨N,B⟩ := late_degree_product h
  refine ⟨N,?_⟩
  intro d hd L nd win
  have H := euler_bounds h nd win
  have V := Vpos d h
  exact ⟨(le_div_iff₀ V).mpr ((B d hd).trans H.1),
    (div_le_iff₀ V).mpr (by simpa using H.2)⟩

end SuperPolyChar2.Part55OrdinaryRITies

#print axioms SuperPolyChar2.Part55OrdinaryRITies.late_degree_product
#print axioms SuperPolyChar2.Part55OrdinaryRITies.late_suffix_ties_negligible
