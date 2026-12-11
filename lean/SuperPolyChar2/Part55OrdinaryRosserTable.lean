import SuperPolyChar2.Part55OrdinaryRosserGeometry

/-! # Finite ordinary-sieve coefficients on actual polynomial divisors -/
namespace SuperPolyChar2.Part55OrdinaryRosserTable

open Finset Polynomial UniqueFactorizationMonoid
open Part55OrdinaryRosser Part55OrdinaryRosserGeometry
open scoped Classical

variable {K : Type*} [Field K]

private theorem eq_of_sublist_mem {α : Type*} (L : List α) :
    L.Nodup → ∀ {S T : List α}, List.Sublist S L → List.Sublist T L →
      (∀ x, x ∈ S ↔ x ∈ T) → S=T := by
  induction L with
  | nil => intro _ S T hs ht _; rw [List.sublist_nil.mp hs,List.sublist_nil.mp ht]
  | cons p L ih =>
    intro nd S T hs ht H
    have np := (List.nodup_cons.mp nd).1
    have ndL := (List.nodup_cons.mp nd).2
    rcases List.sublist_cons_iff.mp hs with s | ⟨S,rfl,s⟩ <;>
      rcases List.sublist_cons_iff.mp ht with t | ⟨T,rfl,t⟩
    · exact ih ndL s t H
    · exact (np (s.subset ((H p).mpr (by simp)))).elim
    · exact (np (t.subset ((H p).mp (by simp)))).elim
    · congr 1
      apply ih ndL s t
      intro x
      by_cases xp : x=p
      · subst x
        exact iff_of_false (fun m=>np (s.subset m)) (fun m=>np (t.subset m))
      · simpa only [List.mem_cons,xp,false_or] using H x

/-- Distinct selected lists yield distinct actual moduli. This remains
true when some or all of their labels have identical degrees. -/
theorem product_injective_on_sublists (P : List K[X]) (nd : P.Nodup)
    (pI : ∀ p ∈ P, Irreducible p) (pM : ∀ p ∈ P, p.Monic) :
    (↑P.sublists'.toFinset : Set (List K[X])).InjOn List.prod := by
  intro S hS T hT e
  have s := List.mem_sublists'.mp (List.mem_toFinset.mp hS)
  have t := List.mem_sublists'.mp (List.mem_toFinset.mp hT)
  have E := congrArg normalizedFactors e
  rw [list_factors S (fun p hp=>pI p (s.subset hp)) (fun p hp=>pM p (s.subset hp)),
      list_factors T (fun p hp=>pI p (t.subset hp)) (fun p hp=>pM p (t.subset hp))] at E
  apply eq_of_sublist_mem P nd s t
  intro x
  change x ∈ (S : Multiset K[X]) ↔ x ∈ (T : Multiset K[X])
  rw [E]

private theorem sublists_filter {α : Type*} (hit : α → Bool) (P : List α) :
    (P.filter hit).sublists' = P.sublists'.filter (fun S => S.all hit) := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    by_cases v : hit p = true
    · simp only [List.filter_cons,v,↓reduceIte,List.sublists'_cons,List.filter_append,List.filter_map,
        Function.comp_def,List.all_cons,Bool.true_and,ih]
    · have v' : hit p = false := Bool.eq_false_iff.mpr v
      simp only [List.filter_cons,v',Bool.false_eq_true,↓reduceIte,List.sublists'_cons,
        List.filter_append,List.filter_map,Function.comp_def,List.all_cons,Bool.false_and,
        List.filter_false,List.map_nil,List.append_nil,ih]

noncomputable def selected (P : List K[X]) (D : ℕ) (b : Bool) : Finset (List K[X]) :=
  P.sublists'.toFinset.filter (fun L => riCoeff natDegree D 0 b L ≠ 0)

noncomputable def support (P : List K[X]) (D : ℕ) (b : Bool) : Finset K[X] :=
  (selected P D b).image List.prod

noncomputable def coefficient (P : List K[X]) (D : ℕ) (b : Bool) (m : K[X]) : ℝ :=
  ∑ L ∈ (selected P D b).filter (fun L => L.prod=m), riCoeff natDegree D 0 b L

theorem coeff_value (P : List K[X]) (nd : P.Nodup)
    (pI : ∀ p ∈ P, Irreducible p) (pM : ∀ p ∈ P, p.Monic)
    {D : ℕ} {b : Bool} {L : List K[X]} (ml : L ∈ selected P D b) :
    coefficient P D b L.prod = riCoeff natDegree D 0 b L := by
  have i := product_injective_on_sublists P nd pI pM
  unfold coefficient
  have f : (selected P D b).filter (fun T : List K[X] => T.prod=L.prod) = {L} := by
    ext T
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨m,e⟩
      exact i (mem_filter.mp m).1 (mem_filter.mp ml).1 e
    · rintro rfl
      exact ⟨ml,rfl⟩
  rw [f,sum_singleton]

theorem coefficient_bound (P : List K[X]) (nd : P.Nodup)
    (pI : ∀ p ∈ P, Irreducible p) (pM : ∀ p ∈ P, p.Monic)
    {D : ℕ} {b : Bool} {m : K[X]} (hm : m ∈ support P D b) :
    |coefficient P D b m| ≤ 1 := by
  obtain ⟨L,ml,rfl⟩ := mem_image.mp hm
  rw [coeff_value P nd pI pM ml,riCoeff]
  split <;> simp [abs_pow]

theorem polynomial_divisor_sum (P : List K[X]) (nd : P.Nodup)
    (pI : ∀ p ∈ P, Irreducible p) (pM : ∀ p ∈ P, p.Monic)
    (D : ℕ) (b : Bool) {x : K[X]} (xn : x≠0) :
    (∑ m ∈ (support P D b).filter (fun m => m∣x), coefficient P D b m) =
      riMass natDegree D 0 b (hitList P x) := by
  have inj := product_injective_on_sublists P nd pI pM
  have good {L : List K[X]} (hl : L ∈ P.sublists'.toFinset) :
      L.prod ∣ x ↔ ∀ p ∈ L, p ∣ x := by
    have s := List.mem_sublists'.mp (List.mem_toFinset.mp hl)
    have F := list_factors L (fun p hp=>pI p (s.subset hp)) (fun p hp=>pM p (s.subset hp))
    have nz : L.prod ≠ 0 := List.prod_ne_zero (fun h0 => (pI 0 (s.subset h0)).ne_zero rfl)
    rw [dvd_iff_normalizedFactors_le_normalizedFactors nz xn,F,
      Multiset.le_iff_subset (Multiset.coe_nodup.mpr (s.nodup nd))]
    exact ⟨fun h p hp => dvd_of_mem_normalizedFactors (h hp),
      fun h p hp => (Polynomial.mem_normalizedFactors_iff xn).mpr ⟨pI p (s.subset hp),pM p (s.subset hp),h p hp⟩⟩
  have image : (support P D b).filter (fun m=>m∣x) =
      ((selected P D b).filter (fun L=>L.prod∣x)).image List.prod := by
    ext m
    simp only [support,mem_filter,mem_image]
    aesop
  have inj' : (↑((selected P D b).filter (fun L=>L.prod∣x)) : Set (List K[X])).InjOn List.prod := by
    intro L hL T hT eq
    exact inj (mem_filter.mp (mem_filter.mp hL).1).1 (mem_filter.mp (mem_filter.mp hT).1).1 eq
  rw [image,sum_image inj']
  trans ∑ L ∈ (selected P D b).filter (fun L=>L.prod∣x), riCoeff natDegree D 0 b L
  · exact sum_congr rfl (fun L hL => coeff_value P nd pI pM (mem_filter.mp hL).1)
  have f : (selected P D b).filter (fun L=>L.prod∣x) =
      (hitList P x).sublists'.toFinset.filter (fun L=>riCoeff natDegree D 0 b L ≠ 0) := by
    ext L
    simp only [selected,hitList,sublists_filter,List.mem_toFinset,List.mem_filter,mem_filter,
      List.all_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨⟨h₁,(good (List.mem_toFinset.mpr h₁)).mp h₃⟩,h₂⟩
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨⟨h₁,h₃⟩,(good (List.mem_toFinset.mpr h₁)).mpr h₂⟩
  rw [f,sum_filter]
  unfold riMass
  have nd' : (hitList P x).sublists'.Nodup := List.nodup_sublists'.mpr (nd.filter _)
  rw [←List.sum_toFinset (riCoeff natDegree D 0 b) nd']
  exact sum_congr rfl (fun L _ => by split <;> simp_all)

end SuperPolyChar2.Part55OrdinaryRosserTable

#print axioms SuperPolyChar2.Part55OrdinaryRosserTable.coefficient_bound
#print axioms SuperPolyChar2.Part55OrdinaryRosserTable.polynomial_divisor_sum
