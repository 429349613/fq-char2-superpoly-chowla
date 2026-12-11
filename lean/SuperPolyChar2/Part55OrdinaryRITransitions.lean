import SuperPolyChar2.Part55OrdinaryRIWindows
import SuperPolyChar2.Part55OrdinaryRIDiscretePair

/-! # Exact finite labels and high-degree operator of the real RI walk -/
namespace SuperPolyChar2.Part55OrdinaryRITransitions

open Finset Polynomial Part55OrdinaryRIFirstChoice
open Part55OrdinaryRIWindows Part55SwitchSieveAssembly
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false

/-- The actual suffix after the selected prime in the tie-broken list.
This operation depends on the label, not just its degree. -/
noncomputable def after {α : Type*} (x : α) : List α → List α
  | [] => []
  | p::L => if x=p then L else after x L

theorem after_exists {α : Type*} {L : List α} {p : α} (hp : p∈L) :
    ∃ H, L=H++p::after p L := by
  induction L with
  | nil => simp at hp
  | cons a L ih =>
    by_cases h : p=a
    · subst a
      refine ⟨[],?_⟩
      simp [after]
    · have ht : p∈L := (List.mem_cons.mp hp).resolve_left h
      obtain ⟨H,E⟩ := ih ht
      exact ⟨a::H,by simpa only [List.cons_append,after,h,↓reduceIte] using congrArg (List.cons a) E⟩

/-- The normalized walk's first-choice enumeration can be grouped over
actual distinct polynomial labels, preserving the suffix at each label. -/
theorem suffixSum_toFinset {α : Type*} (L : List α) (nd : L.Nodup)
    (f : α → List α → ℝ) :
    suffixSum f L = ∑ p ∈ L.toFinset, f p (after p L) := by
  induction L with
  | nil => simp [suffixSum]
  | cons p L ih =>
    have hp := (List.nodup_cons.mp nd).1
    have ht := (List.nodup_cons.mp nd).2
    simp only [List.toFinset_cons,suffixSum,sum_insert (fun h=>hp (List.mem_toFinset.mp h)),after,
      ih ht]
    congr 1
    exact sum_congr rfl (fun q hq => by
      have ne : q≠p := fun eq=>hp (eq ▸ List.mem_toFinset.mp hq)
      simp only [ne,↓reduceIte])

/-- Contribution from actual choices at a given degree, restricted by
any further predicate. That predicate can discard the non-admitted rows. -/
noncomputable def degreeCoefficient (L : List K[X]) (d : ℕ) (pick : K[X]→Prop) : ℝ :=
  ∑ p ∈ L.toFinset.filter (fun p => p.natDegree=d ∧ pick p),
    localDensity p*(Part55OrdinaryRosserMass.euler localDensity (after p L) /
      Part55OrdinaryRosserMass.euler localDensity L)

theorem actual_degree_envelope (h : K[X]) (hn : h≠0) :
    ∃ w : ℕ, 100000≤w ∧ ∀ d z : ℕ, w≤d → d≤z → ∀ (L : List K[X]),
      L.Nodup → L.Pairwise (fun x y=>y.natDegree≤x.natDegree) →
      IsEulerWindow h z L → ∀ pick : K[X]→Prop,
      degreeCoefficient L d pick ≤ (10001/10000:ℝ)*(z:ℝ)/(d:ℝ)^2 := by
  let ε : ℝ := 1/100000
  obtain ⟨w,H⟩ := high_cohort_coefficient h hn (show 0<ε by dsimp [ε]; norm_num)
  refine ⟨max 100000 w,le_max_left _ _,?_⟩
  intro d z wd dz L nd sort is P
  have dw : w≤d := (le_max_right _ _).trans wd
  have big : 100000≤d := (le_max_left _ _).trans wd
  let S := L.toFinset.filter (fun p => p.natDegree=d ∧ P p)
  have B := H d z dw dz L S (fun p=>after p L) nd sort is (by
    intro p hp
    exact ⟨(mem_filter.mp hp).2.1, after_exists (List.mem_toFinset.mp (mem_filter.mp hp).1)⟩)
  have A : (1+ε)^2*((z:ℝ)+1) ≤ (10001/10000:ℝ)*(z:ℝ) := by
    have zbig : (100000:ℝ)≤z := by exact_mod_cast big.trans dz
    have a : (z:ℝ)+1≤(100001/100000:ℝ)*(z:ℝ) := by linarith only [zbig]
    calc _ ≤ _ := mul_le_mul_of_nonneg_left a (by positivity)
         _ = ((1+ε)^2*(100001/100000:ℝ))*(z:ℝ) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [ε]; norm_num) (Nat.cast_nonneg _)
  exact B.trans (div_le_div_of_nonneg_right A (by positivity))

end SuperPolyChar2.Part55OrdinaryRITransitions

#print axioms SuperPolyChar2.Part55OrdinaryRITransitions.suffixSum_toFinset
#print axioms SuperPolyChar2.Part55OrdinaryRITransitions.actual_degree_envelope
