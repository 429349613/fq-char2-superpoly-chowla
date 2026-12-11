import SuperPolyChar2.Part55OrdinaryBuchstab
import Mathlib.Data.List.Sublists

/-! # Degree-ordered Rosser--Iwaniec weights (finite pointwise part) -/
namespace SuperPolyChar2.Part55OrdinaryRosser

open Polynomial
open scoped Classical

/-- A test at the selected position accounts for two extra copies of its
degree. Upper and lower weights test alternate positions. -/
def admitted {α : Type*} (deg : α → ℕ) (lim acc : ℕ) (upper : Bool) (p : α) : Prop :=
  upper = true → acc + 3*deg p < lim

def allowed {α : Type*} (deg : α → ℕ) (lim : ℕ) : ℕ → Bool → List α → Prop
  | _, _, [] => True
  | a, b, p::L => admitted deg lim a b p ∧ allowed deg lim (a+deg p) (!b) L

noncomputable def riCoeff {α : Type*} (deg : α → ℕ) (lim acc : ℕ) (upper : Bool)
    (L : List α) : ℝ :=
  if allowed deg lim acc upper L then (-1)^L.length else 0

/-- Enumerate subsets of a list of hit labels, preserving the original
order and counting no multiplicity when the input list is nodup. -/
noncomputable def riMass {α : Type*} (deg : α → ℕ) (lim acc : ℕ) (upper : Bool)
    (L : List α) : ℝ :=
  (L.sublists'.map (riCoeff deg lim acc upper)).sum

theorem riMass_nil {α : Type*} (deg : α → ℕ) (D a : ℕ) (b : Bool) :
    riMass deg D a b [] = 1 := by simp [riMass,riCoeff,allowed]

private theorem sum_neg_map {α : Type*} (f : α → ℝ) (L : List α) :
    (L.map (fun x => -f x)).sum = -(L.map f).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem riMass_cons {α : Type*} (deg : α → ℕ) (D a : ℕ) (b : Bool) (p : α) (L : List α) :
    riMass deg D a b (p::L) = riMass deg D a b L -
      if admitted deg D a b p then riMass deg D (a+deg p) (!b) L else 0 := by
  have H (S : List α) : riCoeff deg D a b (p::S) =
      if admitted deg D a b p then -riCoeff deg D (a+deg p) (!b) S else 0 := by
    by_cases hp : admitted deg D a b p
    · simp only [riCoeff, allowed, hp,true_and,↓reduceIte,List.length_cons,pow_succ,mul_neg_one]
      split <;> simp
    · simp [riCoeff,allowed,hp]
  unfold riMass
  rw [List.sublists'_cons,List.map_append,List.sum_append,List.map_map]
  by_cases hp : admitted deg D a b p
  · simp only [Function.comp_def,H,hp,↓reduceIte,sum_neg_map,sub_eq_add_neg]
  · have V : (List.map (riCoeff deg D a b ∘ List.cons p) L.sublists').sum = 0 := by
      simp [Function.comp_def,H,hp]
    rw [V,ite_eq_right hp,add_zero,sub_zero]

/-- The strict pointwise bounds hold for every finite hit list,
including arbitrary tie breaking between equal degrees. They do not
involve any estimate for the sieve main term. -/
theorem pointwise {α : Type*} (deg : α → ℕ) (D : ℕ) (L : List α) :
    ∀ a : ℕ, riMass deg D a false L ≤ (if L=[] then 1 else 0) ∧
      (if L=[] then 1 else 0) ≤ riMass deg D a true L := by
  induction L with
  | nil => intro a; simp [riMass_nil]
  | cons p L ih =>
    intro a
    have h₁ := ih a
    have h₂ := ih (a+deg p)
    simp only [List.cons_ne_nil,↓reduceIte]
    constructor
    · rw [riMass_cons,ite_eq_left (by simp [admitted] : admitted deg D a false p)]
      simp only [Bool.not_false]
      linarith only [h₁.1,h₂.2]
    · rw [riMass_cons]
      by_cases hp : admitted deg D a true p
      · rw [ite_eq_left hp]
        simp only [Bool.not_true]
        linarith only [h₁.2,h₂.1]
      · rw [ite_eq_right hp,sub_zero]
        refine le_trans ?_ h₁.2
        split <;> norm_num

/-- In the polynomial sieve the hit list is obtained by exactly the
divisibility test on the same chosen ordered list of monic primes. -/
noncomputable def hitList {K : Type*} [Field K] (P : List K[X]) (x : K[X]) : List K[X] :=
  P.filter (fun p => decide (p ∣ x))

theorem polynomial_pointwise {K : Type*} [Field K] (P : List K[X]) (D : ℕ) (x : K[X]) :
    riMass natDegree D 0 false (hitList P x) ≤ (if ∀ p ∈ P, ¬p∣x then 1 else 0) ∧
      (if ∀ p ∈ P, ¬p∣x then 1 else 0) ≤ riMass natDegree D 0 true (hitList P x) := by
  have E : hitList P x=[] ↔ ∀ p ∈ P, ¬p∣x := by
    rw [hitList,List.filter_eq_nil_iff]
    simp
  simpa only [E] using pointwise natDegree D (hitList P x) 0

end SuperPolyChar2.Part55OrdinaryRosser

#print axioms SuperPolyChar2.Part55OrdinaryRosser.pointwise
#print axioms SuperPolyChar2.Part55OrdinaryRosser.polynomial_pointwise
