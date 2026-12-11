import SuperPolyChar2.Part55OrdinaryRINormalized

/-! # Exact first-choice sums over all earlier labels and each true suffix -/
namespace SuperPolyChar2.Part55OrdinaryRIFirstChoice

open Part55OrdinaryRosser Part55OrdinaryRosserMass Part55OrdinaryRINormalized
open scoped Classical

noncomputable def suffixSum {α : Type*} (f : α→List α→ℝ) : List α→ℝ
  | [] => 0
  | p::L => f p L + suffixSum f L

theorem upper_sum {α : Type*} (d : α→ℕ) (g : α→ℝ) (D a : ℕ) (L : List α)
    (hg : ∀ p ∈ L, g p<1) :
    upper d g D a L = (suffixSum (fun p tail =>
      g p*euler g tail *
        (if admitted d D a true p then lower d g D (a+d p) tail else 1)) L)/euler g L := by
  unfold upper
  congr 1
  induction L with
  | nil => simp [defect,localMass,euler,riCoeff,allowed,suffixSum]
  | cons p L ih =>
    have H : ∀ q ∈ L, g q<1 := fun q hq=>hg q (by simp [hq])
    have V := (euler_pos_of_lt_one g H).ne'
    rw [defect_cons,suffixSum,←ih H]
    by_cases A : admitted d D a true p
    · simp only [A,↓reduceIte,lower,Bool.not_true]
      field_simp
      ring
    · simp [A,add_comm]

theorem lower_sum {α : Type*} (d : α→ℕ) (g : α→ℝ) (D a : ℕ) (L : List α)
    (hg : ∀ p ∈ L, g p<1) :
    lower d g D a L = (suffixSum (fun p tail =>
      g p*euler g tail*upper d g D (a+d p) tail) L)/euler g L := by
  unfold lower
  congr 1
  induction L with
  | nil => simp [defect,localMass,euler,riCoeff,allowed,suffixSum]
  | cons p L ih =>
    have H : ∀ q ∈ L, g q<1 := fun q hq=>hg q (by simp [hq])
    have V := (euler_pos_of_lt_one g H).ne'
    rw [defect_cons,suffixSum,←ih H]
    simp only [show admitted d D a false p by simp [admitted],↓reduceIte,upper,Bool.not_false]
    field_simp
    ring

end SuperPolyChar2.Part55OrdinaryRIFirstChoice

#print axioms SuperPolyChar2.Part55OrdinaryRIFirstChoice.upper_sum
#print axioms SuperPolyChar2.Part55OrdinaryRIFirstChoice.lower_sum
