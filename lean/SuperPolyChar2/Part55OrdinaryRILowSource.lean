import SuperPolyChar2.Part55OrdinaryRIFirstChoice

/-! # Exact small-place source for the unmodified RI tables -/
namespace SuperPolyChar2.Part55OrdinaryRILowSource

open Part55OrdinaryRosser Part55OrdinaryRosserMass Part55OrdinaryRINormalized
open Part55OrdinaryRIFirstChoice
open scoped Classical

/-- All selections are accepted when the remaining level exceeds three
times the total degree in the low suffix. -/
theorem room_admits {α : Type*} (d : α→ℕ) (D a : ℕ) (L : List α) (b : Bool)
    (h : a+3*(L.map d).sum<D) : allowed d D a b L := by
  induction L generalizing a b with
  | nil => trivial
  | cons p L ih =>
    simp only [List.map_cons,List.sum_cons] at h
    exact ⟨fun _ => by omega, ih (a+d p) (!b) (by omega)⟩

/-- The exact defect vanishes after the low suffix has room for every
subset. No truncation or replacement of the original signed weight occurs. -/
theorem exhausted_mass {α : Type*} (d : α→ℕ) (g : α→ℝ) (D a : ℕ)
    (L : List α) (b : Bool) (h : a+3*(L.map d).sum<D) :
    localMass d g D a b L = euler g L := by
  induction L generalizing a b with
  | nil => simp [localMass,euler,riCoeff,allowed]
  | cons p L ih =>
    simp only [List.map_cons,List.sum_cons] at h
    rw [localMass_cons,ite_eq_left (show admitted d D a b p from fun _=>by omega),
      ih a b (by omega),ih (a+d p) (!b) (by omega)]
    change euler g L - g p * euler g L = (1-g p)*euler g L
    ring

noncomputable def prefixSum {α : Type*} (f : α→List α→ℝ) : List α→List α→ℝ
  | [], _ => 0
  | p::H, L => f p (H++L) + prefixSum f H L

theorem suffixSum_append {α : Type*} (f : α→List α→ℝ) (H L : List α) :
    suffixSum f (H++L) = prefixSum f H L + suffixSum f L := by
  induction H with
  | nil => simp [prefixSum]
  | cons p H ih =>
    simp only [List.cons_append,suffixSum,prefixSum,ih]
    ring

/-- Exact upper source for the same weights when only the high-place
first-choice sums are expanded. The right Euler ratio restores the low
suffix on the original scale. -/
theorem upper_prefix_source {α : Type*} (d : α→ℕ) (g : α→ℝ) (D a : ℕ)
    (H L : List α) (hg : ∀ p ∈ H++L, g p<1) :
    upper d g D a (H++L) =
      prefixSum (fun p tail =>
        g p*euler g tail*
          (if admitted d D a true p then lower d g D (a+d p) tail else 1)) H L / euler g (H++L)
      + euler g L / euler g (H++L) * upper d g D a L := by
  have hL : ∀ p ∈ L, g p<1 := fun p hp=>hg p (List.mem_append_right H hp)
  have V := (euler_pos_of_lt_one g hL).ne'
  conv_lhs => rw [upper_sum d g D a _ hg,suffixSum_append]
  conv_rhs => rw [upper_sum d g D a L hL]
  field_simp [(euler_pos_of_lt_one g hg).ne']

theorem lower_prefix_source {α : Type*} (d : α→ℕ) (g : α→ℝ) (D a : ℕ)
    (H L : List α) (hg : ∀ p ∈ H++L, g p<1) :
    lower d g D a (H++L) =
      prefixSum (fun p tail => g p*euler g tail*upper d g D (a+d p) tail) H L / euler g (H++L)
      + euler g L / euler g (H++L) * lower d g D a L := by
  have hL : ∀ p ∈ L, g p<1 := fun p hp=>hg p (List.mem_append_right H hp)
  have V := (euler_pos_of_lt_one g hL).ne'
  conv_lhs => rw [lower_sum d g D a _ hg,suffixSum_append]
  conv_rhs => rw [lower_sum d g D a L hL]
  field_simp [(euler_pos_of_lt_one g hg).ne']

theorem low_source_zero {α : Type*} (d : α→ℕ) (g : α→ℝ) (D a : ℕ)
    (L : List α) (h : a+3*(L.map d).sum<D) :
    upper d g D a L = 0 ∧ lower d g D a L = 0 := by
  simp only [upper,lower,defect,exhausted_mass d g D a L _ h,sub_self,neg_zero,zero_div,and_self]

end SuperPolyChar2.Part55OrdinaryRILowSource

#print axioms SuperPolyChar2.Part55OrdinaryRILowSource.upper_prefix_source
#print axioms SuperPolyChar2.Part55OrdinaryRILowSource.lower_prefix_source
#print axioms SuperPolyChar2.Part55OrdinaryRILowSource.low_source_zero
