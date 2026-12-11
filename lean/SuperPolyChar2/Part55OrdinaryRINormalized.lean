import SuperPolyChar2.Part55OrdinaryRosserMass

/-! # The finite normalized terminal walk and its exact local factors -/
namespace SuperPolyChar2.Part55OrdinaryRINormalized

open Part55OrdinaryRosser Part55OrdinaryRosserMass
open scoped Classical

noncomputable def upper {α : Type*} (d : α→ℕ) (g : α→ℝ) (D a : ℕ) (L : List α) : ℝ :=
  defect d g D a true L / euler g L
noncomputable def lower {α : Type*} (d : α→ℕ) (g : α→ℝ) (D a : ℕ) (L : List α) : ℝ :=
  -(defect d g D a false L) / euler g L

theorem euler_pos_of_lt_one {α : Type*} (g : α→ℝ) {L : List α} (hg : ∀ p ∈ L, g p<1) :
    0<euler g L := by
  unfold euler
  apply List.prod_pos
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact sub_pos.mpr (hg p hp)

theorem normalized_pos {α : Type*} (d : α→ℕ) (g : α→ℝ) (D a : ℕ) (L : List α)
    (hg : ∀ p ∈ L, 0≤g p ∧ g p<1) : 0≤lower d g D a L ∧ 0≤upper d g D a L := by
  have H := defect_sign d g D L (fun p hp=>⟨(hg p hp).1,(hg p hp).2.le⟩) a
  have V := (euler_pos_of_lt_one g (fun p hp => (hg p hp).2)).le
  exact ⟨div_nonneg (neg_nonneg.mpr H.1) V,div_nonneg H.2 V⟩

private theorem euler_cons {α : Type*} (g : α→ℝ) (p : α) (L : List α) :
    euler g (p::L)=(1-g p)*euler g L := rfl

theorem upper_cons {α : Type*} (d : α→ℕ) (g : α→ℝ) (D a : ℕ) (p : α) (L : List α)
    (h : g p<1) (hL : ∀ q ∈ L, g q<1) :
    upper d g D a (p::L) =
      upper d g D a L/(1-g p) +
        (g p/(1-g p)) * (if admitted d D a true p then lower d g D (a+d p) L else 1) := by
  unfold upper lower
  rw [defect_cons,euler_cons]
  have vp := (euler_pos_of_lt_one g hL).ne'
  have pp := (sub_pos.mpr h).ne'
  by_cases h : admitted d D a true p
  · simp only [h,↓reduceIte,Bool.not_true]
    field_simp
  · simp only [h,↓reduceIte]
    field_simp

theorem lower_cons {α : Type*} (d : α→ℕ) (g : α→ℝ) (D a : ℕ) (p : α) (L : List α)
    (h : g p<1) (hL : ∀ q ∈ L, g q<1) :
    lower d g D a (p::L) =
      lower d g D a L/(1-g p) +
        (g p/(1-g p)) * upper d g D (a+d p) L := by
  unfold upper lower
  rw [defect_cons,euler_cons,ite_eq_left (by simp [admitted] : admitted d D a false p)]
  simp only [Bool.not_false]
  have vp := (euler_pos_of_lt_one g hL).ne'
  have pp := (sub_pos.mpr h).ne'
  field_simp
  ring

end SuperPolyChar2.Part55OrdinaryRINormalized

#print axioms SuperPolyChar2.Part55OrdinaryRINormalized.upper_cons
#print axioms SuperPolyChar2.Part55OrdinaryRINormalized.lower_cons
