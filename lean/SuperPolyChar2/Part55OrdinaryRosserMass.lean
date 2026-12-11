import SuperPolyChar2.Part55OrdinaryRosser

/-! # Exact local model of the finite degree-ordered sieve -/
namespace SuperPolyChar2.Part55OrdinaryRosserMass
open Part55OrdinaryRosser
open scoped Classical

/-- Polynomial use: g(p)=1/Φ(p). Weighting each label once is justified
by CRT for the distinct selected places. -/
noncomputable def localMass {α : Type*} (d : α → ℕ) (g : α → ℝ)
    (D a : ℕ) (b : Bool) (L : List α) : ℝ :=
  (L.sublists'.map fun S => riCoeff d D a b S * (S.map g).prod).sum

noncomputable def euler {α : Type*} (g : α → ℝ) (L : List α) : ℝ :=
  (L.map fun p => 1-g p).prod

private theorem sum_smul_map {α : Type*} (c : ℝ) (f : α → ℝ) (L : List α) :
    (L.map (fun x => c*f x)).sum = c*(L.map f).sum := by
  induction L with
  | nil => simp
  | cons p L ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem localMass_cons {α : Type*} (d : α → ℕ) (g : α → ℝ)
    (D a : ℕ) (b : Bool) (p : α) (L : List α) :
    localMass d g D a b (p::L) = localMass d g D a b L -
      if admitted d D a b p then g p * localMass d g D (a+d p) (!b) L else 0 := by
  have H (S : List α) : riCoeff d D a b (p::S) * ((p::S).map g).prod =
      if admitted d D a b p then (-g p)*(riCoeff d D (a+d p) (!b) S * (S.map g).prod)
      else 0 := by
    by_cases hp : admitted d D a b p
    · simp only [riCoeff, allowed, hp,true_and,↓reduceIte,List.length_cons,pow_succ,mul_neg_one,
        List.map_cons,List.prod_cons]
      split <;> ring
    · simp [riCoeff,allowed,hp]
  unfold localMass
  rw [List.sublists'_cons,List.map_append,List.sum_append,List.map_map]
  by_cases hp : admitted d D a b p
  · simp only [Function.comp_def,H,hp,↓reduceIte]
    rw [sum_smul_map,neg_mul,sub_eq_add_neg]
  · have V : (List.map ((fun S => riCoeff d D a b S * (S.map g).prod) ∘ List.cons p)
        L.sublists').sum = 0 := by
      simp only [Function.comp_def,H,hp,↓reduceIte]
      induction L.sublists' with
      | nil => simp
      | cons S K ih => simp only [List.map_cons,List.sum_cons,ih,add_zero]
    rw [V,ite_eq_right hp,add_zero,sub_zero]

noncomputable def defect {α : Type*} (d : α → ℕ) (g : α → ℝ)
    (D a : ℕ) (b : Bool) (L : List α) : ℝ :=
  localMass d g D a b L - euler g L

/-- Exact finite first-failure recurrence. The new term is the true Euler
product on the remaining places, not an independent assumed sieve bound. -/
theorem defect_cons {α : Type*} (d : α → ℕ) (g : α → ℝ)
    (D a : ℕ) (b : Bool) (p : α) (L : List α) :
    defect d g D a b (p::L) = defect d g D a b L +
      if admitted d D a b p then -g p * defect d g D (a+d p) (!b) L
      else g p * euler g L := by
  unfold defect
  rw [localMass_cons]
  simp only [euler,List.map_cons,List.prod_cons]
  by_cases hp : admitted d D a b p
  · simp only [hp,↓reduceIte]
    ring
  · simp only [hp,↓reduceIte]
    ring

theorem defect_sign {α : Type*} (d : α → ℕ) (g : α → ℝ) (D : ℕ) (L : List α)
    (hg : ∀ p ∈ L, 0≤g p ∧ g p≤1) :
    ∀ a : ℕ, defect d g D a false L≤0 ∧ 0≤defect d g D a true L := by
  induction L with
  | nil => intro a; simp [defect,euler,localMass,riCoeff,allowed]
  | cons p L ih =>
    intro a
    have hp0 := (hg p (by simp)).1
    have hL : ∀ p ∈ L, 0≤g p ∧ g p≤1 := fun q qL => hg q (by simp [qL])
    have h₁ := ih hL a
    have h₂ := ih hL (a+d p)
    constructor
    · rw [defect_cons,ite_eq_left (by simp [admitted] : admitted d D a false p)]
      simp only [Bool.not_false,neg_mul]
      linarith only [h₁.1,mul_nonneg hp0 h₂.2]
    · rw [defect_cons]
      by_cases hp : admitted d D a true p
      · rw [ite_eq_left hp]
        simp only [Bool.not_true]
        exact add_nonneg h₁.2 (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hp0) h₂.1)
      · rw [ite_eq_right hp]
        apply add_nonneg h₁.2 (mul_nonneg hp0 _)
        unfold euler
        apply List.prod_nonneg
        intro x hx
        obtain ⟨q,qL,rfl⟩ := List.mem_map.mp hx
        linarith [(hL q qL).2]

end SuperPolyChar2.Part55OrdinaryRosserMass

#print axioms SuperPolyChar2.Part55OrdinaryRosserMass.defect_cons
#print axioms SuperPolyChar2.Part55OrdinaryRosserMass.defect_sign
