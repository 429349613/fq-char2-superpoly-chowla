import SuperPolyChar2.Part55OrdinaryRILowSource
import SuperPolyChar2.Part55OrdinaryRITransitions

/-! # Residual degree translation and high/low splitting without modifying weights -/
namespace SuperPolyChar2.Part55OrdinaryRIActualSplit

open Finset Polynomial Part55OrdinaryRosser Part55OrdinaryRosserMass Part55OrdinaryRINormalized
open Part55OrdinaryRIFirstChoice Part55OrdinaryRILowSource Part55OrdinaryRITransitions
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false

theorem allowed_residual {α : Type*} (d : α→ℕ) (D a : ℕ) (L : List α) :
    ∀ b c, allowed d D (a+c) b L ↔ allowed d (D-a) c b L := by
  induction L with
  | nil => simp [allowed]
  | cons p L ih =>
    intro b c
    have A : admitted d D (a+c) b p ↔ admitted d (D-a) c b p := by
      unfold admitted
      constructor <;> intro h eq <;> have V := h eq <;> omega
    simp only [allowed,add_assoc]
    exact and_congr A (ih (!b) (c+d p))

theorem defect_residual {α : Type*} (d : α→ℕ) (g : α→ℝ) (D a c : ℕ)
    (b : Bool) (L : List α) :
    defect d g D (a+c) b L = defect d g (D-a) c b L := by
  unfold defect localMass
  have E : (fun S : List α=>riCoeff d D (a+c) b S*(S.map g).prod) =
      (fun S=>riCoeff d (D-a) c b S*(S.map g).prod) := by
    funext S
    rw [riCoeff,riCoeff]
    simp only [allowed_residual]
  rw [E]

theorem prefix_toFinset {α : Type*} (H L : List α) (nd : (H++L).Nodup)
    (f : α→List α→ℝ) :
    prefixSum f H L = ∑ p ∈ H.toFinset, f p (after p (H++L)) := by
  induction H with
  | nil => simp [prefixSum]
  | cons p H ih =>
    have pH := (List.nodup_cons.mp nd).1
    have tail := (List.nodup_cons.mp nd).2
    have hp : p ∉ H := fun h=>pH (List.mem_append_left L h)
    simp only [List.toFinset_cons,prefixSum,sum_insert (fun h=>hp (List.mem_toFinset.mp h)),List.cons_append,
      after,ih tail]
    congr 1
    exact sum_congr rfl (fun q hq => by
      have ne : q≠p := fun eq=>hp (eq ▸ List.mem_toFinset.mp hq)
      simp only [ne,↓reduceIte])

noncomputable def highPrefix (w : ℕ) (P : List K[X]) : List K[X] :=
  P.takeWhile (fun p=>decide (w≤p.natDegree))
noncomputable def lowSuffix (w : ℕ) (P : List K[X]) : List K[X] :=
  P.dropWhile (fun p=>decide (w≤p.natDegree))

theorem prefix_append_suffix (w : ℕ) (P : List K[X]) :
    highPrefix w P ++ lowSuffix w P = P := List.takeWhile_append_dropWhile

theorem high_mem {w : ℕ} {P : List K[X]} {p : K[X]}
    (sort : P.Pairwise (fun x y=>y.natDegree≤x.natDegree)) :
    p∈highPrefix w P ↔ p∈P ∧ w≤p.natDegree := by
  induction P with
  | nil => simp [highPrefix]
  | cons x P ih =>
    have H := List.pairwise_cons.mp sort
    by_cases xh : w≤x.natDegree
    · simp only [highPrefix,List.takeWhile_cons,decide_eq_true xh,↓reduceIte,List.mem_cons]
      change (p=x ∨ p∈highPrefix w P) ↔ (p=x ∨ p∈P) ∧ w≤p.natDegree
      rw [ih H.2]
      constructor
      · rintro (rfl | ⟨hp,pw⟩)
        · exact ⟨Or.inl rfl,xh⟩
        · exact ⟨Or.inr hp,pw⟩
      · rintro ⟨rfl | pm,pw⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨pm,pw⟩
    · simp only [highPrefix,List.takeWhile_cons,decide_eq_false_iff_not.mpr xh,Bool.false_eq_true,
        ↓reduceIte,List.not_mem_nil,List.mem_cons,false_iff]
      rintro ⟨rfl | pm,pw⟩
      · exact xh pw
      · exact xh (pw.trans (H.1 p pm))

theorem low_mem {w : ℕ} {P : List K[X]} {p : K[X]}
    (sort : P.Pairwise (fun x y=>y.natDegree≤x.natDegree)) :
    p∈lowSuffix w P ↔ p∈P ∧ p.natDegree<w := by
  induction P with
  | nil => simp [lowSuffix]
  | cons x P ih =>
    have H := List.pairwise_cons.mp sort
    by_cases xh : w≤x.natDegree
    · simp only [lowSuffix,List.dropWhile_cons,decide_eq_true xh,↓reduceIte,List.mem_cons]
      change p∈lowSuffix w P ↔ (p=x ∨ p∈P) ∧ p.natDegree<w
      rw [ih H.2]
      constructor
      · rintro ⟨pm,pw⟩
        exact ⟨Or.inr pm,pw⟩
      · rintro ⟨rfl | pm,pw⟩
        · exact (pw.not_ge xh).elim
        · exact ⟨pm,pw⟩
    · simp only [lowSuffix,List.dropWhile_cons,decide_eq_false_iff_not.mpr xh,Bool.false_eq_true,
        ↓reduceIte,List.mem_cons]
      constructor
      · intro mem
        exact ⟨mem,by rcases mem with rfl | m; exact lt_of_not_ge xh; exact (H.1 p m).trans_lt (lt_of_not_ge xh)⟩
      · exact And.left

end SuperPolyChar2.Part55OrdinaryRIActualSplit

#print axioms SuperPolyChar2.Part55OrdinaryRIActualSplit.defect_residual
#print axioms SuperPolyChar2.Part55OrdinaryRIActualSplit.prefix_toFinset
#print axioms SuperPolyChar2.Part55OrdinaryRIActualSplit.low_mem
