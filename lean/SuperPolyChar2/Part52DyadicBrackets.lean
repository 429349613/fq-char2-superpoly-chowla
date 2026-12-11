import SuperPolyChar2.Part52DyadicCoefficients

/-! # Concrete two-sided dyadic weights on shifted prime inputs -/
namespace SuperPolyChar2.Part52DyadicBrackets

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part52LocalDensity Part52DyadicModel Part52BinMoments
open Part52ProductEnvelope Part52DyadicCoefficients
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]

def deep (k j : ℕ) : ℕ := 2*(k+j)+3
noncomputable def replace (k i j : ℕ) : ℕ :=
  @ite ℕ (j=i) (Classical.propDecidable _) (2*(k+j)+2) (deep k j)

noncomputable def count (h : K[X]) (z : ℕ) (G : K[X]) (j : ℕ) : ℕ :=
  ((bin h z j).filter (·∣G)).card

noncomputable def lowerActual (h : K[X]) (z k : ℕ) (G : K[X]) : ℝ :=
  upper (range (z+1)) (fun j => binUpper (count h z G j) (k+j)) -
  gap (range (z+1)) (fun j => binLower (count h z G j) (k+j))
    (fun j => binUpper (count h z G j) (k+j))

noncomputable def lowerExpected (h : K[X]) (z k : ℕ) : ℝ :=
  upper (range (z+1)) (fun j => expect (bin h z j) badProbability (fun v => binUpper v (k+j))) -
  gap (range (z+1)) (fun j => expect (bin h z j) badProbability (fun v => binLower v (k+j)))
    (fun j => expect (bin h z j) badProbability (fun v => binUpper v (k+j)))

theorem lower_actual_replacements (h : K[X]) (z k : ℕ) (G : K[X]) :
    lowerActual h z k G = actual h z (deep k) G -
      ∑ j∈range (z+1), (actual h z (deep k) G-actual h z (replace k j) G) := by
  classical
  unfold lowerActual
  rw [lower_as_replacements]
  have eq (j : ℕ) : (upper (range (z+1)) (fun i => @ite ℝ (i=j) (Classical.propDecidable _)
        (binLower (count h z G i) (k+i)) (binUpper (count h z G i) (k+i)))) =
      actual h z (replace k j) G := by
    unfold upper actual
    apply prod_congr rfl
    intro i _
    by_cases hi : i=j <;> simp [hi,replace,deep,binLower,binUpper,count]
  simp_rw [eq]
  rfl

theorem lower_model_replacements (h : K[X]) (z k : ℕ) :
    lowerExpected h z k = model h z (deep k) -
      ∑ j∈range (z+1), (model h z (deep k)-model h z (replace k j)) := by
  classical
  unfold lowerExpected
  rw [lower_as_replacements]
  have eq (j : ℕ) : (upper (range (z+1)) (fun i => @ite ℝ (i=j) (Classical.propDecidable _)
        (expect (bin h z i) badProbability (fun v => binLower v (k+i)))
        (expect (bin h z i) badProbability (fun v => binUpper v (k+i))))) =
      model h z (replace k j) := by
    unfold upper model
    apply prod_congr rfl
    intro i _
    by_cases hi : i=j <;> simp [hi,replace,deep,binLower,binUpper]
  simp_rw [eq]
  rfl

/-- Actual pointwise comparison with the admissibly rough indicator. -/
theorem actual_bracket (h : K[X]) (z k : ℕ) (G : K[X]) :
    lowerActual h z k G ≤ (if ∀ P∈densityPrimes h z, ¬P∣G then (1:ℝ) else 0) ∧
    (if ∀ P∈densityPrimes h z, ¬P∣G then (1:ℝ) else 0) ≤ actual h z (deep k) G := by
  classical
  let J := range (z+1)
  let I (j : ℕ) : ℝ := if count h z G j=0 then 1 else 0
  have I0 (j : ℕ) : 0≤I j := by dsimp [I]; split <;> norm_num
  have spec (j : ℕ) := bonferroni_bin (count h z G j) (k+j)
  have H := bracket J (fun j => binLower (count h z G j) (k+j)) I
    (fun j => binUpper (count h z G j) (k+j))
    (fun j _ => I0 j) (fun j _ => (spec j).2.1) (fun j _ => (spec j).1)
  have eq : (∏ j∈J,I j)=(if ∀ P∈densityPrimes h z, ¬P∣G then (1:ℝ) else 0) := by
    by_cases hh : ∀ P∈densityPrimes h z, ¬P∣G
    · rw [ite_eq_left hh]
      apply prod_eq_one
      intro j hj
      have zero : count h z G j=0 := by
        unfold count
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        intro P hp
        exact hh P (mem_inter.mp hp).1
      simp [I,zero]
    · rw [ite_eq_right hh]
      push Not at hh
      obtain ⟨P,hp,pbad⟩ := hh
      have hP : P∈J.biUnion (bin h z) := by rw [show J.biUnion (bin h z)=_ from bins_partition h z]; exact hp
      obtain ⟨j,hj,hPj⟩ := mem_biUnion.mp hP
      have ne : count h z G j≠0 := by
        unfold count
        exact ne_of_gt (card_pos.mpr ⟨P,mem_filter.mpr ⟨hPj,pbad⟩⟩)
      exact prod_eq_zero hj (by simp [I,ne])
  rw [eq] at H
  exact H

end SuperPolyChar2.Part52DyadicBrackets

#print axioms SuperPolyChar2.Part52DyadicBrackets.lower_actual_replacements
#print axioms SuperPolyChar2.Part52DyadicBrackets.lower_model_replacements
#print axioms SuperPolyChar2.Part52DyadicBrackets.actual_bracket
