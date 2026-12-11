import SuperPolyChar2.Part52TypeIICharacter
import SuperPolyChar2.Part47kCharacterTypeI

/-! # Fourier inversion for a fixed square modulus times a sieve modulus -/
namespace SuperPolyChar2.Part52FixedTwistFourier
open Polynomial Finset Part46l4 Part47k Part52TypeIICharacter
open scoped Classical
variable {K : Type*} [Field K]
variable {g c : K[X]} [Fintype (AdjoinRoot g)] [Fintype (AdjoinRoot c)]
variable [Fintype (MulChar (AdjoinRoot g) ℂ)] [Fintype (MulChar (AdjoinRoot c) ℂ)]

private theorem indicator {m h : K[X]} [Fintype (AdjoinRoot m)]
    [Fintype (MulChar (AdjoinRoot m) ℂ)] (ha : IsCoprime (-h) m) (P : K[X]) :
    (if m∣P+h then (1:ℂ) else 0) =
      ∑ χ : MulChar (AdjoinRoot m) ℂ, amplitude ha χ * value χ P := by
  have H := indicator_eq ha P 1
  simpa only [mul_one,value,map_one] using H

/-- The mixed reduced class uses two separate character sums. The
fixed factor's normalization does not depend on the sieve modulus. -/
theorem mixed_indicator (cop : IsCoprime g c) {h : K[X]}
    (hg : IsCoprime (-h) g) (hc : IsCoprime (-h) c) (P : K[X]) :
    (if g*c∣P+h then (1:ℂ) else 0) =
      ∑ ψ : MulChar (AdjoinRoot g) ℂ, ∑ χ : MulChar (AdjoinRoot c) ℂ,
        (amplitude hg ψ * amplitude hc χ) *
          (productCharacter (liftCharacter c χ) (liftCharacter g ψ)).value P := by
  have E : (if g*c∣P+h then (1:ℂ) else 0) =
      (if g∣P+h then (1:ℂ) else 0)*(if c∣P+h then (1:ℂ) else 0) := by
    by_cases h1 : g∣P+h <;> by_cases h2 : c∣P+h
    · have h := cop.mul_dvd h1 h2
      simp [h,h1,h2]
    · have h : ¬g*c∣P+h := fun hz => h2 ((dvd_mul_left c g).trans hz)
      simp [h,h1,h2]
    · have h : ¬g*c∣P+h := fun hz => h1 ((dvd_mul_right g c).trans hz)
      simp [h,h1,h2]
    · have h : ¬g*c∣P+h := fun hz => h1 ((dvd_mul_right g c).trans hz)
      simp [h,h1,h2]
  rw [E,indicator hg P,indicator hc P,sum_mul]
  apply sum_congr rfl
  intro ψ _
  rw [mul_sum]
  apply sum_congr rfl
  intro χ _
  change (amplitude hg ψ * value ψ P)*(amplitude hc χ * value χ P) =
    (amplitude hg ψ * amplitude hc χ)*(value χ P * value ψ P)
  ring

/-- Two possibly different reduced residues, with their Fourier weights
kept separate. -/
theorem paired_indicator {a b : K[X]} (ha : IsCoprime a g) (hb : IsCoprime b c) (P : K[X]) :
    (if g∣P-a ∧ c∣P-b then (1:ℂ) else 0) =
      ∑ ψ : MulChar (AdjoinRoot g) ℂ, ∑ χ : MulChar (AdjoinRoot c) ℂ,
        (amplitude (h := -a) (by simpa only [neg_neg] using ha) ψ *
         amplitude (h := -b) (by simpa only [neg_neg] using hb) χ) *
          (productCharacter (liftCharacter c χ) (liftCharacter g ψ)).value P := by
  have E : (if g∣P-a ∧ c∣P-b then (1:ℂ) else 0) =
      (if g∣P-a then (1:ℂ) else 0)*(if c∣P-b then (1:ℂ) else 0) := by
    by_cases h1 : g∣P-a <;> by_cases h2 : c∣P-b <;> simp [h1,h2]
  have x := indicator (h := -a) (show IsCoprime (- -a) g by simpa only [neg_neg] using ha) P
  have y := indicator (h := -b) (show IsCoprime (- -b) c by simpa only [neg_neg] using hb) P
  rw [←sub_eq_add_neg] at x y
  rw [E,x,y,sum_mul]
  apply sum_congr rfl
  intro ψ _
  rw [mul_sum]
  apply sum_congr rfl
  intro χ _
  change (_ * value ψ P)*(_ * value χ P) = _ * (value χ P*value ψ P)
  ring

end SuperPolyChar2.Part52FixedTwistFourier
#print axioms SuperPolyChar2.Part52FixedTwistFourier.mixed_indicator

#print axioms SuperPolyChar2.Part52FixedTwistFourier.paired_indicator
