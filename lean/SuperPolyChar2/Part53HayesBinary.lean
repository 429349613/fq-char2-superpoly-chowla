import SuperPolyChar2.Part53HayesParseval

/-! # Binary digit Parseval and the fourth-mass consequence -/
namespace SuperPolyChar2.Part53HayesBinary
open Polynomial Finset Char2Chowla.Part1
open scoped Classical
noncomputable section

abbrev Digits (k : ℕ) := Fin k → ZMod 2

def pairing {k : ℕ} (a x : Digits k) : ZMod 2 := ∑ j,a j*x j

def walsh {k : ℕ} (a x : Digits k) : ℝ := (signZ2 (pairing a x):ℤ)

theorem right_add {k : ℕ} (a x y : Digits k) :
    walsh a (x+y)=walsh a x*walsh a y := by
  have h : pairing a (x+y)=pairing a x+pairing a y := by
    simp only [pairing,Pi.add_apply,mul_add,sum_add_distrib]
  simp only [walsh,h,signZ2_add,Int.cast_mul]

theorem left_add {k : ℕ} (a b x : Digits k) :
    walsh (a+b) x=walsh a x*walsh b x := by
  have h : pairing (a+b) x=pairing a x+pairing b x := by
    simp only [pairing,Pi.add_apply,add_mul,sum_add_distrib]
  simp only [walsh,h,signZ2_add,Int.cast_mul]

theorem orthogonal {k : ℕ} (x y : Digits k) :
    (∑ a,walsh a x*walsh a y)=if x=y then (Fintype.card (Digits k):ℝ) else 0 := by
  classical
  simp_rw [←right_add]
  by_cases xy : x=y
  · subst y
    have xx : x+x=0 := by
      funext j
      change x j+x j=0
      have two : (2:ZMod 2)=0 := rfl
      rw [←two_mul,two,zero_mul]
    rw [xx,ite_eq_left rfl]
    simp [walsh,pairing,signZ2_zero]
  · rw [ite_eq_right xy]
    have d : ∃ j : Fin k, (x+y) j≠0 := by
      by_contra! not
      apply xy
      funext j
      have a : (∀ u v : ZMod 2, u+v=0 → u=v) := by decide
      exact a _ _ (not j)
    obtain ⟨j,dj⟩ := d
    have dj1 : (x+y) j=1 := (by decide : ∀ v : ZMod 2,v≠0 → v=1) _ dj
    let e : Digits k := Pi.single j 1
    have e1 : pairing e (x+y)=1 := by
      unfold pairing
      rw [sum_eq_single j]
      · simp [e,dj1]
      · intro b _ bn
        simp [e,Pi.single_eq_of_ne bn]
      · simp
    have eSign : walsh e (x+y)= -1 := by simp [walsh,e1,signZ2_one]
    have H : (∑ a,walsh (a+e) (x+y)) = ∑ a,walsh a (x+y) :=
      Fintype.sum_equiv (Equiv.addRight e) _ _ (fun _ => rfl)
    simp only [left_add,eSign,mul_neg,mul_one,sum_neg_distrib] at H
    linarith only [H]

def normalized {k : ℕ} (f : Digits k→ℂ) (a : Digits k) : ℂ :=
  (∑ x,f x*(walsh a x:ℂ))/(Fintype.card (Digits k):ℂ)

/-- For the actual binary digit Walsh transform the square mass is one.
The sup input is the remaining Ray-unit/coset link. -/
theorem fourth_of_sup {k : ℕ} (f : Digits k→ℂ) (unit : ∀ x,‖f x‖=1) {r : ℝ}
    (bound : ∀ a,‖normalized f a‖≤r) :
    (∑ a,‖normalized f a‖^4)≤r^2 := by
  apply Part53ExceptionalGate.fourth_mass (fun a => ‖normalized f a‖)
    (fun _ => norm_nonneg _) bound
  apply le_of_eq
  apply Part53HayesParseval.complex_parseval_norm_one walsh f unit
  intro x y
  by_cases h : x=y
  · simpa only [h,ite_true] using orthogonal x y
  · simpa only [ite_eq_right h] using orthogonal x y

/-- Combined binary fourth-mass bound from normalized coset sums. The
inputs are explicitly the coset expansion, the inactive conductor
filter, and equality on surviving subgroup characters. -/
theorem fourth_of_matching_cosets {k b m : ℕ} (mb : m≤b) (mk : m≤k)
    (f : Digits k→ℂ) (unitF : ∀ x,‖f x‖=1)
    (rep : (Fin b→ZMod 2)→(ZMod 2)[X])
    (digits : ∀ x (i : Fin b), (rep x).coeff (i.val+1)=x i)
    (beta : Digits k→ℕ→ZMod 2)
    (inactive : ∀ a, beta a k=0 → normalized f a=0)
    (S : Digits k→Finset (Fin b→ZMod 2)) (term : Digits k→(Fin b→ZMod 2)→ℂ)
    (expansion : ∀ a, normalized f a=(∑ x,term a x)/(Fintype.card (Fin b→ZMod 2):ℂ))
    (vzero : ∀ a x, x∉S a → term a x=0) (unit : ∀ a x, x∈S a → ‖term a x‖≤1)
    (matched : ∀ a, ∀ x∈S a, ∀ y∈S a, ∀ i≤m,
      Part53HayesPhase.linearDigits k (beta a) (rep x*Polynomial.X^(k-i)) =
      Part53HayesPhase.linearDigits k (beta a) (rep y*Polynomial.X^(k-i))) :
    (∑ a,‖normalized f a‖^4)≤((2:ℝ)⁻¹)^(2*m) := by
  have E : ∀ a,‖normalized f a‖≤((2:ℝ)⁻¹)^m := by
    intro a
    by_cases ha : beta a k=0
    · rw [inactive a ha,norm_zero]; positivity
    · rw [expansion a]
      simpa only [ZMod.card, Nat.cast_ofNat] using
        Part53HayesMass.high_match_amplitude mb mk rep digits (S a) (beta a) ha
          (matched a) (term a) (vzero a) (unit a)
  rw [mul_comm 2 m,pow_mul]
  exact fourth_of_sup f unitF E

end
end SuperPolyChar2.Part53HayesBinary
#print axioms SuperPolyChar2.Part53HayesBinary.orthogonal
#print axioms SuperPolyChar2.Part53HayesBinary.fourth_of_sup
#print axioms SuperPolyChar2.Part53HayesBinary.fourth_of_matching_cosets
