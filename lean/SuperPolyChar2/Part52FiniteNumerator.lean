import SuperPolyChar2.Part52ActualStrips
import SuperPolyChar2.Part52ActualInputRows

/-! # Finite signed numerator assembly for Part 52 -/
namespace SuperPolyChar2.Part52FiniteNumerator
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part46a Part46f Part46g Part49a Part52DyadicPrimeGap Part52RealFractionalSieve Part52LocalDensity
open Part52ActualInputRows Part52DyadicCoefficients Part52DyadicBrackets
open Part52ActualStrips Part52PrimeStripTuples Part52PrimeSieveError
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private theorem four_sum (a b c d e : ℝ) :
    |a|≤|b|+|c|+|d|+|e|+|a-(b-c-d+e)| := by
  have h₁ := abs_add_le (b-c-d) e
  have h₂ := abs_sub (b-c) d
  have h₃ := abs_sub b c
  have h₄ := abs_add_le (b-c-d+e) (a-(b-c-d+e))
  rw [show b-c-d+e+(a-(b-c-d+e))=a by ring] at h₄
  linarith only [h₁,h₂,h₃,h₄]

set_option maxHeartbeats 1550000 in
/-- All sieve approximation and transition terms are included at their
correct density scale. The only signed rows remaining on the right
are the two divisor-weighted Type I rows and the two Type II rows. -/
theorem numerator (n u z k d b y R T : ℕ) {h : K[X]} (h0 : h≠0)
    (hz : max 2 (h.natDegree+1)≤z) (zu : z≤u) (zB : z<b)
    (by' : b≤y) (n3 : n<3*(y+1)) (n4 : n<4*b)
    (b3 : 3*b≤n) (y2 : 2*y<n)
    (rp : 0<R) (tp : 0<T) (support : 4*(d+2)*z≤R)
    (size : 4*(k+2)*u+4*(d+2)*z≤n-y)
    (room : 6*R≤b) (g : gapRate d≤1)
    (budget : ∀ m∈Icc b n,scaledBudget K R T m≤(qK K:ℝ)^m/(z:ℝ))
    (w : K[X]→ℝ) (hw : ∀ F,|w F|≤actual h z (deep d) (F+h)) {E : ℝ}
    (tie : |sieveRow w n b y -
       (roughRow w n (u+1)-markedRow w n (u+1) b y-
        ∑ j∈Ico (u+1) b,weightedPrimeSum w n j+markedShort w n (u+1) b y)|≤E) :
    |∑ P∈monicIrredFinsetK K n,w P| ≤
       |replacedRow w n u k|+|replacedMarkedRow w n u k b y|+
       |∑ j∈Ico (u+1) b,weightedPrimeSum w n j|+|markedShort w n (u+1) b y|+E+
       5*((qK K:ℝ)^n*loss h u z k d)+
       ((n/2-y:ℕ):ℝ)*(4*stripConstant h*(qK K:ℝ)^n/((n:ℝ)^2*(z:ℝ)))+
       3*(((n-3*b+1:ℕ):ℝ)^2*(16*stripConstant h*(qK K:ℝ)^n/((n:ℝ)^3*(z:ℝ)))) := by
  let W (F : K[X]) := actual h z (deep d) (F+h)
  have W0 (F) := (abs_nonneg (w F)).trans (hw F)
  have np : 0<n := by omega
  have pair := pair_strip (Icc (y+1) (n/2)) rp tp np support h0 hz g
    (by
      intro j hj
      have hl := (mem_Icc.mp hj).1
      have hh := (mem_Icc.mp hj).2
      exact ⟨by omega,by omega,by omega,by omega,room.trans (by omega)⟩)
    (by
      intro j hj
      have hl := (mem_Icc.mp hj).1
      have hh := (mem_Icc.mp hj).2
      exact budget _ (mem_Icc.mpr ⟨by omega,by omega⟩))
  have pair' := (((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s:=Part46d.stripPolynomials K n y) (fun F _ => hw F))).trans
    (actual_pair_domination n y W W0)).trans pair
  rw [Nat.card_Icc,show n/2+1-(y+1)=n/2-y by omega] at pair'
  have triple := triple_strip (tripleDegrees n b) rp tp np support h0 hz g
    (by
      intro a ha
      obtain ⟨ha,ab⟩ := mem_filter.mp ha
      obtain ⟨h1,h2⟩ := mem_product.mp ha
      have h1' := (mem_Icc.mp h1).1
      have h2' := (mem_Icc.mp h2).1
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,room.trans (by omega)⟩)
    (by
      intro a ha
      have HB := (mem_filter.mp ha).2
      exact budget _ (mem_Icc.mpr ⟨by omega,by omega⟩))
  have c : ((tripleDegrees n b).card:ℝ)≤((n-3*b+1:ℕ):ℝ)^2 := by
    exact_mod_cast triple_width n b
  have C0 : 0≤16*stripConstant h*(qK K:ℝ)^n/((n:ℝ)^3*(z:ℝ)) := by
    unfold stripConstant
    positivity
  have triple' := (combined_triple_domination n b y n4 y2 w W hw).trans
    (mul_le_mul_of_nonneg_left (triple.trans (mul_le_mul_of_nonneg_right c C0)) (by norm_num))
  have m := replace_marked n u z k d b y h0 hz zu zB (by omega) (by omega) (by omega) size w hw
  have r := replace_row n u z k d 1 h zu (fun _ _ => isCoprime_one_left)
    (size.trans (Nat.sub_le _ _)) w (by simpa only [one_mul] using hw)
  have m' := (abs_sub_abs_le_abs_sub (markedRow w n (u+1) b y) (replacedMarkedRow w n u k b y)).trans m
  have r' := (abs_sub_abs_le_abs_sub (roughRow w n (u+1)) (replacedRow w n u k)).trans r
  have q := four_sum (sieveRow w n b y) (roughRow w n (u+1)) (markedRow w n (u+1) b y)
    (∑ j∈Ico (u+1) b,weightedPrimeSum w n j) (markedShort w n (u+1) b y)
  rw [real_prime_reduction w by' (by omega) n3]
  let a := sieveRow w n b y
  let b' := 2*(∑ F∈fullTriprimes K n b y,w F)+(∑ F∈monics K n,(remainder b y F:ℝ)*w F)
  let c' := ∑ F∈Part46d.stripPolynomials K n y,w F
  have e : a+2*(∑ F∈fullTriprimes K n b y,w F)-c'+
      (∑ F∈monics K n,(remainder b y F:ℝ)*w F)=a+b'-c' := by dsimp [b']; ring
  change |a+2*(∑ F∈fullTriprimes K n b y,w F)-c'+
      (∑ F∈monics K n,(remainder b y F:ℝ)*w F)| ≤ _
  rw [e]
  have H := (abs_sub (a+b') c').trans (add_le_add_left (abs_add_le a b') _)
  change |b'| ≤ _ at triple'
  change |c'| ≤ _ at pair'
  change |a| ≤ _ at q
  linarith only [H,q,m',r',tie,pair',triple']

end SuperPolyChar2.Part52FiniteNumerator
#print axioms SuperPolyChar2.Part52FiniteNumerator.numerator
