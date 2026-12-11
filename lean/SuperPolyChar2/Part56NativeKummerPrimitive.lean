import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-! # The native Kummer map does not introduce a finite common factor

We use Mathlib's explicit AddSubMap Bézout certificate, not schemes,
divisors, or Riemann–Roch.
-/
namespace SuperPolyChar2.Part56NativeKummerPrimitive

open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K]

/-- Symmetric product of the two projective x-coordinate pairs. -/
noncomputable def symPair (a b c d : K[X]) : Fin 3 → K[X] :=
  ![a*c,a*d+b*c,b*d]

/-- Specialize the universal binary-quadratic add/sub operation to
the actual polynomials of the generic abscissa. -/
noncomputable def output (W : WeierstrassCurve K) (v : Fin 3 → K[X]) :
    Fin 3 → K[X] :=
  fun i => ((W.map (C : K →+* K[X])).addSubMap i).eval v

private theorem coprime_prime_exclusion {p a b : K[X]} (hp : Prime p) (h : IsCoprime a b)
    (ha : p ∣ a) (hb : p ∣ b) : False := by
  obtain ⟨u,v,e⟩ := h
  have H : p ∣ (1:K[X]) := e ▸ dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)
  exact hp.not_isUnit (isUnit_of_dvd_one H)

theorem symPair_no_common_prime (a b c d : K[X]) (h : IsCoprime a b)
    (j : IsCoprime c d) {p : K[X]} (hp : Prime p) :
    ¬ ∀ i, p ∣ symPair a b c d i := by
  intro H
  have ac : p ∣ a*c := H 0
  have bd : p ∣ b*d := H 2
  have mid : p ∣ a*d+b*c := H 1
  rcases hp.dvd_mul.mp ac with ha|hc
  · have hb : ¬ p ∣ b := fun hb => coprime_prime_exclusion hp h ha hb
    have hd := (hp.dvd_mul.mp bd).resolve_left hb
    have bcp : p ∣ b*c := by
      simpa only [add_sub_cancel_left] using dvd_sub mid (dvd_mul_of_dvd_left ha d)
    have hc' := (hp.dvd_mul.mp bcp).resolve_left hb
    exact coprime_prime_exclusion hp j hc' hd
  · have hd : ¬ p ∣ d := fun hd => coprime_prime_exclusion hp j hc hd
    have hb := (hp.dvd_mul.mp bd).resolve_right hd
    have adp : p ∣ a*d := by
      simpa only [add_sub_cancel_right] using dvd_sub mid (dvd_mul_of_dvd_right hc b)
    have ha := (hp.dvd_mul.mp adp).resolve_right hd
    exact coprime_prime_exclusion hp h ha hb

/-- The polynomial Bézout identity from Mathlib shows every common
prime of the output already divides every input coordinate. -/
theorem output_prime_pullback (W : WeierstrassCurve K) [W.IsElliptic]
    (v : Fin 3 → K[X]) {p : K[X]} (hp : Prime p)
    (H : ∀ i, p ∣ output W v i) : ∀ i, p ∣ v i := by
  intro i
  let W' := W.map (C : K →+* K[X])
  have E := WeierstrassCurve.addSubMapCoeff_condition W' v i
  have d : p ∣ (v i)^4 := by
    rw [←E]
    exact dvd_sum (fun j _ => dvd_mul_of_dvd_right (H j) _)
  exact hp.dvd_of_dvd_pow d

theorem output_symPair_no_common_prime (W : WeierstrassCurve K) [W.IsElliptic]
    (a b c d : K[X]) (h : IsCoprime a b) (j : IsCoprime c d)
    {p : K[X]} (hp : Prime p) :
    ¬ ∀ i, p ∣ output W (symPair a b c d) i :=
  fun H => symPair_no_common_prime a b c d h j hp (output_prime_pullback W _ hp H)


/-- Maximum affine polynomial degree of a pair, including the point
with constant numerator/denominator. -/
def pairDegree (a b : K[X]) : ℕ := max a.natDegree b.natDegree

def tripleDegree (v : Fin 3 → K[X]) : ℕ :=
  max (v 0).natDegree (max (v 1).natDegree (v 2).natDegree)

private theorem pair_has_max {a b : K[X]} (h : a ≠ 0 ∨ b ≠ 0) :
    (a ≠ 0 ∧ a.natDegree=pairDegree a b) ∨
      (b ≠ 0 ∧ b.natDegree=pairDegree a b) := by
  by_cases a0 : a=0
  · have bn := h.resolve_left (not_not_intro a0)
    exact Or.inr ⟨bn,by simp [pairDegree,a0]⟩
  · by_cases b0 : b=0
    · exact Or.inl ⟨a0,by simp [pairDegree,b0]⟩
    · rcases le_total a.natDegree b.natDegree with e|e
      · exact Or.inr ⟨b0,(max_eq_right e).symm⟩
      · exact Or.inl ⟨a0,(max_eq_left e).symm⟩

private theorem leading_sum (a b : K[X]) {n : ℕ} (ha : a.natDegree=n)
    (hb : b=0 ∨ b.natDegree<n) : (a+b).natDegree=n := by
  rcases hb with h|h
  · simpa [h] using ha
  · rw [natDegree_add_eq_left_of_natDegree_lt (ha ▸ h),ha]

/-- Two primitive pairs lose no degree on forming their symmetric
product: the coefficient vector of the product of two binary linear
forms has degree equal to the sum of the two input degrees. -/
theorem symPair_degree (a b c d : K[X]) (h : a ≠ 0 ∨ b ≠ 0) (j : c ≠ 0 ∨ d ≠ 0) :
    tripleDegree (symPair a b c d) = pairDegree a b + pairDegree c d := by
  let n := pairDegree a b
  let m := pairDegree c d
  have A : a.natDegree≤n := le_max_left _ _
  have B : b.natDegree≤n := le_max_right _ _
  have C : c.natDegree≤m := le_max_left _ _
  have D : d.natDegree≤m := le_max_right _ _
  change max (a*c).natDegree (max (a*d+b*c).natDegree (b*d).natDegree)=n+m
  apply le_antisymm
  · exact max_le (natDegree_mul_le_of_le A C)
      (max_le ((natDegree_add_le _ _).trans
        (max_le (natDegree_mul_le_of_le A D) (natDegree_mul_le_of_le B C)))
        (natDegree_mul_le_of_le B D))
  · rcases pair_has_max h with ⟨a0,e⟩|⟨b0,e⟩ <;>
      rcases pair_has_max j with ⟨c0,g⟩|⟨d0,g⟩
    · have H : (a*c).natDegree=n+m := by rw [natDegree_mul a0 c0,e,g]
      rw [←H]
      exact le_max_left _ _
    · by_cases bTop : b ≠ 0 ∧ b.natDegree=n
      · have H : (b*d).natDegree=n+m := by rw [natDegree_mul bTop.1 d0,bTop.2,g]
        rw [←H]
        exact (le_max_right _ _).trans (le_max_right _ _)
      · have ad : (a*d).natDegree=n+m := by rw [natDegree_mul a0 d0,e,g]
        have bc : b*c=0 ∨ (b*c).natDegree<n+m := by
          by_cases bn : b=0
          · simp [bn]
          · have bl : b.natDegree<n := lt_of_le_of_ne B (fun eq => bTop ⟨bn,eq⟩)
            exact Or.inr (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_lt_of_le bl C))
        rw [←leading_sum _ _ ad bc]
        exact (le_max_left _ _).trans (le_max_right _ _)
    · by_cases aTop : a ≠ 0 ∧ a.natDegree=n
      · have H : (a*c).natDegree=n+m := by rw [natDegree_mul aTop.1 c0,aTop.2,g]
        rw [←H]
        exact le_max_left _ _
      · have bc : (b*c).natDegree=n+m := by rw [natDegree_mul b0 c0,e,g]
        have ad : a*d=0 ∨ (a*d).natDegree<n+m := by
          by_cases an : a=0
          · simp [an]
          · have al : a.natDegree<n := lt_of_le_of_ne A (fun eq => aTop ⟨an,eq⟩)
            exact Or.inr (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_lt_of_le al D))
        have E := leading_sum _ _ bc ad
        rw [add_comm] at E
        rw [←E]
        exact (le_max_left _ _).trans (le_max_right _ _)
    · have H : (b*d).natDegree=n+m := by rw [natDegree_mul b0 d0,e,g]
      rw [←H]
      exact (le_max_right _ _).trans (le_max_right _ _)


/-- The Weierstrass model of the characteristic-two Kloosterman cubic. -/
def ordinaryCurve (c : K) : WeierstrassCurve K := ⟨1,0,0,0,c⟩

section CharTwo

variable [CharP K 2]

theorem ordinary_output (c : K) (v : Fin 3 → K[X]) :
    output (ordinaryCurve c) v =
      ![(v 0)^2+C c*(v 2)^2,(v 0)*(v 2),(v 1)^2] := by
  have h2 : (2:K[X])=0 := CharP.cast_eq_zero _ 2
  have h4 : (4:K[X])=0 := by linear_combination 2*h2
  funext i
  fin_cases i <;> simp [output,ordinaryCurve,WeierstrassCurve.map,WeierstrassCurve.addSubMap,
    WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈,
    h2,h4,CharTwo.neg_eq,sub_eq_add_neg]

/-- The ordinary Kloosterman model's actual specialized quadratic
map doubles max-degree, with no loss at the leading coefficients. -/
theorem ordinary_output_degree (c : K) (hc : c ≠ 0) (v : Fin 3 → K[X]) :
    tripleDegree (output (ordinaryCurve c) v)=2*tripleDegree v := by
  let a := v 0
  let b := v 1
  let d := v 2
  let n := max a.natDegree (max b.natDegree d.natDegree)
  have A : a.natDegree≤n := le_max_left _ _
  have B : b.natDegree≤n := (le_max_left _ _).trans (le_max_right _ _)
  have D : d.natDegree≤n := (le_max_right _ _).trans (le_max_right _ _)
  rw [ordinary_output]
  change max (a^2+C c*d^2).natDegree (max (a*d).natDegree (b^2).natDegree)=2*n
  have da : (a^2).natDegree=2*a.natDegree := natDegree_pow a 2
  have db : (b^2).natDegree=2*b.natDegree := natDegree_pow b 2
  have dd : (C c*d^2).natDegree=2*d.natDegree := by rw [natDegree_C_mul hc,natDegree_pow]
  apply le_antisymm
  · refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (max_le ?_ ?_)
    · omega
    · omega
    · exact natDegree_mul_le_of_le A D |>.trans (by omega)
    · omega
  · by_cases n0 : n=0
    · simp [n0]
    · by_cases bn : b.natDegree=n
      · have H : (b^2).natDegree = 2*n := by rw [db,bn]
        rw [←H]
        exact (le_max_right _ _).trans (le_max_right _ _)
      · have bLt := lt_of_le_of_ne B bn
        by_cases nad : a.natDegree=d.natDegree
        · have e : a.natDegree=n := by
            dsimp [n] at bLt ⊢
            omega
          have a0 : a≠0 := fun h => n0 (by simpa [h] using e.symm)
          have d0 : d≠0 := fun h => n0 (by simpa [h] using e.symm.trans nad)
          have h : (a*d).natDegree=2*n := by rw [natDegree_mul a0 d0,←nad,e]; omega
          rw [←h]
          exact (le_max_left _ _).trans (le_max_right _ _)
        · rcases lt_or_gt_of_ne nad with ad|da'
          · have dn : d.natDegree=n := by dsimp [n] at bLt ⊢; omega
            have H : (a^2).natDegree<(C c*d^2).natDegree := by rw [da,dd]; omega
            have E : (a^2+C c*d^2).natDegree=2*n := by
              rw [add_comm,natDegree_add_eq_left_of_natDegree_lt H,dd,dn]
            rw [←E]
            exact le_max_left _ _
          · have an : a.natDegree=n := by dsimp [n] at bLt ⊢; omega
            have H : (C c*d^2).natDegree<(a^2).natDegree := by rw [da,dd]; omega
            have E : (a^2+C c*d^2).natDegree=2*n := by
              rw [natDegree_add_eq_left_of_natDegree_lt H,da,an]
            rw [←E]
            exact le_max_left _ _

end CharTwo

end SuperPolyChar2.Part56NativeKummerPrimitive
#print axioms SuperPolyChar2.Part56NativeKummerPrimitive.output_symPair_no_common_prime
#print axioms SuperPolyChar2.Part56NativeKummerPrimitive.symPair_degree

#print axioms SuperPolyChar2.Part56NativeKummerPrimitive.ordinary_output_degree
