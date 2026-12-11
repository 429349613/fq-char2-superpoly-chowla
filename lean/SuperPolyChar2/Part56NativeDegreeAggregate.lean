import SuperPolyChar2.Part56NativeFrobeniusPoles
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.SplittingField.Construction

/-! # Aggregating the exact finite-place cancellations

The projective degree also needs the infinity comparison; this module's
denominator formula counts only the finite poles.
-/
namespace SuperPolyChar2.Part56NativeDegreeAggregate

open Polynomial Finset GCDMonoid Part56NativeFrobeniusPoles
open scoped Classical
variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

noncomputable def rawDen (K : Type*) [Field K] (r : ℕ) : K[X] :=
  (X*actualD K (r+1))^2

noncomputable def rawNum (c : K) (r : ℕ) : K[X] :=
  numerator (2^(r+1)) c (actualD K (r+1)) (actualA c (r+1))

omit [Fintype K] in
theorem unsquared_den_eq (r : ℕ) :
    X*actualD K (r+1) = (X : K[X])^(2^(r+1)) - X := by
  have hp : 0 < 2^(r+1) := by positivity
  have e : 1+(2^(r+1)-1)=2^(r+1) := by omega
  calc
    _ = X + (X:K[X])^1 * X^(2^(r+1)-1) := by simp [actualD,mul_add]
    _ = _ := by rw [←pow_add,e]; simp [sub_eq_add_neg,CharTwo.neg_eq,add_comm]

theorem rawDen_nonzero (r : ℕ) (hq : Fintype.card K = 2^(r+1)) :
    rawDen K r ≠ 0 := by
  rw [rawDen,unsquared_den_eq,←hq]
  exact pow_ne_zero _ (X_pow_sub_X_ne_zero Fintype.one_lt_card)

theorem rawDen_roots (r : ℕ) (hq : Fintype.card K = 2^(r+1)) :
    (rawDen K r).roots = 2 • (univ : Finset K).val := by
  rw [rawDen,roots_pow,unsquared_den_eq,←hq,FiniteField.roots_X_pow_card_sub_X]

theorem rawDen_degree (r : ℕ) (hq : Fintype.card K = 2^(r+1)) :
    (rawDen K r).natDegree = 2 * Fintype.card K := by
  rw [rawDen,natDegree_pow,unsquared_den_eq,←hq]
  have deg : ((X : K[X])^(Fintype.card K) - X).natDegree = Fintype.card K := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using Fintype.one_lt_card (α:=K)),
      natDegree_X_pow]
  rw [deg,Nat.mul_comm]

theorem rawDen_splits (r : ℕ) (hq : Fintype.card K = 2^(r+1)) :
    (rawDen K r).Splits := by
  rw [splits_iff_card_roots,rawDen_roots r hq,rawDen_degree r hq,Multiset.card_nsmul]
  rfl

theorem rawDen_multiplicity (r : ℕ) (hq : Fintype.card K = 2^(r+1)) (a : K) :
    rootMultiplicity a (rawDen K r) = 2 := by
  rw [← count_roots,rawDen_roots r hq,Multiset.count_nsmul]
  simp

omit [Fintype K] [CharP K 2] in
/-- Given two actual local multiplicities, gcd takes their minimum.
This also treats the case in which the numerator vanishes to higher order. -/
theorem gcd_mul_root_le_iff {N D : K[X]} (hD : D ≠ 0) (a : K) (j : ℕ) :
    j ≤ rootMultiplicity a (gcd N D) ↔ (X-C a)^j ∣ N ∧ (X-C a)^j ∣ D := by
  have hG : gcd N D ≠ 0 := fun e => hD (zero_dvd_iff.mp (e ▸ gcd_dvd_right N D))
  rw [le_rootMultiplicity_iff hG]
  exact ⟨fun h => ⟨h.trans (gcd_dvd_left _ _), h.trans (gcd_dvd_right _ _)⟩,
    fun h => dvd_gcd h.1 h.2⟩

noncomputable def cancelMass (c : K) (r : ℕ) (a : K) : ℕ :=
  if a=0 then 1 else
  if (∑ i ∈ range (r+1), (a+c/a^2)^(2^i))=1 then 2 else 0

theorem gcd_root_count (c : K) (hc : c ≠ 0) (r : ℕ)
    (hq : Fintype.card K = 2^(r+1)) (a : K) :
    rootMultiplicity a (gcd (rawNum c r) (rawDen K r)) = cancelMass c r a := by
  let N := rawNum c r
  let D := rawDen K r
  let m := rootMultiplicity a (gcd N D)
  have d0 : D ≠ 0 := rawDen_nonzero r hq
  have Dm : rootMultiplicity a D=2 := rawDen_multiplicity r hq a
  have Ddiv : ∀ j, (X-C a)^j ∣ D ↔ j≤2 := fun j => by
    rw [←Dm,le_rootMultiplicity_iff d0]
  have general : ∀ j, j ≤ m ↔ (X-C a)^j ∣ N ∧ j≤2 := fun j => by
    rw [gcd_mul_root_le_iff d0,Ddiv]
  change m = cancelMass c r a
  have mle : m ≤ 2 := ((general m).mp le_rfl).2
  by_cases a0 : a=0
  · subst a
    simp only [cancelMass,ite_true]
    obtain ⟨h1,h2⟩ := actual_zero_factor c r hq hc
    have hm1 := (general 1).mpr ⟨by simpa [N,rawNum] using h1,by decide⟩
    have hm2 : ¬ 2≤m := fun h => h2 (by simpa [N,rawNum] using ((general 2).mp h).1)
    omega
  · have dv := actual_nonzero_factor c a a0 hq
    simp only [cancelMass,a0,ite_false]
    by_cases S : (∑ i ∈ range (r+1), (a+c/a^2)^(2^i))=1
    · have hm2 := (general 2).mpr ⟨dv.mpr S, le_rfl⟩
      simp [S]
      omega
    · have Droot : (actualD K (r+1)).eval a = 0 := by
        have p := FiniteField.pow_card_sub_one_eq_one a a0
        rw [hq] at p
        simp [actualD,p,CharTwo.add_self_eq_zero]
      have E := nonzero_place_cancellation (2^(r+1)) c (actualD K (r+1)) (actualA c (r+1)) a Droot
      have hm1 : ¬ 1 ≤ m := fun h => S (dv.mp (E.1.mpr (E.2.mp (by
        simpa [N,rawNum] using ((general 1).mp h).1))))
      simp [S]
      omega

theorem gcd_degree (c : K) (hc : c ≠ 0) (r : ℕ)
    (hq : Fintype.card K = 2^(r+1)) :
    (gcd (rawNum c r) (rawDen K r)).natDegree = ∑ a : K, cancelMass c r a := by
  let g := gcd (rawNum c r) (rawDen K r)
  have gs : g.Splits := (rawDen_splits r hq).of_dvd (rawDen_nonzero r hq) (gcd_dvd_right _ _)
  change g.natDegree = _
  calc _ = g.roots.card := gs.natDegree_eq_card_roots
       _ = ∑ a : K, g.roots.count a := (Multiset.sum_count_eq_card (fun _ _ => mem_univ _)).symm
       _ = _ := sum_congr rfl (fun a _ => by rw [count_roots]; exact gcd_root_count c hc r hq a)


open scoped Polynomial in
noncomputable def frobRational (c : K) (r : ℕ) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (rawNum c r) /
    algebraMap K[X] (RatFunc K) (rawDen K r)

/-- Exact reduced rational denominator degree: all cancellation is
accounted for by the finite places, with no omitted factors. -/
theorem denominator_degree (c : K) (hc : c ≠ 0) (r : ℕ)
    (hq : Fintype.card K = 2^(r+1)) :
    (frobRational c r).denom.natDegree =
      2*Fintype.card K - ∑ a : K, cancelMass c r a := by
  let N := rawNum c r
  let D := rawDen K r
  let g := gcd N D
  have d0 : D ≠ 0 := rawDen_nonzero r hq
  have g0 : g ≠ 0 := fun e => d0 (zero_dvd_iff.mp (e ▸ gcd_dvd_right N D))
  have eq : (D/g)*g = D := by rw [mul_comm]; exact EuclideanDomain.mul_div_cancel' g0 (gcd_dvd_right N D)
  have v0 : D/g ≠ 0 := fun e => d0 (by rw [← eq,e,zero_mul])
  have e := congrArg Polynomial.natDegree eq
  rw [natDegree_mul v0 g0,rawDen_degree r hq,gcd_degree c hc r hq] at e
  rw [frobRational, RatFunc.denom_div _ d0,
    natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr v0))]
  change (D/g).natDegree = _
  omega

end SuperPolyChar2.Part56NativeDegreeAggregate
#print axioms SuperPolyChar2.Part56NativeDegreeAggregate.gcd_degree
#print axioms SuperPolyChar2.Part56NativeDegreeAggregate.denominator_degree
