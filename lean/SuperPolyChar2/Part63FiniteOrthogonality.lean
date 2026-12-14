import SuperPolyChar2.Part63ResidueTrace
import SuperPolyChar2.Part63FourthHolder
import Mathlib.Tactic.GCongr
import SuperPolyChar2.Part63ReciprocalAlgebra
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.AddChar
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Complete additive orthogonality for polynomial residues

Sum over the full degree box, not only over its units. The modulus need not
be irreducible or squarefree. The detecting translate is produced by the
nondegenerate trace pairing rather than by assuming that trace(1) is nonzero.
-/

namespace SuperPolyChar2.Part63
open Polynomial Finset
open scoped Classical

section Translation

/-- Orthogonality by translating through an element with nontrivial phase. -/
theorem additive_translate_zero {G R : Type*} [AddGroup G] [Fintype G]
    [CommRing R] [IsDomain R] (χ : AddChar G R) (hχ : χ ≠ 0) :
    (∑ x : G, χ x) = 0 := by
  obtain ⟨y, hy⟩ := AddChar.ne_zero_iff.mp hχ
  refine eq_zero_of_mul_eq_self_left hy ?_
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.addLeft y) _ _
    (fun x => (χ.map_add_eq_mul y x).symm)

end Translation

variable {k K R : Type*} [Field k] [Field K] [Algebra k K] [CommRing R]

/-- A trace phase on arbitrary polynomial representatives. -/
noncomputable def residueFTPhase (ψ : AddChar k R) (E a x : K[X]) : R :=
  ψ (Algebra.trace k K (((a*x) %ₘ E).coeff (E.natDegree-1)))

theorem residue_phase_add (ψ : AddChar k R) (E a b x : K[X]) :
    residueFTPhase ψ E (a+b) x = residueFTPhase ψ E a x * residueFTPhase ψ E b x := by
  unfold residueFTPhase
  rw [add_mul, add_modByMonic, coeff_add, map_add, ψ.map_add_eq_mul]

noncomputable def residueFTCharacter (ψ : AddChar k R) (E a : K[X]) :
    AddChar (degreeLT K E.natDegree) R where
  toFun x := residueFTPhase ψ E a x.val
  map_zero_eq_one' := by simp [residueFTPhase]
  map_add_eq_mul' x y := by
    change residueFTPhase ψ E a (x.val+y.val) =
      residueFTPhase ψ E a x.val * residueFTPhase ψ E a y.val
    unfold residueFTPhase
    rw [mul_add, add_modByMonic, coeff_add, map_add, ψ.map_add_eq_mul]

variable [FiniteDimensional k K] [Algebra.IsSeparable k K]

/-- Nondegeneracy for every nonzero residue, including zero divisors. -/
theorem residue_character_nontrivial (ψ : AddChar k R) (hψ : ψ 1 ≠ 1)
    {E a : K[X]} (hE : E.Monic) (ha : ¬ E ∣ a) :
    residueFTCharacter ψ E a ≠ 0 := by
  have hn : a %ₘ E ≠ 0 := mt (modByMonic_eq_zero_iff_dvd hE).mp ha
  have hd : (a %ₘ E).natDegree < E.natDegree := by
    rw [natDegree_lt_iff_degree_lt hn, ← degree_eq_natDegree hE.ne_zero]
    exact degree_modByMonic_lt _ hE
  obtain ⟨x,hx,hpair⟩ := residue_trace_detects (k := k) hE hn hd
  have hbox : x ∈ degreeLT K E.natDegree :=
    mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast hx))
  have heq : ((a %ₘ E)*x) %ₘ E = (a*x) %ₘ E := by
    apply modByMonic_eq_of_dvd_sub hE
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_modByMonic_sub a E) _
  rw [heq] at hpair
  refine AddChar.ne_zero_iff.mpr ⟨⟨x,hbox⟩, ?_⟩
  change residueFTPhase ψ E a x ≠ 1
  unfold residueFTPhase
  rwa [hpair]

variable [Fintype K] [IsDomain R]

noncomputable local instance residueFTBox (d : ℕ) : Fintype (degreeLT K d) :=
  Fintype.ofEquiv (Fin d → K) (degreeLTEquiv K d).toEquiv.symm

/-- The full frequency sum is the modulus cardinality precisely on divisibility. -/
theorem residue_trace_orthogonality (ψ : AddChar k R) (hψ : ψ 1 ≠ 1)
    {E : K[X]} (hE : E.Monic) (a : K[X]) :
    (∑ x : degreeLT K E.natDegree, residueFTPhase ψ E a x.val) =
      if E ∣ a then (Fintype.card K : R) ^ E.natDegree else 0 := by
  by_cases ha : E ∣ a
  · rw [ite_eq_left ha]
    have hc : Fintype.card (degreeLT K E.natDegree) = Fintype.card K ^ E.natDegree := by
      rw [Fintype.card_congr (degreeLTEquiv K E.natDegree).toEquiv]
      simp
    have hp (x : degreeLT K E.natDegree) : residueFTPhase ψ E a x.val = 1 := by
      have hz := (modByMonic_eq_zero_iff_dvd hE).mpr (dvd_mul_of_dvd_left ha x.val)
      simp [residueFTPhase, hz]
    simp [hp, hc]
  · rw [ite_eq_right ha]
    exact additive_translate_zero _ (residue_character_nontrivial ψ hψ hE ha)

/-- Exact signed frequency difference, without a coprimality restriction on
either frequency or their difference. -/
theorem residue_trace_difference (ψ : AddChar k R) (hψ : ψ 1 ≠ 1)
    {E : K[X]} (hE : E.Monic) (a b : K[X]) :
    (∑ x : degreeLT K E.natDegree, residueFTPhase ψ E (a-b) x.val) =
      if E ∣ a-b then (Fintype.card K : R) ^ E.natDegree else 0 :=
  residue_trace_orthogonality ψ hψ hE (a-b)


/-- Exact fourth moment without absolute values. Over characteristic two
and with real weights and phases this is the absolute fourth moment. -/
theorem residue_trace_fourth_moment {I : Type*} (A : Finset I) (W : I → R)
    (f : I → K[X]) (ψ : AddChar k R) (hψ : ψ 1 ≠ 1)
    {E : K[X]} (hE : E.Monic) :
    (∑ x : degreeLT K E.natDegree,
      (∑ i ∈ A, W i * residueFTPhase ψ E (f i) x.val)^4) =
    ∑ i ∈ A, ∑ j ∈ A, ∑ r ∈ A, ∑ s ∈ A,
      (W i * W j * W r * W s) *
        (if E ∣ f i + f j + f r + f s then (Fintype.card K : R) ^ E.natDegree else 0) := by
  calc
    _ = ∑ x : degreeLT K E.natDegree, ∑ i ∈ A, ∑ j ∈ A, ∑ r ∈ A, ∑ s ∈ A,
      (W i * W j * W r * W s) * residueFTPhase ψ E (f i + f j + f r + f s) x.val := by
      apply sum_congr rfl
      intro x _
      rw [pow_succ, pow_succ, pow_two]
      simp only [sum_mul, mul_sum, residue_phase_add]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro s _
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      rw [← Finset.mul_sum, residue_trace_orthogonality ψ hψ hE]

/-- Concrete binary phase, in any commutative coefficient ring. -/
def binaryTraceChar (R : Type*) [CommRing R] : AddChar (ZMod 2) R where
  toFun t := if t = 0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    have h : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;>
      simp [CharTwo.add_self_eq_zero]

omit [IsDomain R] in
theorem binary_trace_nontrivial [CharZero R] : binaryTraceChar R 1 ≠ 1 := by
  change (if (1 : ZMod 2) = 0 then (1 : R) else -1) ≠ 1
  rw [ite_eq_right one_ne_zero, Ne, neg_eq_iff_add_eq_zero, one_add_one_eq_two]
  exact two_ne_zero

/-- The sign-valued orthogonality relation in the characteristic-two case. -/
theorem binary_trace_orthogonality [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    [Algebra.IsSeparable (ZMod 2) K] {E : K[X]} (hE : E.Monic) (a b : K[X]) :
    (∑ x : degreeLT K E.natDegree, residueFTPhase (binaryTraceChar ℤ) E (a-b) x.val) =
      if E ∣ a-b then (Fintype.card K : ℤ) ^ E.natDegree else 0 :=
  residue_trace_difference _ binary_trace_nontrivial hE a b


/-- Weighted fourth moment over all residues, measured against the actual
unit-supported inverse collisions. A weight may vanish on any row; a row
with nonzero weight must carry a genuine inverse modulo E. -/
theorem reciprocal_fourth_moment_le (A : Finset K[X]) (W : K[X] → ℝ)
    (ι : K[X] → K[X]) (η : K[X]) (ψ : AddChar k ℝ) (hψ : ψ 1 ≠ 1)
    {E : K[X]} (hE : E.Monic) {B : ℝ} (hW : ∀ x ∈ A, |W x| ≤ B)
    (hunit : ∀ x ∈ A, W x ≠ 0 → E ∣ x * ι x - 1) :
    (∑ x : degreeLT K E.natDegree,
      (∑ i ∈ A, W i * residueFTPhase ψ E (η * ι i) x.val)^4) ≤
      (Fintype.card K : ℝ)^E.natDegree * B^4 * (reciprocalInverseEnergy A E η ι : ℝ) := by
  rw [residue_trace_fourth_moment A W (fun i => η * ι i) ψ hψ hE]
  unfold reciprocalInverseEnergy
  simp only [card_filter, Finset.sum_product, Nat.cast_sum, Finset.mul_sum, ← mul_add]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj =>
    sum_le_sum fun r hr => sum_le_sum fun s hs => ?_
  have hB : 0 ≤ B := (abs_nonneg _).trans (hW i hi)
  have hq : 0 ≤ (Fintype.card K : ℝ)^E.natDegree := pow_nonneg (Nat.cast_nonneg _) _
  by_cases hu : E ∣ i * ι i - 1 ∧ E ∣ j * ι j - 1 ∧ E ∣ r * ι r - 1 ∧
      E ∣ s * ι s - 1 ∧ E ∣ η * (ι i + ι j + ι r + ι s)
  · rw [ite_eq_left hu, ite_eq_left hu.2.2.2.2, Nat.cast_one, mul_one, mul_comm _ (B^4)]
    apply mul_le_mul_of_nonneg_right _ hq
    apply (le_abs_self _).trans
    simp only [abs_mul]
    rw [show B^4 = B*B*B*B by ring]
    exact mul_le_mul (mul_le_mul (mul_le_mul (hW i hi) (hW j hj) (abs_nonneg _) hB)
      (hW r hr) (abs_nonneg _) (mul_nonneg hB hB))
      (hW s hs) (abs_nonneg _) (mul_nonneg (mul_nonneg hB hB) hB)
  · rw [ite_eq_right hu, Nat.cast_zero, mul_zero]
    by_cases hh : E ∣ η * (ι i + ι j + ι r + ι s)
    · have hz : W i * W j * W r * W s = 0 := by
        by_contra h
        simp only [mul_eq_zero, not_or] at h
        exact hu ⟨hunit i hi h.1.1.1, hunit j hj h.1.1.2, hunit r hr h.1.2, hunit s hs h.2, hh⟩
      rw [hz, zero_mul]
    · rw [ite_eq_right hh, mul_zero]


/-- Actual bilinear sum on two unit boxes. The complete additive moment
is proved above, not required as an input. -/
theorem reciprocal_bilinear_fourth_le (A V : Finset K[X]) (E η : K[X])
    (ι : K[X] → K[X]) (W α : K[X] → ℝ) (φ : K[X] → degreeLT K E.natDegree)
    (ψ : AddChar k ℝ) (hψ : ψ 1 ≠ 1) (hE : E.Monic) {C B : ℝ}
    (hα : ∀ v ∈ V, |α v| ≤ C) (hdeg : ∀ v ∈ V, v.natDegree < E.natDegree)
    (hinv : ∀ v ∈ V, E ∣ v * (φ v).val - 1) (hW : ∀ x ∈ A, |W x| ≤ B)
    (hunit : ∀ x ∈ A, W x ≠ 0 → E ∣ x * ι x - 1) :
    |∑ v ∈ V, α v * ∑ i ∈ A, W i * residueFTPhase ψ E (η * ι i) (φ v).val| ^ 4 ≤
      (V.card : ℝ)^3 * C^4 * ((Fintype.card K : ℝ)^E.natDegree * B^4 *
        (reciprocalInverseEnergy A E η ι : ℝ)) :=
  reciprocal_outer_fourth_le A V E η ι α
    (fun x => ∑ i ∈ A, W i * residueFTPhase ψ E (η * ι i) x.val) φ hα hdeg hinv
    (reciprocal_fourth_moment_le A W ι η ψ hψ hE hW hunit)

/-- A simultaneous bound over the original moduli, without reducing the
frequencies or paying a gcd factor. Weights, outer boxes and residue lifts
can vary with the modulus. Only the genuine shortness and unit conditions
are imposed, not an assumed fourth-moment estimate. -/
theorem reciprocal_bilinear_sum_le [CharP K 2]
    (A S : Finset K[X]) (V : K[X] → Finset K[X])
    (ι : K[X] → K[X] → K[X]) (W α : K[X] → K[X] → ℝ)
    (φ : ∀ E : K[X], K[X] → degreeLT K E.natDegree)
    (ψ : AddChar k ℝ) (hψ : ψ 1 ≠ 1) {η : K[X]} {u j T : ℕ} {C B : ℝ}
    (hη : η ≠ 0) (hA : ∀ x ∈ A, x ≠ 0 ∧ x.natDegree ≤ u)
    (hE : ∀ E ∈ S, E.Monic ∧ E.natDegree ≤ j)
    (hV : ∀ E ∈ S, (V E).card ≤ T)
    (hα : ∀ E ∈ S, ∀ v ∈ V E, |α E v| ≤ C)
    (hdeg : ∀ E ∈ S, ∀ v ∈ V E, v.natDegree < E.natDegree)
    (hinv : ∀ E ∈ S, ∀ v ∈ V E, E ∣ v * (φ E v).val - 1)
    (hW : ∀ E ∈ S, ∀ x ∈ A, |W E x| ≤ B)
    (hunit : ∀ E ∈ S, ∀ x ∈ A, W E x ≠ 0 → E ∣ x * ι E x - 1) :
    let D := reciprocalDivisorMaximum K (max (4*u) (η.natDegree + 3*u))
    (∑ E ∈ S, |∑ v ∈ V E, α E v *
      ∑ i ∈ A, W E i * residueFTPhase ψ E (η * ι E i) (φ E v).val| ^ 4) ≤
      (T : ℝ)^3 * C^4 * ((Fintype.card K : ℝ)^j * B^4 *
        ((S.card * A.card^2 * (1 + D) + A.card^4 * D : ℕ) : ℝ)) := by
  have hq : (1 : ℝ) ≤ Fintype.card K := by
    exact_mod_cast (show 1 ≤ Fintype.card K from Fintype.card_pos)
  have hbound := reciprocal_inverse_energy_sum_le A S ι hη hA
  apply le_trans (b := (T : ℝ)^3 * C^4 * ((Fintype.card K : ℝ)^j * B^4 *
    ((∑ E ∈ S, reciprocalInverseEnergy A E η (ι E) : ℕ) : ℝ)))
  · rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    apply sum_le_sum
    intro E he
    have hr := reciprocal_bilinear_fourth_le A (V E) E η (ι E) (W E) (α E)
      (φ E) ψ hψ (hE E he).1 (hα E he) (hdeg E he) (hinv E he) (hW E he) (hunit E he)
    refine hr.trans ?_
    have hv : ((V E).card : ℝ) ≤ T := by exact_mod_cast hV E he
    have hd := (hE E he).2
    gcongr
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Nat.cast_le.mpr hbound

end SuperPolyChar2.Part63
