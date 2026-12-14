import SuperPolyChar2.Part56PrimePhaseAdapter
import SuperPolyChar2.Part56KloostermanDegenerate
import SuperPolyChar2.Part44bTraceSieve
import SuperPolyChar2.Part63FiniteOrthogonality
import Char2Chowla.Part27a3ALocalPhaseAnd3StepFq
import SuperPolyChar2.Part46l4FourierAP

/-!
# The actual Laurent phase and complete sums in even characteristic

The linear functional on the residue field is the absolute binary trace of
the top digit, not evaluation of the trace at one. Its nonzero scale is
independent of both Kloosterman coefficients. No squarefree CRT assertion
is needed at this single irreducible modulus.
-/

namespace SuperPolyChar2.Part63
open Polynomial Char2Chowla.Part27a1
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {P : K[X]}

/-- The first Laurent digit is the top coefficient after monic reduction.
This identity needs neither irreducibility nor characteristic two. -/
theorem laurent_top_digit (pm : P.Monic) (pos : 0 < P.natDegree) (u : K[X]) :
    ((X*u) /ₘ P).coeff 0 = (u %ₘ P).coeff (P.natDegree-1) := by
  let R := u %ₘ P
  have hd : R.natDegree < P.natDegree := natDegree_modByMonic_lt u pm (by
    intro h
    rw [h, natDegree_one] at pos
    exact (Nat.lt_irrefl 0) pos)
  have de : X*u = X*R + P*(X*(u /ₘ P)) := by
    calc
      _ = X*(R + P*(u /ₘ P)) := congrArg (X * ·) (modByMonic_add_div u P).symm
      _ = _ := by ring
  rw [de, add_divByMonic, mul_divByMonic_cancel_left _ pm, coeff_add, coeff_X_mul_zero, add_zero]
  change ((X*R) /ₘ P).coeff 0 = R.coeff (P.natDegree-1)
  by_cases hz : R = 0
  · simp [hz]
  have hdeg : (X*R).natDegree = R.natDegree+1 := by
    rw [natDegree_mul X_ne_zero hz, natDegree_X, add_comm]
  by_cases h : R.natDegree+1 < P.natDegree
  · have lt : (X*R).degree < P.degree := by
      rw [degree_eq_natDegree (mul_ne_zero X_ne_zero hz), degree_eq_natDegree pm.ne_zero, hdeg]
      exact_mod_cast h
    rw [(divByMonic_eq_zero_iff pm).mpr lt, coeff_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
  · have eq : (X*R).natDegree = P.natDegree := by omega
    have hle : P.degree ≤ (X*R).degree := by
      rw [degree_eq_natDegree (mul_ne_zero X_ne_zero hz), degree_eq_natDegree pm.ne_zero, eq]
    have dz : ((X*R) /ₘ P).natDegree = 0 := by
      rw [natDegree_divByMonic _ pm, eq, Nat.sub_self]
    have de2 : P.natDegree-1 = R.natDegree := by omega
    calc
      _ = ((X*R) /ₘ P).leadingCoeff := (congrArg ((X*R) /ₘ P).coeff dz).symm
      _ = (X*R).leadingCoeff := leadingCoeff_divByMonic_of_monic pm hle
      _ = R.coeff (P.natDegree-1) := by
        rw [leadingCoeff_mul, leadingCoeff_X, one_mul, de2, coeff_natDegree]

variable [CharP K 2]

/-- The additive bit of the top coefficient of the canonical remainder. -/
def evenResidueBit (pm : P.Monic) : AdjoinRoot P →+ ZMod 2 where
  toFun x := trK (((AdjoinRoot.modByMonicHom pm) x).coeff (P.natDegree-1))
  map_zero' := by simp
  map_add' x y := by simp

def evenPrimePhase (pm : P.Monic) (x : AdjoinRoot P) : ℝ :=
  binaryTraceChar ℝ (evenResidueBit pm x)

/-- Compatibility with the actual additive phases in the finite Fourier box. -/
theorem even_prime_phase_mk (pm : P.Monic) (a b : K[X]) :
    letI : Algebra (ZMod 2) K := ZMod.algebra K 2
    evenPrimePhase pm (AdjoinRoot.mk P a * AdjoinRoot.mk P b) =
      residueFTPhase (binaryTraceChar ℝ) P a b := by
  rw [← map_mul]
  rfl

/-- Actual one-digit quotient sign on arbitrary polynomial representatives. -/
theorem even_prime_phase_laurent (pm : P.Monic) (pos : 0 < P.natDegree) (u : K[X]) :
    evenPrimePhase pm (AdjoinRoot.mk P u) =
      binaryTraceChar ℝ (trK (((X*u) /ₘ P).coeff 0)) := by
  rw [laurent_top_digit pm pos]
  rfl

variable [Fintype K]

/-- The sign is nontrivial even if the absolute trace of 1 vanishes. -/
theorem even_residue_bit_detect (pm : P.Monic) (pos : 0 < P.natDegree) :
    ∃ x : AdjoinRoot P, evenResidueBit pm x = 1 := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  obtain ⟨x, -, hx⟩ := residue_trace_detects (k := ZMod 2) pm
    (one_ne_zero : (1:K[X]) ≠ 0) (by simpa using pos)
  rw [one_mul] at hx
  exact ⟨AdjoinRoot.mk P x, hx⟩

open Char2Chowla.Part1 Char2Chowla.Part25d1
open Part56KloostermanCRT Part56KloostermanDegenerate

omit [Fintype K] in
/-- The descended sign agrees with the trace large-sieve's rational phase. -/
theorem even_prime_phase_eq_primeSign (pm : P.Monic) (pos : 0 < P.natDegree) (a b : K[X]) :
    evenPrimePhase pm (AdjoinRoot.mk P a * AdjoinRoot.mk P b) = Part44b.primeSign P a b := by
  rw [← map_mul, even_prime_phase_laurent pm pos]
  unfold Part44b.primeSign Part42b.frequencyWord
  rw [pow_one]
  rfl

/-- On the binary base field this is the original Gauss-shell phase. -/
theorem even_prime_phase_eq_binary {D : (ZMod 2)[X]} (dm : D.Monic)
    (pos : 0 < D.natDegree) (x : AdjoinRoot D) :
    evenPrimePhase dm x = Part53FiniteGaussBinary.phase x := by
  have ht : ∀ t : ZMod 2, trK t = t := by
    obtain ⟨z, hz⟩ := trK_ne_zero (K := ZMod 2)
    have bit : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases bit z with h0 | h1
    · rw [h0, map_zero] at hz
      exact False.elim (hz rfl)
    rw [h1] at hz
    intro t
    rcases bit t with rfl | rfl
    · exact map_zero _
    exact (bit _).resolve_left hz
  obtain ⟨u,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [Part53FiniteGaussBinary.phase_mk dm, even_prime_phase_laurent dm pos, ht]
  unfold Part42c.primeSign Part42b.frequencyWord
  rw [pow_one, one_mul]
  rfl

section Prime

variable [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] [CharP (AdjoinRoot P) 2]

/-- A genuine trace phase with one fixed nonzero scaling coefficient for
all frequencies and all residues. -/
theorem even_prime_phase_trace (pm : P.Monic) (pos : 0 < P.natDegree) :
    ∃ c : AdjoinRoot P, c ≠ 0 ∧ ∀ x,
      evenPrimePhase pm x = (signZ2 (trK (c*x)):ℝ) := by
  obtain ⟨c,hc⟩ := Part56PrimePhaseAdapter.trace_representation (evenResidueBit pm)
  refine ⟨c, ?_, fun x => ?_⟩
  · intro cz
    obtain ⟨x,hx⟩ := even_residue_bit_detect pm pos
    rw [hc, cz, zero_mul, map_zero] at hx
    exact zero_ne_one hx
  · unfold evenPrimePhase
    rw [hc]
    change (if trK (c*x) = 0 then (1:ℝ) else -1) = _
    rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) (trK (c*x)) with h | h <;>
      norm_num [h, signZ2_zero, signZ2_one]

variable [Fintype (AdjoinRoot P)ˣ]

/-- Conversion to the native, unnormalized field Kloosterman sum. -/
theorem even_prime_complete_as_kloosterman (pm : P.Monic) (pos : 0 < P.natDegree) :
    ∃ c : AdjoinRoot P, c ≠ 0 ∧ ∀ a b,
      complete (evenPrimePhase pm) a b =
        (Part56KloostermanCurve.kloosterman (c*a) (c*b):ℝ) := by
  obtain ⟨c, cn, E⟩ := even_prime_phase_trace pm pos
  refine ⟨c, cn, fun a b => ?_⟩
  rw [show evenPrimePhase pm = (fun x => (signZ2 (trK (c*x)):ℝ)) from funext E]
  exact Part56PrimePhaseAdapter.complete_trace c a b

theorem even_prime_complete_right_zero (pm : P.Monic) (pos : 0 < P.natDegree)
    (a : AdjoinRoot P) (ha : a ≠ 0) :
    complete (evenPrimePhase pm) a 0 = -1 := by
  obtain ⟨c, cn, E⟩ := even_prime_complete_as_kloosterman pm pos
  rw [E, mul_zero, kloosterman_right_zero _ (mul_ne_zero cn ha), Int.cast_neg, Int.cast_one]

theorem even_prime_complete_left_zero (pm : P.Monic) (pos : 0 < P.natDegree)
    (b : AdjoinRoot P) (hb : b ≠ 0) :
    complete (evenPrimePhase pm) 0 b = -1 := by
  obtain ⟨c, cn, E⟩ := even_prime_complete_as_kloosterman pm pos
  rw [E, mul_zero, kloosterman_left_zero _ (mul_ne_zero cn hb), Int.cast_neg, Int.cast_one]

theorem even_prime_complete_both_zero (pm : P.Monic) (pos : 0 < P.natDegree) :
    complete (evenPrimePhase pm) 0 0 = (Fintype.card (AdjoinRoot P):ℝ)-1 := by
  obtain ⟨c, -, E⟩ := even_prime_complete_as_kloosterman pm pos
  rw [E, mul_zero, kloosterman_both_zero, Int.cast_sub, Int.cast_natCast, Int.cast_one]

theorem even_prime_complete_bound_or_one_zero (pm : P.Monic) (pos : 0 < P.natDegree)
    {a b : AdjoinRoot P} (h : a ≠ 0 ∨ b ≠ 0) :
    |complete (evenPrimePhase pm) a b| ≤ 2*Real.sqrt (Fintype.card (AdjoinRoot P):ℝ) := by
  obtain ⟨c, cn, E⟩ := even_prime_complete_as_kloosterman pm pos
  rw [E]
  exact sharp_or_one_zero (h.imp (mul_ne_zero cn) (mul_ne_zero cn))

end Prime

/-- Direct polynomial-coefficient version: at least one coefficient is
nonzero modulo P. The scale q is the size of the finite base field. -/
theorem even_prime_complete_bound_mk (pm : P.Monic) (pi : Irreducible P)
    [Fintype (AdjoinRoot P)ˣ] {a b : K[X]} (h : ¬ P ∣ a ∨ ¬ P ∣ b) :
    |complete (evenPrimePhase pm) (AdjoinRoot.mk P a) (AdjoinRoot.mk P b)| ≤
      2*Real.sqrt ((Fintype.card K:ℝ)^P.natDegree) := by
  let _ : Fact (Irreducible P) := ⟨pi⟩
  let _ : Fintype (AdjoinRoot P) := Part46l4.residueFintype pm
  let _ : CharP (AdjoinRoot P) 2 :=
    charP_of_injective_algebraMap (algebraMap K (AdjoinRoot P)).injective 2
  have H := even_prime_complete_bound_or_one_zero pm pi.natDegree_pos
    (a := AdjoinRoot.mk P a) (b := AdjoinRoot.mk P b)
    (h.imp (mt AdjoinRoot.mk_eq_zero.mp) (mt AdjoinRoot.mk_eq_zero.mp))
  rw [Char2Chowla.Part27a3A.card_adjoinRootK P, Nat.cast_pow] at H
  exact H

/-- Prime factor in the strip normalization. Only simultaneous divisibility
costs the additional square root; no penalty is charged on either axis. -/
theorem even_prime_complete_bound_all (pm : P.Monic) (pi : Irreducible P)
    [Fintype (AdjoinRoot P)ˣ] (a b : K[X]) :
    |complete (evenPrimePhase pm) (AdjoinRoot.mk P a) (AdjoinRoot.mk P b)| ≤
      2*Real.sqrt ((Fintype.card K:ℝ)^P.natDegree) *
        (if P ∣ a ∧ P ∣ b then Real.sqrt ((Fintype.card K:ℝ)^P.natDegree) else 1) := by
  by_cases hab : P ∣ a ∧ P ∣ b
  · let _ : Fact (Irreducible P) := ⟨pi⟩
    let _ : Fintype (AdjoinRoot P) := Part46l4.residueFintype pm
    let _ : CharP (AdjoinRoot P) 2 :=
      charP_of_injective_algebraMap (algebraMap K (AdjoinRoot P)).injective 2
    have hq : (1:ℝ) ≤ (Fintype.card K:ℝ)^P.natDegree :=
      one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := K))
    rw [ite_eq_left hab, AdjoinRoot.mk_eq_zero.mpr hab.1, AdjoinRoot.mk_eq_zero.mpr hab.2,
      even_prime_complete_both_zero pm pi.natDegree_pos,
      Char2Chowla.Part27a3A.card_adjoinRootK P, Nat.cast_pow, qK, mul_assoc, Real.mul_self_sqrt
        (by positivity), abs_of_nonneg (sub_nonneg.mpr hq)]
    linarith
  · rw [ite_eq_right hab, mul_one]
    exact even_prime_complete_bound_mk pm pi (not_and_or.mp hab)

end
end SuperPolyChar2.Part63
