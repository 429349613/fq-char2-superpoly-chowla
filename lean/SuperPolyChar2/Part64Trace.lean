import SuperPolyChar2.Part53AdditiveVaughanArithmetic

/-!
# Depth-one coefficient strata
The trace is the second leading coefficient, and is zero for every
constant. All counting below is finite and characteristic-independent.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Part46f Part46h1
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

/-- The first non-leading coefficient, not the finite-field absolute trace. -/
def coeffTrace (F : K[X]) : K := F.nextCoeff

@[simp] theorem coeffTrace_C (a : K) : coeffTrace (C a) = 0 := nextCoeff_C_eq_zero a

@[simp] theorem coeffTrace_one : coeffTrace (1 : K[X]) = 0 := by
  simpa using (coeffTrace_C (K := K) 1)

theorem coeffTrace_eq_coeff {F : K[X]} (hF : 0 < F.natDegree) :
    coeffTrace F = F.coeff (F.natDegree - 1) := nextCoeff_of_natDegree_pos hF

theorem coeffTrace_mul {D E : K[X]} (hD : D.Monic) (hE : E.Monic) :
    coeffTrace (D * E) = coeffTrace D + coeffTrace E := hD.nextCoeff_mul hE

theorem coeffTrace_pow {P : K[X]} (hP : P.Monic) (j : ℕ) :
    coeffTrace (P^j) = j • coeffTrace P := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, coeffTrace_mul (hP.pow j) hP, ih, succ_nsmul]

private def traceModel (n : ℕ) (a : K) : K[X] := X^(n+1) + C a * X^n

private theorem traceModel_spec (n : ℕ) (a : K) :
    (traceModel n a).Monic ∧ (traceModel n a).natDegree = n+1 ∧
      coeffTrace (traceModel n a) = a := by
  have hlt : (C a * X^n : K[X]).degree < (X^(n+1) : K[X]).degree :=
    (degree_C_mul_X_pow_le n a).trans_lt (by
      rw [degree_X_pow]; exact_mod_cast Nat.lt_succ_self n)
  have hd : (traceModel n a).natDegree = n+1 := by
    rw [traceModel, natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
  refine ⟨(monic_X_pow _).add_of_left hlt, hd, ?_⟩
  rw [coeffTrace_eq_coeff (by rw [hd]; omega), hd, Nat.add_sub_cancel]
  simp [traceModel]

variable [Fintype K]
attribute [local instance] fintypeDegreeLTK

/-- The actual degree-`n` monics with a prescribed first non-leading coefficient. -/
def traceStratum (K : Type*) [Field K] [Fintype K] (n : ℕ) (a : K) : Finset K[X] :=
  (monics K n).filter fun F => coeffTrace F = a

theorem mem_traceStratum {r : ℕ} {a : K} {F : K[X]} :
    F ∈ traceStratum K r a ↔ F.Monic ∧ F.natDegree=r ∧ coeffTrace F=a := by
  simp only [traceStratum, mem_filter, mem_monic_layer, and_assoc]

theorem traceStratum_card_succ (n : ℕ) (a : K) :
    (traceStratum K (n+1) a).card = (qK K)^n := by
  obtain ⟨hm, hd, ha⟩ := traceModel_spec n a
  rw [← card_degreeLTK (K := K) n, ← card_univ]
  symm
  refine card_bij (fun p _ => traceModel n a + (p : K[X])) ?_ ?_ ?_
  · intro p _
    have hp : (p : K[X]).degree < (traceModel n a).degree := by
      rw [degree_eq_natDegree hm.ne_zero, hd]
      exact (mem_degreeLT.mp p.2).trans (by exact_mod_cast Nat.lt_succ_self n)
    have he := natDegree_add_eq_left_of_degree_lt hp
    refine mem_traceStratum.mpr ⟨hm.add_of_left hp, he.trans hd, ?_⟩
    rw [coeffTrace_eq_coeff (by rw [he, hd]; omega), he, hd, Nat.add_sub_cancel, coeff_add,
      (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp p.2) n le_rfl, add_zero]
    rwa [coeffTrace_eq_coeff (by rw [hd]; omega), hd, Nat.add_sub_cancel] at ha
  · intro p _ q _ eq
    exact Subtype.ext (add_left_cancel eq)
  · intro F hF
    obtain ⟨fM, fD, fA⟩ := mem_traceStratum.mp hF
    have hE : F - traceModel n a ∈ degreeLT K n := by
      rw [mem_degreeLT, degree_lt_iff_coeff_zero]
      intro k hk
      rw [coeff_sub]
      by_cases e : k = n
      · subst k
        rw [coeffTrace_eq_coeff (by rw [fD]; omega), fD, Nat.add_sub_cancel] at fA
        rw [coeffTrace_eq_coeff (by rw [hd]; omega), hd, Nat.add_sub_cancel] at ha
        rw [fA, ha, sub_self]
      by_cases e' : k = n+1
      · rw [e', ← fD, fM.coeff_natDegree, fD, ← hd, hm.coeff_natDegree, sub_self]
      rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < k),
        coeff_eq_zero_of_natDegree_lt (by omega : (traceModel n a).natDegree < k), sub_zero]
    exact ⟨⟨F - traceModel n a, hE⟩, mem_univ _, by change traceModel n a+(F-traceModel n a)=F; abel⟩

theorem traceStratum_card {r : ℕ} (hr : 0 < r) (a : K) :
    (traceStratum K r a).card = (qK K)^(r-1) := by
  cases r with
  | zero => omega
  | succ n => simpa using traceStratum_card_succ n a

/-- Multiplying by a fixed positive- or zero-degree monic shifts the exact
trace class of its complementary monic factor. The strict degree cut is
essential: the complement must still have a free trace coordinate. -/
theorem traceStratum_dvd_card {r : ℕ} (a : K) {D : K[X]} (hD : D.Monic)
    (hd : D.natDegree < r) :
    ((traceStratum K r a).filter fun F => D ∣ F).card =
      (qK K)^(r-D.natDegree-1) := by
  rw [← traceStratum_card (K := K) (r := r-D.natDegree) (by omega) (a-coeffTrace D)]
  symm
  refine card_bij (fun E _ => D*E) ?_ ?_ ?_
  · intro E hE
    obtain ⟨em, ed, ea⟩ := mem_traceStratum.mp hE
    refine mem_filter.mpr ⟨mem_traceStratum.mpr ⟨hD.mul em, ?_, ?_⟩, dvd_mul_right _ _⟩
    · rw [hD.natDegree_mul em, ed]; omega
    · rw [coeffTrace_mul hD em, ea]; abel
  · intro E _ E' _ eq
    exact mul_left_cancel₀ hD.ne_zero eq
  · intro F hF
    obtain ⟨hF, E, rfl⟩ := mem_filter.mp hF
    obtain ⟨fm, fd, fa⟩ := mem_traceStratum.mp hF
    have em := Monic.of_mul_monic_left hD fm
    rw [hD.natDegree_mul em] at fd
    rw [coeffTrace_mul hD em] at fa
    have ed : E.natDegree = r-D.natDegree := by omega
    have ea : coeffTrace E = a-coeffTrace D := by
      rw [← fa]; abel
    exact ⟨E, mem_traceStratum.mpr ⟨em, ed, ea⟩, rfl⟩

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.coeffTrace_C
#print axioms SuperPolyChar2.Part64.coeffTrace_one
#print axioms SuperPolyChar2.Part64.coeffTrace_eq_coeff
#print axioms SuperPolyChar2.Part64.coeffTrace_mul
#print axioms SuperPolyChar2.Part64.coeffTrace_pow
#print axioms SuperPolyChar2.Part64.mem_traceStratum
#print axioms SuperPolyChar2.Part64.traceStratum_card_succ
#print axioms SuperPolyChar2.Part64.traceStratum_card
#print axioms SuperPolyChar2.Part64.traceStratum_dvd_card
