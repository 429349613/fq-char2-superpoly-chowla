import SuperPolyChar2.Part36aConductorSquaredBarrier

/-!
# Frontier 10A: algebraic reductions for linearized polynomial families

This module records exact residue and Frobenius identities. The identities
alone do not imply an asymptotic cancellation estimate.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SuperPolyChar2.Part51

open Polynomial
open scoped Classical
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open SuperPolyChar2.Part36a

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The iterated characteristic-two Frobenius, acting on polynomials. -/
noncomputable def frobIter : ℕ → K[X] → K[X]
  | 0, F => F
  | j + 1, F => frobIter j F ^ 2

omit [Fintype K] [CharP K 2] in
theorem frobIter_eq_pow (j : ℕ) (F : K[X]) : frobIter j F = F ^ (2 ^ j) := by
  induction j with
  | zero => simp [frobIter]
  | succ j ih => rw [frobIter, ih, ← pow_mul, pow_succ]

omit [Fintype K] in
theorem frobIter_add (j : ℕ) (F H : K[X]) :
    frobIter j (F + H) = frobIter j F + frobIter j H := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [frobIter, ih, CharTwo.add_sq]

omit [Fintype K] [CharP K 2] in
theorem frobIter_mul (j : ℕ) (F H : K[X]) :
    frobIter j (F * H) = frobIter j F * frobIter j H := by
  rw [frobIter_eq_pow, frobIter_eq_pow, frobIter_eq_pow, mul_pow]

/-- The coefficient function is numbered from zero, so its contribution
at index `j` is `c j ^ 2 * F ^ (2 ^ (j + 1))`. -/
noncomputable def linearized {d : ℕ} (Q A B : K[X]) (c : Fin d → K[X]) (F : K[X]) : K[X] :=
  Q * ∑ j, (c j * frobIter (j : ℕ) F) ^ 2 + A * F + B

omit [Fintype K] [CharP K 2] in
theorem linearized_eq_powers {d : ℕ} (Q A B : K[X]) (c : Fin d → K[X]) (F : K[X]) :
    linearized Q A B c F =
      Q * ∑ j, (c j) ^ 2 * F ^ (2 ^ ((j : ℕ) + 1)) + A * F + B := by
  unfold linearized
  simp only [frobIter_eq_pow, mul_pow, ← pow_mul, pow_succ (2 : ℕ)]

omit [Fintype K] in
theorem linearized_translate {d : ℕ} (Q A B : K[X]) (c : Fin d → K[X]) (F H : K[X]) :
    linearized Q A B c (F + H) =
      linearized Q A B c F + linearized Q A 0 c H := by
  simp only [linearized, frobIter_add, mul_add, CharTwo.add_sq, Finset.sum_add_distrib,
    add_zero]
  ring

omit [Fintype K] [CharP K 2] in
theorem modulus_dvd_frobIter (j : ℕ) (M H : K[X]) : M ∣ frobIter j (M * H) := by
  rw [frobIter_eq_pow, mul_pow]
  have hp : 0 < (2 : ℕ) ^ j := pow_pos (by decide) _
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [hk, pow_succ, mul_comm (M ^ k) M, mul_assoc]
  exact dvd_mul_right M _

omit [Fintype K] in
theorem linearized_residue_invariant {d : ℕ} (Q A B M : K[X]) (c : Fin d → K[X])
    (F H : K[X]) :
    M ∣ linearized Q A B c (F + M * H) - linearized Q A B c F := by
  rw [linearized_translate, add_sub_cancel_left]
  unfold linearized
  rw [add_zero]
  apply dvd_add
  · apply dvd_mul_of_dvd_right
    apply Finset.dvd_sum
    intro j _
    have h : M ∣ c j * frobIter (j : ℕ) (M * H) :=
      dvd_mul_of_dvd_right (modulus_dvd_frobIter (j : ℕ) M H) _
    rw [pow_two]
    exact dvd_mul_of_dvd_left h _
  · exact ⟨A * H, by ring⟩

omit [Fintype K] in
/-- The square-divisibility test at each boundary prime is constant on a
class modulo the square of the common squarefree coefficient. -/
theorem square_boundary_divisibility {d : ℕ} (Q A B P : K[X]) (c : Fin d → K[X])
    (F H : K[X]) (hp : P ∣ Q) :
    (P ^ 2 ∣ linearized Q A B c (F + Q ^ 2 * H)) ↔
      P ^ 2 ∣ linearized Q A B c F := by
  have hd : P ^ 2 ∣ linearized Q A B c (F + Q ^ 2 * H) -
      linearized Q A B c F :=
    (pow_dvd_pow_of_dvd hp 2).trans (linearized_residue_invariant Q A B (Q ^ 2) c F H)
  constructor
  · intro h
    convert dvd_sub h hd using 1; ring
  · intro h
    convert dvd_add hd h using 1; ring

omit [Fintype K] [CharP K 2] in
/-- On a class where the boundary prime squares are absent, split
`Q = g * R` and `G = g * V`. This sign transfer does not discard classes
where a boundary prime divides the value exactly once. -/
theorem mobius_boundary_transfer (g R V : K[X])
    (hgR : IsCoprime g R) (hgV : IsCoprime g V) (hRV : IsCoprime R V)
    (hR : Squarefree R) :
    muK (g * V) = muK (g * R) * muK (R * V) := by
  have hsq : muK R * muK R = 1 := by
    unfold muK
    rw [ite_eq_left hR, ← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
  rw [muK_mul_coprime hgR, muK_mul_coprime hgV, muK_mul_coprime hRV]
  calc
    muK g * muK V = muK g * ((muK R * muK R) * muK V) := by rw [hsq, one_mul]
    _ = muK g * muK R * (muK R * muK V) := by ring

omit [Fintype K] [CharP K 2] in
/-- Liouville allows multiplying the value by the entire boundary factor
without imposing any coprimality condition. -/
theorem liouville_boundary_transfer (Q G : K[X]) (hQ : Q ≠ 0) :
    lambdaK G = lambdaK Q * lambdaK (Q * G) := by
  have hsq : lambdaK Q * lambdaK Q = 1 := by
    unfold lambdaK
    rw [ite_eq_right hQ, ← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
  rw [lambdaK_mul, ← mul_assoc, hsq, one_mul]

omit [Fintype K] in
/-- Exact class conversion after clearing both copies of the common factor
`g` from the original value and the boundary multiplier. The transformed
linear term is `g * R^3 * A`, with `Q = g * R`. -/
theorem linearized_boundary_class {d : ℕ} (g R A B B₀ : K[X])
    (c : Fin d → K[X]) (F₀ H : K[X])
    (h₀ : linearized (g * R) A B c F₀ = g * B₀) :
    g ^ 2 * linearized 1 (g * R ^ 3 * A) (R * B₀)
      (fun j => R * c j * frobIter (j : ℕ) ((g * R) ^ 2)) H =
      (g * R) * linearized (g * R) A B c (F₀ + (g * R) ^ 2 * H) := by
  rw [linearized_translate, h₀]
  unfold linearized
  simp only [frobIter_mul, one_mul, add_zero, mul_pow]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

omit [Fintype K] in
private theorem sum_sq_eq_sq_sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) :
    ∑ i ∈ s, f i ^ 2 = (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih, CharTwo.add_sq]

theorem split1_sq (F : K[X]) : split1K (F ^ 2) = 0 := by
  simpa using (split1K_frob (K := K) F 0)

/-- The odd coordinate of the family with square coefficients only sees its
linear and constant terms. -/
theorem odd_linearized {d : ℕ} (A B : K[X]) (c : Fin d → K[X]) (F : K[X]) :
    split1K (linearized 1 A B c F) = split1K (A * F + B) := by
  unfold linearized
  rw [one_mul, sum_sq_eq_sq_sum, add_assoc, split1K_add, split1_sq, zero_add]

/-- The unnormalised odd coordinate lies in the precise affine progression
forced by the square part of the linear coefficient. -/
theorem odd_progression (S Q B F : K[X]) :
    split1K (S ^ 2 * Q * F + B) = S * split1K (Q * F) + split1K B := by
  have h := frob_freeze_poly_eq S (Q * F) B
  rw [← mul_assoc] at h
  rw [h, split1K_frob]

/-- After separating a fixed factor of the square part and odd constant,
the remaining odd coordinate lives in the quotient progression. -/
theorem odd_typeI_fixed_factor (g S b Q B F : K[X]) (hB : split1K B = g * b) :
    split1K ((g * S) ^ 2 * Q * F + B) = g * (S * split1K (Q * F) + b) := by
  rw [odd_progression, hB]
  ring

omit [Fintype K] [CharP K 2] in
/-- Substitution of a polynomial divisor preserves the family and gives
the exact new coefficient at each Frobenius exponent. -/
theorem typeI_substitution {d : ℕ} (Q A B M : K[X]) (c : Fin d → K[X]) (H : K[X]) :
    linearized Q A B c (M * H) =
      linearized Q (A * M) B (fun j => c j * frobIter (j : ℕ) M) H := by
  simp only [linearized, frobIter_mul, mul_assoc]

/-- A square divisor of a value must divide both Frobenius coordinates.
Unlike a prime-root test, this identity also applies to composite moduli. -/
theorem square_divisor_split (S F : K[X]) :
    S ^ 2 ∣ F ↔ S ∣ split0K F ∧ S ∣ split1K F := by
  constructor
  · rintro ⟨V, rfl⟩
    have h : S ^ 2 * V = (S * split0K V) ^ 2 + Polynomial.X * (S * split1K V) ^ 2 := by
      conv_lhs => rw [frobenius_split_exists_K V]
      ring
    rw [h, split0K_frob, split1K_frob]
    exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
  · rintro ⟨⟨U,hU⟩, ⟨V,hV⟩⟩
    refine ⟨U ^ 2 + Polynomial.X * V ^ 2, ?_⟩
    calc
      F = split0K F ^ 2 + Polynomial.X * split1K F ^ 2 := frobenius_split_exists_K F
      _ = _ := by rw [hU,hV]; ring



omit [Fintype K] in
/-- The nonlinear increment is divisible by the square of the shift
modulus. This works for every prime, including primes with nonunit linear
coefficient. -/
theorem linearized_local_linearization {d : ℕ} (Q A B M : K[X])
    (c : Fin d → K[X]) (F H : K[X]) :
    M ^ 2 ∣ linearized Q A B c (F + M * H) - linearized Q A B c F - A * (M * H) := by
  rw [linearized_translate, add_sub_cancel_left]
  have h : linearized Q A 0 c (M * H) - A * (M * H) =
      Q * ∑ j, (c j * frobIter (j : ℕ) (M * H)) ^ 2 := by
    simp [linearized]
  rw [h]
  apply dvd_mul_of_dvd_right
  apply Finset.dvd_sum
  intro j _
  exact pow_dvd_pow_of_dvd
    (dvd_mul_of_dvd_right (modulus_dvd_frobIter (j : ℕ) M H) _) 2

omit [Fintype K] in
/-- The next lifting equation retains the actual linear coefficient.
The transfer does not assume that the coefficient is a unit at `P`. -/
theorem linearized_next_lift {d j : ℕ} (hj : 0 < j) (Q A B P : K[X])
    (c : Fin d → K[X]) (F H : K[X]) :
    (P ^ (j + 1) ∣ linearized Q A B c (F + P ^ j * H)) ↔
      P ^ (j + 1) ∣ linearized Q A B c F + A * (P ^ j * H) := by
  have h := linearized_local_linearization Q A B (P ^ j) c F H
  rw [← pow_mul] at h
  have h' : P ^ (j + 1) ∣ linearized Q A B c (F + P ^ j * H) -
      (linearized Q A B c F + A * (P ^ j * H)) := by
    rw [← sub_sub]
    exact (pow_dvd_pow P (by omega)).trans h
  constructor
  · intro hd
    convert dvd_sub hd h' using 1; ring
  · intro hd
    convert dvd_add h' hd using 1; ring

omit [Fintype K] [CharP K 2] in
/-- A choice of pivot prime beyond the highest coefficient's degree
prevents loss of the leading Frobenius term in the residue field. -/
theorem pivot_not_dvd_leading (P c : K[X]) (hc : c ≠ 0)
    (hdeg : c.natDegree < P.natDegree) : ¬ P ∣ c := by
  intro hd
  exact (not_le_of_gt hdeg) (natDegree_le_of_dvd hd hc)

omit [Fintype K] [CharP K 2] in
/-- Exact square stripping after verifying that the quotient is squarefree. -/
theorem liouville_square_strip (S U : K[X]) (hS : S ≠ 0) (hU : Squarefree U) :
    lambdaK (S ^ 2 * U) = muK U := by
  have hsq : lambdaK S * lambdaK S = 1 := by
    unfold lambdaK
    rw [ite_eq_right hS, ← sq, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
  rw [pow_two, lambdaK_mul, lambdaK_mul, hsq, one_mul,
    lambdaK_eq_muK_of_squarefree hU]

/-- The product of two Frobenius decompositions gives the exact bilinear
odd coordinate; the constant term contributes its own odd coordinate. -/
theorem odd_product_add (A B F : K[X]) :
    split1K (A * F + B) =
      split0K A * split1K F + split1K A * split0K F + split1K B := by
  have h : A * F + B =
      (split0K A * split0K F + Polynomial.X * split1K A * split1K F + split0K B) ^ 2 +
      Polynomial.X * (split0K A * split1K F + split1K A * split0K F + split1K B) ^ 2 := by
    conv_lhs => rw [frobenius_split_exists_K A, frobenius_split_exists_K F, frobenius_split_exists_K B]
    simp only [CharTwo.add_sq]
    ring
  rw [h, split1K_frob]

/-- A nonzero linear slope has a nonzero even or odd coordinate. -/
theorem split_nonzero_of_nonzero {A : K[X]} (hA : A ≠ 0) :
    split0K A ≠ 0 ∨ split1K A ≠ 0 := by
  by_cases h0 : split0K A = 0
  · right
    intro h1
    apply hA
    rw [frobenius_split_exists_K A, h0, h1]
    simp
  · exact Or.inl h0

omit [Fintype K] [CharP K 2] in
/-- Cardinality of an affine fibre over arbitrary finite coordinate boxes.
If either slope is nonzero, the unconstrained coordinate determines the
other one, giving the corresponding half-dimensional bound. -/
theorem affine_coordinate_fiber_card {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → K[X]) (v : κ → K[X]) (hu : Function.Injective u)
    (hv : Function.Injective v) (a b c d : K[X]) (hab : a ≠ 0 ∨ b ≠ 0) :
    Fintype.card {p : ι × κ // a * u p.1 + b * v p.2 + c = d} ≤
      max (Fintype.card ι) (Fintype.card κ) := by
  classical
  rcases hab with ha | hb
  · let p : {p : ι × κ // a * u p.1 + b * v p.2 + c = d} → κ := fun x => x.1.2
    have hp : Function.Injective p := by
      intro x y heq
      change x.1.2 = y.1.2 at heq
      apply Subtype.ext
      apply Prod.ext _ heq
      apply hu
      apply mul_left_cancel₀ ha
      have h := x.2.trans y.2.symm
      rw [heq] at h
      exact add_right_cancel (add_right_cancel h)
    exact (Fintype.card_le_of_injective p hp).trans (le_max_right _ _)
  · let p : {p : ι × κ // a * u p.1 + b * v p.2 + c = d} → ι := fun x => x.1.1
    have hp : Function.Injective p := by
      intro x y heq
      change x.1.1 = y.1.1 at heq
      apply Subtype.ext
      apply Prod.ext heq
      apply hv
      apply mul_left_cancel₀ hb
      have h := x.2.trans y.2.symm
      rw [heq] at h
      exact add_left_cancel (add_right_cancel h)
    exact (Fintype.card_le_of_injective p hp).trans (le_max_left _ _)



noncomputable local instance monicBoxFintype (n : ℕ) : Fintype (MonicDegK K n) :=
  fintypeMonicDegK K n

noncomputable local instance degreeBoxFintype (n : ℕ) : Fintype (degreeLT K n) :=
  fintypeDegreeLTK K n

/-- For every prescribed odd coordinate (including zero), a monic input
fibre has at most `q^ceil(n/2)` elements. This bound uses the exact even
and odd coordinate boxes, not an assumed uniform distribution on the
full codomain. -/
theorem monic_odd_fiber_card {d n : ℕ} (A B D : K[X]) (c : Fin d → K[X])
    (hA : A ≠ 0) :
    Fintype.card {F : MonicDegK K n // split1K (linearized 1 A B c F.1) = D} ≤
      qK K ^ ((n + 1) / 2) := by
  classical
  have hab : split1K A ≠ 0 ∨ split0K A ≠ 0 := (split_nonzero_of_nonzero hA).symm
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · let e := frobSplitEquivEvenK (K := K) m
    let μ := e.subtypeEquiv (p := fun F => split1K (linearized 1 A B c F.1) = D)
      (q := fun p => split1K A * p.1.1 + split0K A * p.2.1 + split1K B = D)
      (fun F => by simp only [odd_linearized, odd_product_add, e]; rw [add_comm (split0K A * split1K F.1)]; rfl)
    rw [Fintype.card_congr μ]
    have h := affine_coordinate_fiber_card
      (fun p : MonicDegK K m => p.1) (fun p : degreeLT K m => p.1)
      Subtype.val_injective Subtype.val_injective (split1K A) (split0K A) (split1K B) D hab
    rw [card_monicDegK, card_degreeLTK, max_self] at h
    simpa [show (2 * m + 1) / 2 = m by omega] using h
  · let e := frobSplitEquivOddK (K := K) m
    let μ := e.subtypeEquiv (p := fun F => split1K (linearized 1 A B c F.1) = D)
      (q := fun p => split1K A * p.1.1 + split0K A * p.2.1 + split1K B = D)
      (fun F => by simp only [odd_linearized, odd_product_add, e]; rw [add_comm (split0K A * split1K F.1)]; rfl)
    rw [Fintype.card_congr μ]
    have h := affine_coordinate_fiber_card
      (fun p : degreeLT K (m + 1) => p.1) (fun p : MonicDegK K m => p.1)
      Subtype.val_injective Subtype.val_injective (split1K A) (split0K A) (split1K B) D hab
    have hq : 0 < qK K := Fintype.card_pos_iff.mpr ⟨0⟩
    rw [card_degreeLTK, card_monicDegK, max_eq_left (Nat.pow_le_pow_right hq (Nat.le_succ m))] at h
    rwa [show (2 * m + 1 + 1) / 2 = m + 1 by omega]



/-- Squares have the original polynomial as their even coordinate. -/
theorem split0_sq (F : K[X]) : split0K (F ^ 2) = F := by
  simpa using (split0K_frob (K := K) F 0)

/-- On the fixed odd-coordinate fibre, an input step `Q * U^2` has
this exact even-coordinate increment. -/
theorem even_fiber_shift {d : ℕ} (S Q B F U : K[X]) (c : Fin d → K[X]) :
    split0K (linearized 1 (S ^ 2 * Q) B c (F + Q * U ^ 2)) =
      split0K (linearized 1 (S ^ 2 * Q) B c F) +
        ((∑ j, c j * frobIter (j : ℕ) (Q * U ^ 2)) + S * Q * U) := by
  rw [linearized_translate, split0K_add]
  have h :
      linearized 1 (S ^ 2 * Q) 0 c (Q * U ^ 2) =
        ((∑ j, c j * frobIter (j : ℕ) (Q * U ^ 2)) + S * Q * U) ^ 2 := by
    simp only [linearized, one_mul, add_zero, sum_sq_eq_sq_sum, CharTwo.add_sq]
    ring
  rw [h, split0_sq]

/-- At the pivot square, the even-coordinate increment is precisely the
linear slope used by the incomplete cubic row, modulo the pivot square. -/
theorem even_fiber_pivot_shift {d : ℕ} (S Q B F U R P H : K[X]) (c : Fin d → K[X]) :
    P ^ 2 ∣ split0K (linearized 1 (S ^ 2 * Q) B c (F + Q * (U + R * P * H) ^ 2)) -
      split0K (linearized 1 (S ^ 2 * Q) B c (F + Q * U ^ 2)) - P * (S * Q * R * H) := by
  rw [show F + Q * (U + R * P * H) ^ 2 = F + Q * U ^ 2 + Q * (R * P * H) ^ 2 by
    rw [CharTwo.add_sq]; ring, even_fiber_shift, add_sub_cancel_left]
  have hs : Q * (R * P * H) ^ 2 = P ^ 2 * (Q * (R * H) ^ 2) := by ring
  have hl : S * Q * (R * P * H) = P * (S * Q * R * H) := by ring
  rw [hl, add_sub_cancel_right, hs]
  apply Finset.dvd_sum
  intro j _
  apply dvd_mul_of_dvd_right
  exact modulus_dvd_frobIter (j : ℕ) (P ^ 2) (Q * (R * H) ^ 2)


end SuperPolyChar2.Part51
