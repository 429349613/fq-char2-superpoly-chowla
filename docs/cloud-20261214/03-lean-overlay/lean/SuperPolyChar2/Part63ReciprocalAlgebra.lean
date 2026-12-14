import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
# Reciprocal fourth moment at the half-degree corner: finite incidence certificates

Over characteristic two, clear the four inverse denominators before summing over
moduli.  The rational zero locus is bounded by divisors of a square; otherwise
the *original* modulus is supported on divisors of a nonzero polynomial.
These finite combinatorial statements do not assert a bound for exponential sums.
-/

namespace SuperPolyChar2.Part63

open Polynomial Finset
open scoped Classical

section Ring
variable {R : Type*} [CommRing R]

/-- The numerator after multiplying a sum of four reciprocals by their product. -/
def reciprocalNumerator (x y z w : R) : R :=
  (x+y)*(z*w) + (z+w)*(x*y)

/-- Clearing inverses directly modulo the original modulus.  In particular, the
frequency η need not be a unit modulo E. -/
theorem reciprocal_clear_modulus {E η x y z w X₁ X₂ X₃ X₄ : R}
    (h₁ : E ∣ x * X₁ - 1) (h₂ : E ∣ y * X₂ - 1)
    (h₃ : E ∣ z * X₃ - 1) (h₄ : E ∣ w * X₄ - 1)
    (hs : E ∣ η * (X₁ + X₂ + X₃ + X₄)) :
    E ∣ η * reciprocalNumerator x y z w := by
  have hd := dvd_add (dvd_add (dvd_add
    (dvd_mul_of_dvd_left h₁ (y*z*w)) (dvd_mul_of_dvd_left h₂ (x*z*w)))
    (dvd_mul_of_dvd_left h₃ (x*y*w))) (dvd_mul_of_dvd_left h₄ (x*y*z))
  rw [show η * reciprocalNumerator x y z w =
      η * (X₁ + X₂ + X₃ + X₄) * (x*y*z*w) -
        η * ((x*X₁-1)*(y*z*w) + (y*X₂-1)*(x*z*w) +
          (z*X₃-1)*(x*y*w) + (w*X₄-1)*(x*y*z)) by unfold reciprocalNumerator; ring]
  exact dvd_sub (dvd_mul_of_dvd_left hs _) (dvd_mul_of_dvd_right hd _)

/-- The factorization does not require a reduced fraction. -/
theorem reciprocal_factor_square {a b z w : R}
    (h : a*(z*w) + (z+w)*b = 0) : (a*z+b)*(a*w+b) = b^2 := by
  calc
    _ = b^2 + a*(a*(z*w) + (z+w)*b) := by ring
    _ = _ := by rw [h, mul_zero, add_zero]

/-- Alternative support argument when the modulus is first reduced by a gcd. -/
theorem reciprocal_restore_modulus {E η E₀ g η₀ N : R}
    (he : E = g * E₀) (hf : η = g * η₀) (hd : E₀ ∣ N) : E ∣ η * N := by
  obtain ⟨t, ht⟩ := hd
  refine ⟨η₀*t, ?_⟩
  rw [he, hf, ht]
  ring

variable [IsDomain R] [CharP R 2]

/-- On the pair diagonal, the numerator vanishes precisely on the other diagonal. -/
theorem reciprocal_diagonal_iff {x z w : R} (hx : x ≠ 0) :
    reciprocalNumerator x x z w = 0 ↔ z = w := by
  unfold reciprocalNumerator
  rw [CharTwo.add_self_eq_zero, zero_mul, zero_add, mul_eq_zero,
    ← CharTwo.sub_eq_add, sub_eq_zero]
  simp [hx]

/-- For fixed distinct x,y, the divisor (x+y)z+xy determines z and then w. -/
theorem reciprocal_square_code_injective {x y z w z' w' : R}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (h : reciprocalNumerator x y z w = 0) (h' : reciprocalNumerator x y z' w' = 0)
    (he : (x+y)*z + x*y = (x+y)*z' + x*y) : z = z' ∧ w = w' := by
  have ha : x+y ≠ 0 := by rw [← CharTwo.sub_eq_add]; exact sub_ne_zero.mpr hxy
  have hz := mul_left_cancel₀ ha (add_right_cancel he)
  subst z'
  have h₁ := reciprocal_factor_square (a := x+y) (b := x*y) (z := z) (w := w) h
  have h₂ := reciprocal_factor_square (a := x+y) (b := x*y) (z := z) (w := w') h'
  have hf : (x+y)*z + x*y ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at h₁
    exact pow_ne_zero 2 (mul_ne_zero hx hy) h₁.symm
  exact ⟨rfl, mul_left_cancel₀ ha (add_right_cancel
    (mul_left_cancel₀ hf (h₁.trans h₂.symm)))⟩

end Ring

section Polynomials
variable {K : Type*} [Field K] [Fintype K]

/-- Count all divisors, including their possible unit factors.  We use this
only for nonzero polynomials; over F₂ all such divisors are monic. -/
noncomputable def reciprocalDivisorCount (p : K[X]) : ℕ :=
  Nat.card {d : K[X] // d ∣ p}

theorem reciprocal_divisors_finite {p : K[X]} (hp : p ≠ 0) :
    Finite {d : K[X] // d ∣ p} := by
  let code : {d : K[X] // d ∣ p} → (Fin (p.natDegree+1) → K) :=
    fun t j => t.val.coeff j
  apply Finite.of_injective code
  intro x y hxy
  apply Subtype.ext
  ext j
  by_cases hj : j < p.natDegree+1
  · exact congrFun hxy ⟨j,hj⟩
  · have hj' : p.natDegree < j := by omega
    rw [coeff_eq_zero_of_natDegree_lt ((natDegree_le_of_dvd x.property hp).trans_lt hj'),
      coeff_eq_zero_of_natDegree_lt ((natDegree_le_of_dvd y.property hp).trans_lt hj')]

theorem reciprocal_nonzero_support_le (S : Finset K[X]) {η N : K[X]}
    (hη : η ≠ 0) (hN : N ≠ 0) :
    (S.filter fun E => E ∣ η*N).card ≤ reciprocalDivisorCount (η*N) := by
  let _ := reciprocal_divisors_finite (mul_ne_zero hη hN)
  let B := S.filter fun E => E ∣ η*N
  let code : B → {d : K[X] // d ∣ η*N} := fun r =>
    ⟨r.val, (mem_filter.mp r.property).2⟩
  have hi : Function.Injective code := by
    intro p q hpq
    exact Subtype.ext (congrArg (fun r : {d : K[X] // d ∣ η*N} => r.val) hpq)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, B, reciprocalDivisorCount] using
    Nat.card_le_card_of_injective code hi

variable [CharP K 2]

/-- The rational zero fibre over a fixed off-diagonal pair. -/
theorem reciprocal_zero_fibre_le (A : Finset K[X]) {x y : K[X]}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    ((A ×ˢ A).filter fun p => reciprocalNumerator x y p.1 p.2 = 0).card ≤
      reciprocalDivisorCount ((x*y)^2) := by
  let _ := reciprocal_divisors_finite (pow_ne_zero 2 (mul_ne_zero hx hy))
  let B := (A ×ˢ A).filter fun p => reciprocalNumerator x y p.1 p.2 = 0
  let code : B → {d : K[X] // d ∣ (x*y)^2} := fun p =>
    ⟨(x+y)*p.val.1 + x*y, (x+y)*p.val.2 + x*y,
      (reciprocal_factor_square (a := x+y) (b := x*y) (z := p.val.1) (w := p.val.2)
        (mem_filter.mp p.property).2).symm⟩
  have hi : Function.Injective code := by
    intro p q h
    have he := reciprocal_square_code_injective (z := p.val.1) (w := p.val.2)
      (z' := q.val.1) (w' := q.val.2) hx hy hxy
      (mem_filter.mp p.property).2 (mem_filter.mp q.property).2 (congrArg Subtype.val h)
    exact Subtype.ext (Prod.ext he.1 he.2)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, B, reciprocalDivisorCount] using
    Nat.card_le_card_of_injective code hi

omit [CharP K 2] [Fintype K] in
theorem reciprocal_numerator_natDegree_le {x y z w : K[X]} {u : ℕ}
    (hx : x.natDegree ≤ u) (hy : y.natDegree ≤ u)
    (hz : z.natDegree ≤ u) (hw : w.natDegree ≤ u) :
    (reciprocalNumerator x y z w).natDegree ≤ 3*u := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · have h1 := (natDegree_add_le x y).trans (max_le hx hy)
    have h2 : (z*w).natDegree ≤ u+u := natDegree_mul_le.trans (add_le_add hz hw)
    exact natDegree_mul_le.trans ((add_le_add h1 h2).trans (by omega))
  · have h1 := (natDegree_add_le z w).trans (max_le hz hw)
    have h2 : (x*y).natDegree ≤ u+u := natDegree_mul_le.trans (add_le_add hx hy)
    exact natDegree_mul_le.trans ((add_le_add h1 h2).trans (by omega))

/-- Number of incidences of cleared additive inverse collisions, counted
once per surviving modulus. No coprimality or squarefreeness hypotheses
on the modulus set are needed for this upper bound. -/
noncomputable def reciprocalIncidences (A S : Finset K[X]) (η : K[X]) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ A, ∑ p ∈ A ×ˢ A,
    (S.filter fun E => E ∣ η * reciprocalNumerator x y p.1 p.2).card

/-- The diagonal and nonzero-numerator contributions pay different cardinalities.
D only bounds divisor counts up to degree max(4u, deg η + 3u). -/
theorem reciprocal_incidences_le (A S : Finset K[X]) {η : K[X]} {u D : ℕ}
    (hη : η ≠ 0) (hA : ∀ x ∈ A, x ≠ 0 ∧ x.natDegree ≤ u)
    (hD : ∀ f : K[X], f ≠ 0 → f.natDegree ≤ max (4*u) (η.natDegree + 3*u) →
      reciprocalDivisorCount f ≤ D) :
    reciprocalIncidences A S η ≤ S.card * A.card^2 * (1 + D) + A.card^4 * D := by
  let N (x y : K[X]) (p : K[X] × K[X]) := reciprocalNumerator x y p.1 p.2
  let Z (x y : K[X]) := ((A ×ˢ A).filter fun p => N x y p = 0).card
  have hZ (x : K[X]) (hx : x ∈ A) (y : K[X]) (hy : y ∈ A) :
      Z x y ≤ (if x=y then A.card else 0) + D := by
    by_cases he : x = y
    · subst y
      rw [ite_eq_left rfl]
      apply le_trans _ (Nat.le_add_right A.card D)
      unfold Z
      apply card_le_card_of_injOn Prod.fst
      · intro p hp
        exact (mem_product.mp (mem_filter.mp hp).1).1
      · intro p hp q hq h
        have ep : p.1 = p.2 := (reciprocal_diagonal_iff (hA x hx).1).mp (mem_filter.mp hp).2
        have eq : q.1 = q.2 := (reciprocal_diagonal_iff (hA x hx).1).mp (mem_filter.mp hq).2
        exact Prod.ext h (ep.symm.trans (h.trans eq))
    · rw [ite_eq_right he, zero_add]
      apply (reciprocal_zero_fibre_le A (hA x hx).1 (hA y hy).1 he).trans
      apply hD _ (pow_ne_zero 2 (mul_ne_zero (hA x hx).1 (hA y hy).1))
      apply le_trans _ (le_max_left _ _)
      have hu : (x*y).natDegree ≤ u+u := natDegree_mul_le.trans
        (add_le_add (hA x hx).2 (hA y hy).2)
      exact natDegree_pow_le.trans (by omega)
  have hpoint (x : K[X]) (hx : x ∈ A) (y : K[X]) (hy : y ∈ A)
      (p : K[X] × K[X]) (hp : p ∈ A ×ˢ A) :
      (S.filter fun E => E ∣ η*N x y p).card ≤
        S.card * (if N x y p = 0 then 1 else 0) + D := by
    by_cases he : N x y p = 0
    · rw [ite_eq_left he, mul_one]
      exact (card_filter_le _ _).trans (Nat.le_add_right _ _)
    · rw [ite_eq_right he, mul_zero, zero_add]
      apply (reciprocal_nonzero_support_le S hη he).trans
      apply hD _ (mul_ne_zero hη he)
      apply le_trans _ (le_max_right _ _)
      exact natDegree_mul_le.trans (Nat.add_le_add_left
        (reciprocal_numerator_natDegree_le (hA x hx).2 (hA y hy).2
          (hA p.1 (mem_product.mp hp).1).2 (hA p.2 (mem_product.mp hp).2).2) _)
  have hpair (x : K[X]) (hx : x ∈ A) (y : K[X]) (hy : y ∈ A) :
      (∑ p ∈ A ×ˢ A, (S.filter fun E => E ∣ η*N x y p).card) ≤
        S.card * ((if x=y then A.card else 0) + D) + A.card * A.card * D := by
    apply (sum_le_sum (hpoint x hx y hy)).trans
    rw [sum_add_distrib, ← Finset.mul_sum, ← card_filter, sum_const, card_product,
      smul_eq_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hZ x hx y hy)) _
  have hrow (x : K[X]) (hx : x ∈ A) :
      (∑ y ∈ A, ∑ p ∈ A ×ˢ A, (S.filter fun E => E ∣ η*N x y p).card) ≤
        S.card * (A.card + A.card * D) + A.card * (A.card * A.card * D) := by
    apply (sum_le_sum (hpair x hx)).trans
    rw [sum_add_distrib, ← Finset.mul_sum, sum_add_distrib, sum_ite_eq, ite_eq_left hx]
    simp only [sum_const, smul_eq_mul, le_refl]
  apply (sum_le_sum hrow).trans
  rw [sum_const, smul_eq_mul]
  exact le_of_eq (by ring)

omit [CharP K 2] in
theorem reciprocal_box_finite (u : ℕ) :
    Finite {p : K[X] // p ≠ 0 ∧ p.natDegree ≤ u} := by
  let code : {p : K[X] // p ≠ 0 ∧ p.natDegree ≤ u} → (Fin (u+1) → K) :=
    fun t j => t.val.coeff j
  apply Finite.of_injective code
  intro x y hxy
  apply Subtype.ext
  ext j
  by_cases hj : j < u+1
  · exact congrFun hxy ⟨j,hj⟩
  · have hj' : u < j := by omega
    rw [coeff_eq_zero_of_natDegree_lt (x.property.2.trans_lt hj'),
      coeff_eq_zero_of_natDegree_lt (y.property.2.trans_lt hj')]

/-- A genuine finite maximum, not a postulated asymptotic divisor bound. -/
noncomputable def reciprocalDivisorMaximum (K : Type*) [Field K] [Fintype K] (u : ℕ) : ℕ :=
  let _ := reciprocal_box_finite (K := K) u
  let _ := Fintype.ofFinite {p : K[X] // p ≠ 0 ∧ p.natDegree ≤ u}
  Finset.univ.sup fun p : {p : K[X] // p ≠ 0 ∧ p.natDegree ≤ u} =>
    reciprocalDivisorCount p.val

omit [CharP K 2] in
theorem reciprocal_count_le_maximum {u : ℕ} {p : K[X]} (hp : p ≠ 0)
    (hd : p.natDegree ≤ u) : reciprocalDivisorCount p ≤ reciprocalDivisorMaximum K u := by
  unfold reciprocalDivisorMaximum
  let _ := reciprocal_box_finite (K := K) u
  let _ := Fintype.ofFinite {p : K[X] // p ≠ 0 ∧ p.natDegree ≤ u}
  let t : {r : K[X] // r ≠ 0 ∧ r.natDegree ≤ u} := ⟨p,hp,hd⟩
  exact Finset.le_sup (f := fun v => reciprocalDivisorCount v.val) (mem_univ t)

/-- Actual four-inverse collisions with a chosen residue lift. Nonunit rows are
excluded by the four congruences, not by a cancellation assumption. -/
noncomputable def reciprocalInverseEnergy (A : Finset K[X]) (E η : K[X])
    (ι : K[X] → K[X]) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ A, ((A ×ˢ A).filter fun p =>
    E ∣ x * ι x - 1 ∧ E ∣ y * ι y - 1 ∧ E ∣ p.1 * ι p.1 - 1 ∧ E ∣ p.2 * ι p.2 - 1 ∧
    E ∣ η * (ι x + ι y + ι p.1 + ι p.2)).card

omit [CharP K 2] [Fintype K] in
theorem reciprocal_energy_le_incidences (A S : Finset K[X]) (η : K[X])
    (ι : K[X] → K[X] → K[X]) :
    (∑ E ∈ S, reciprocalInverseEnergy A E η (ι E)) ≤ reciprocalIncidences A S η := by
  unfold reciprocalInverseEnergy reciprocalIncidences
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  simp only [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro p _
  apply sum_le_sum
  intro E _
  split_ifs with h h'
  · exact le_rfl
  · exact (h' (reciprocal_clear_modulus h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)).elim
  all_goals exact Nat.zero_le _

/-- Finite reciprocal-energy estimate over any family of polynomial moduli,
with the true maximum divisor function and no assumed cancellation. -/
theorem reciprocal_inverse_energy_sum_le (A S : Finset K[X]) (ι : K[X] → K[X] → K[X])
    {η : K[X]} {u : ℕ} (hη : η ≠ 0) (hA : ∀ x ∈ A, x ≠ 0 ∧ x.natDegree ≤ u) :
    let D := reciprocalDivisorMaximum K (max (4*u) (η.natDegree + 3*u))
    (∑ E ∈ S, reciprocalInverseEnergy A E η (ι E)) ≤
      S.card * A.card^2 * (1+D) + A.card^4 * D := by
  exact (reciprocal_energy_le_incidences A S η ι).trans
    (reciprocal_incidences_le A S hη hA (fun _ hf hdeg => reciprocal_count_le_maximum hf hdeg))

/-- The energy with the reduced moduli E₀ = E/gcd(E,η), still counted with
multiplicity over the original E. The only requirement is the factorization
of E and of η; this also works when E₀ has repeated factors. -/
theorem reciprocal_reduced_energy_sum_le (A S : Finset K[X]) (E₀ : K[X] → K[X])
    (ι : K[X] → K[X] → K[X]) {η : K[X]} {u : ℕ}
    (hη : η ≠ 0) (hA : ∀ x ∈ A, x ≠ 0 ∧ x.natDegree ≤ u)
    (hfac : ∀ E ∈ S, ∃ g η₀, E = g * E₀ E ∧ η = g * η₀) :
    let D := reciprocalDivisorMaximum K (max (4*u) (η.natDegree + 3*u))
    (∑ E ∈ S, reciprocalInverseEnergy A (E₀ E) 1 (ι E)) ≤
      S.card * A.card^2 * (1+D) + A.card^4 * D := by
  refine le_trans ?_ (reciprocal_incidences_le A S hη hA
    (fun _ hf hdeg => reciprocal_count_le_maximum hf hdeg))
  unfold reciprocalInverseEnergy reciprocalIncidences
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  simp only [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro p _
  apply sum_le_sum
  intro E hE
  obtain ⟨g, η₀, he, hf⟩ := hfac E hE
  split_ifs with h h'
  · exact le_rfl
  · have hd := reciprocal_clear_modulus h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    rw [one_mul] at hd
    exact (h' (reciprocal_restore_modulus he hf hd)).elim
  all_goals exact Nat.zero_le _

/-- Exact power budget at the half-degree corner. The fourth-power losses
j-v-2u and -v are both at most -3n/25, and the smaller of the two factors
injects even after removal of up to n/500+2 degrees of the modulus.
This is a degree calculation, not Hölder or additive orthogonality. -/
theorem reciprocal_corner_budget {u v j n g : ℕ} (hn : 100 ≤ n)
    (hi : 499*n ≤ 1000*(u+v)) (hi' : 1000*(u+v) ≤ 501*n)
    (hj : 499*n ≤ 1000*j) (hj' : 1000*j ≤ 501*n)
    (hu : u+v ≤ 4*u) (hv : u+v ≤ 4*v)
    (hg : 500*g ≤ n+1000) :
    25*j+3*n ≤ 25*(v+2*u) ∧ 3*n ≤ 25*v ∧ v+g < j ∧ u+g < j := by
  omega

omit [CharP K 2] [Fintype K] in
/-- Adapter to existing monic-divisor bounds over the binary field.  It only
requires that M contains all monic divisors, including 1 and the input itself. -/
theorem reciprocal_count_le_monic {p : K[X]} (hp : p ≠ 0) (M : Finset K[X])
    (hbinary : ∀ c : K, c = 0 ∨ c = 1)
    (hM : ∀ d : K[X], d.Monic → d ∣ p → d ∈ M) :
    reciprocalDivisorCount p ≤ M.card := by
  have hm (d : K[X]) (hd : d ∣ p) : d.Monic :=
    (hbinary d.leadingCoeff).resolve_left
      (leadingCoeff_ne_zero.mpr (ne_zero_of_dvd_ne_zero hp hd))
  let code : {d : K[X] // d ∣ p} → M :=
    fun t => ⟨t.val, hM t.val (hm t.val t.property) t.property⟩
  have hi : Function.Injective code := by
    intro x y h
    exact Subtype.ext (congrArg (fun t : M => t.val) h)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, reciprocalDivisorCount] using
    Nat.card_le_card_of_injective code hi

omit [CharP K 2] in
theorem reciprocal_maximum_le_of_forall {u D : ℕ}
    (hd : ∀ p : K[X], p ≠ 0 → p.natDegree ≤ u → reciprocalDivisorCount p ≤ D) :
    reciprocalDivisorMaximum K u ≤ D := by
  unfold reciprocalDivisorMaximum
  exact Finset.sup_le (fun v _ => hd v.val v.property.1 v.property.2)

omit [CharP K 2] [Fintype K] in
/-- Entrywise injectivity of inverse residue classes on the short polynomial
box, including composite moduli. -/
theorem reciprocal_short_inverse_injective {E x y a b : K[X]}
    (hx : x.natDegree < E.natDegree) (hy : y.natDegree < E.natDegree)
    (ha : E ∣ x * a - 1) (hb : E ∣ y * b - 1) (hab : E ∣ a - b) :
    x = y := by
  have hd : E ∣ x-y := by
    rw [show x-y = (x*a-1)*y - (y*b-1)*x - (a-b)*(x*y) by ring]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left ha y) (dvd_mul_of_dvd_left hb x))
      (dvd_mul_of_dvd_left hab _)
  by_contra h
  exact (not_lt_of_ge (natDegree_le_of_dvd hd (sub_ne_zero.mpr h)))
    ((natDegree_sub_le x y).trans_lt (max_lt hx hy))

end Polynomials
end SuperPolyChar2.Part63
