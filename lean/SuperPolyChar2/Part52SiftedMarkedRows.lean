import SuperPolyChar2.Part52MovingResidue
import SuperPolyChar2.Part52SieveDivision

/-!
# A uniform Type I bound for marked rows with a sieve divisor

The marked degree and both fixed moduli enter the unchanged v0.7.0
fixed modulus cap. Only the residue changes with the large prime.
-/

namespace SuperPolyChar2.Part52SiftedMarkedRows

open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part47a Part48b Part48h Part52SieveDivision
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The given fixed sieve divisor is removed before applying the averaged
Type I bound. Both weights are controlled with the same degree budget. -/
theorem marked_divisor_bound :
    ∀ᶠ N : ℕ in atTop, ∀ {D l : ℕ} {c g m h : K[X]},
      c.Monic → g.Monic → m.Monic →
      IsCoprime c (g*m) → IsCoprime h m →
      (g*m).natDegree + c.natDegree ≤ l → l < D → 2*(D+l) ≤ N →
      (∀ P ∈ monicIrredFinsetK K D, IsCoprime P (g*m) ∧ IsCoprime h P) →
      ∀ f : K[X] → ℤ, (f = muK ∨ f = lambdaK) →
        (∑ P ∈ monicIrredFinsetK K D,
          |(progressionSum (c.natDegree + N) (P*m) h
            (fun F => if c ∣ F then if IsCoprime g F then f F else 0 else 0) : ℝ)|) ≤
          fixedModulusCap (qK K) N D l := by
  classical
  filter_upwards [Part52MovingResidue.combined_prime_bound (K := K)] with N bound
  intro D l c g m h cm gm mm cop hh deg ld fit hp f hf
  have cP (P) (hP : P ∈ monicIrredFinsetK K D) : IsCoprime P c := by
    obtain ⟨_, hi, hdeg⟩ := mem_monicIrredFinsetK_iff.mp hP
    exact hi.coprime_iff_not_dvd.mpr fun hdiv => by
      have := natDegree_le_of_dvd hdiv cm.ne_zero
      omega
  have cmP (P) (hP : P ∈ monicIrredFinsetK K D) : IsCoprime c (P*m) :=
    (cP P hP).symm.mul_right cop.of_mul_right_right
  have A (P) (hP : P ∈ monicIrredFinsetK K D) :
      ∃ r, (P*m ∣ c*r-h) ∧ IsCoprime r (P*m) := by
    obtain ⟨a, ha, hu, _⟩ := inverse_residue (h := h) (cmP P hP)
    exact ⟨a, ha, hu (((hp P hP).2).mul_right hh)⟩
  choose a ac au using A
  let r (P : K[X]) : K[X] := if hP : P ∈ monicIrredFinsetK K D then a P hP else 0
  have ar (P) (hP : P ∈ monicIrredFinsetK K D) : P*m ∣ c*r P-h := by
    simpa only [r, dite_eq_left hP] using ac P hP
  have ur (P) (hP : P ∈ monicIrredFinsetK K D) : IsCoprime (r P) (P*m) := by
    simpa only [r, dite_eq_left hP] using au P hP
  have cg : IsCoprime g c := cop.of_mul_right_left.symm
  have dgm : (g*m).natDegree ≤ l := by omega
  have dgcm : ((g*c)*m).natDegree ≤ l := by
    rw [mul_right_comm, (gm.mul mm).natDegree_mul cm]
    exact deg
  have rm : ∀ P ∈ monicIrredFinsetK K D, IsCoprime (r P) m :=
    fun P hP => (ur P hP).of_mul_right_right
  rcases hf with rfl | rfl
  · apply (sum_le_sum (fun P hP => ?_)).trans (bound r mm (gm.mul cm) dgcm ld
      (by omega) rm (fun P hP => ⟨by
        rw [mul_right_comm]
        exact (hp P hP).1.mul_right (cP P hP), (ur P hP).of_mul_right_left⟩)
      muK (Or.inl rfl))
    rw [mobius_divisor cm (cmP P hP) (ar P hP) g cg, Int.cast_mul, abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    exact_mod_cast abs_muK_le_one c
  · apply (sum_le_sum (fun P hP => ?_)).trans (bound r mm gm dgm ld
      (by omega) rm (fun P hP => ⟨(hp P hP).1, (ur P hP).of_mul_right_left⟩)
      lambdaK (Or.inr rfl))
    rw [liouville_divisor cm (cmP P hP) (ar P hP) g cg, Int.cast_mul, abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    exact_mod_cast Part34.abs_lamK_le_one c

end SuperPolyChar2.Part52SiftedMarkedRows

#print axioms SuperPolyChar2.Part52SiftedMarkedRows.marked_divisor_bound
