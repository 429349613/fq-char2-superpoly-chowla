import SuperPolyChar2.Part42k2aMarkedFubini
import SuperPolyChar2.Part42jPrimeWitnessMoments

/-! # The fixed-axis signed double-marked moment -/

namespace SuperPolyChar2.Part42k

open Polynomial Finset Char2Chowla.Part27a1
open SuperPolyChar2.Part32a SuperPolyChar2.Part32d SuperPolyChar2.Part39a SuperPolyChar2.Part42j
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance primeMeanBox (m : ℕ) : Fintype (degreeLT K m) := fintypeDegreeLTK K m
noncomputable local instance primeMeanMonic (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

open SuperPolyChar2.Part42i

private theorem witness_nonneg (t : ℕ) (π b h a : F[X]) : 0≤primeWitness t π b h a := by
  unfold primeWitness
  apply Finset.sum_nonneg
  intro i _
  split <;> norm_num

private theorem exists_witness_of_ne_zero {t : ℕ} {π b h a : F[X]}
    (H : primeWitness t π b h a ≠ 0) :
    ∃ p ∈ monicIrredFinsetK F t, p ∣ b*a+axisD π (b*h) := by
  classical
  by_contra! hn
  apply H
  unfold primeWitness
  apply Finset.sum_eq_zero
  intro p _
  exact ite_eq_right (hn p.1 p.2)

set_option maxHeartbeats 400000 in
/-- Signed double-witness moment on the actual monic space, with the prime-hit
counts used by the two-dimensional sieve and the true Möbius phase. -/
theorem signed_primeWitness_pair {n m J : ℕ} (π : F[X]) (hi : Irreducible π)
    (hn : π.natDegree+2*m≤n+1) (X : RetainedInput F) (t : Fin 2 → ℕ)
    (Bad : MonicDegK F n → Prop) [DecidablePred Bad]
    (hcert : ∀ a : MonicDegK F n, ¬Bad a →
      ∀ p : Fin 2 → F[X], (∀ i, p i ∈ monicIrredFinsetK F (t i)) →
          (∀ i, p i ∣ X.b i*axisD π a.1+axisD π (X.b i*X.h i)) →
          Nonempty (AxisCertificate m J π a.1 X p)) :
    let Y (a : F[X]) := ∏ i, primeWitness (t i) π (X.b i) (X.h i) (axisD π a)
    |@wAvg (MonicDegK F n) (fintypeMonicDegK F n) (fun a => Y a.1 * ∏ i, (muK (X.b i*a.1+X.h i):ℝ))| ≤
      (5122*(qK F:ℝ)^(-(J:ℤ)))^((2048:ℝ)⁻¹) * @wAvg (MonicDegK F n) (fintypeMonicDegK F n) (fun a => Y a.1) +
        @wAvg (MonicDegK F n) (fintypeMonicDegK F n) (fun a => if Bad a then Y a.1 else 0) := by
  classical
  intro Y
  let f (a : F[X]) := ∏ i : Fin 2, (muK (X.b i*a+X.h i):ℝ)
  have hy0 (a : F[X]) : 0≤Y a := Finset.prod_nonneg (fun i _ => witness_nonneg (t i) π (X.b i) (X.h i) (axisD π a))
  have hfix (a u : F[X]) : Y (a+π*u^2) = Y a := by simp only [Y,axisD_add_pi_mul_sq]
  have hf (a : F[X]) : |f a|≤1 := by
    dsimp only [f]; rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => by exact_mod_cast abs_muK_le_one (X.b i*a+X.h i))
  let ε := (5122*(qK F:ℝ)^(-(J:ℤ)))^((2048:ℝ)⁻¹)
  have hε : 0≤ε := Real.rpow_nonneg (mul_nonneg (by norm_num) (zpow_nonneg (Nat.cast_nonneg _) _)) _
  have hlocal (a : MonicDegK F n) (ha : ¬Bad a) (hy : 0<Y a.1) :
      |@wAvg (degreeLT F m) (fintypeDegreeLTK F m) (fun u => f (a.1+π*u.1^2))|≤ ε := by
    have hex (i : Fin 2) : ∃ p ∈ monicIrredFinsetK F (t i), p ∣ X.b i*axisD π a.1 + axisD π (X.b i*X.h i) := by
      apply exists_witness_of_ne_zero
      intro hz
      have he : Y a.1=0 := Finset.prod_eq_zero (s:=univ) (f:=fun j => primeWitness (t j) π (X.b j) (X.h j) (axisD π a.1))
        (Finset.mem_univ i) hz
      exact hy.ne' he
    choose p hp hd using hex
    obtain ⟨C⟩ := hcert a ha p hp hd
    exact C.mean_le hi
  exact marked_fubini (K:=F) (n:=n) (m:=m) π hn Y f hy0 hfix hf Bad hε hlocal

end SuperPolyChar2.Part42k
