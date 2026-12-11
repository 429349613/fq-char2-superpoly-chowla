import SuperPolyChar2.Part54CStripFrequency
import SuperPolyChar2.Part37kGcdRankinTail
import Mathlib.Analysis.Real.Sqrt

/-! # Divisor averaging the exact two-box common-gcd amplifier -/
namespace SuperPolyChar2.Part54CStripGcd
open Finset Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A Char2Chowla.Part27b2D Char2Chowla.Part29b
open SuperPolyChar2.Part32a SuperPolyChar2.Part36b1b Part54CStripFrequency
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

noncomputable local instance (k : Type*) [Field k] [Fintype k] (n : ℕ) :
    Fintype (degreeLT k n) := fintypeDegreeLTK k n

def rows (K : Type*) [Field K] [Fintype K] (a b : ℕ) :
    Finset (degreeLT K a × degreeLT K b) := univ.erase (0,0)

def commonGcd (c k l : K[X]) : K[X] := monicGcdK k (monicGcdK l c)

theorem row_filter_eq (a b : ℕ) (s : K[X]) :
    (rows K a b).filter (fun x => s ∣ x.1.val ∧ s ∣ x.2.val) =
      commonRows a b s := by
  ext x
  simp only [rows,commonRows,multiples,mem_filter,mem_erase,mem_univ,true_and,mem_product]
  tauto

/-- Over the full normalization q^(a+b), the gcd amplifier costs at most
the number of monic divisors. This uses no independence between coordinates
and discards the all-zero pair, not the individual axes. -/
theorem common_gcd_amplifier (a b : ℕ) {c : K[X]} (hc : c.Monic) :
    (∑ x ∈ rows K a b, (qK K)^(commonGcd c x.1.val x.2.val).natDegree) ≤
      (monicDivisorsK c).card * (qK K)^(a+b) := by
  have bound (x : degreeLT K a × degreeLT K b) :
      (qK K)^(commonGcd c x.1.val x.2.val).natDegree ≤
        ∑ s ∈ monicDivisorsK c,
          if s ∣ x.1.val ∧ s ∣ x.2.val then (qK K)^s.natDegree else 0 := by
    let g₀ := monicGcdK x.2.val c
    let g := commonGcd c x.1.val x.2.val
    have hg0 : g₀.Monic := monicGcdK_monic _ _
    have hgc : g ∣ c :=
      (monicGcdK_dvd_right (Or.inr hg0.ne_zero)).trans
        (monicGcdK_dvd_right (Or.inr hc.ne_zero))
    have hg : g ∈ monicDivisorsK c := (mem_monicDivisorsK hc.ne_zero).mpr
      ⟨monicGcdK_monic _ _,hgc⟩
    have hpair : g ∣ x.1.val ∧ g ∣ x.2.val :=
      ⟨monicGcdK_dvd_left (Or.inr hg0.ne_zero),
        (monicGcdK_dvd_right (Or.inr hg0.ne_zero)).trans
          (monicGcdK_dvd_left (Or.inr hc.ne_zero))⟩
    have E := Finset.single_le_sum (s:=monicDivisorsK c)
      (f:=fun s : K[X] => if s ∣ x.1.val ∧ s ∣ x.2.val then (qK K)^s.natDegree else 0)
      (fun _ _ => Nat.zero_le _) hg
    rwa [ite_eq_left hpair] at E
  apply (sum_le_sum (fun x _ => bound x)).trans
  rw [sum_comm]
  calc
    _ ≤ ∑ s ∈ monicDivisorsK c, (qK K)^(a+b) := by
      apply sum_le_sum
      intro s hs
      rw [←sum_filter,row_filter_eq,sum_const,nsmul_eq_mul,mul_comm]
      exact card_commonRows_mul_pow_le a b ((mem_monicDivisorsK hc.ne_zero).mp hs).1
    _ = _ := by rw [sum_const,nsmul_eq_mul]; rfl

/-- Summation bridge for a supplied CRT complete-sum bound. No statement
about the Fourier transform or the phases of the coefficients is assumed. -/
theorem mean_complete_of_pointwise (a b : ℕ) {c : K[X]} (hc : c.Monic)
    (F : degreeLT K a × degreeLT K b → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hpoint : ∀ x ∈ rows K a b, |F x| ≤
      B * Real.sqrt (((qK K)^((commonGcd c x.1.val x.2.val).natDegree) : ℕ) : ℝ)) :
    (∑ x ∈ rows K a b, |F x|) / ((qK K)^(a+b):ℝ) ≤
      B * (monicDivisorsK c).card := by
  have qpos : 0 < qK K := Fintype.card_pos
  have q1 : 1 ≤ (qK K : ℝ) := by exact_mod_cast qpos
  have den : (0:ℝ) < (qK K:ℝ)^(a+b) := pow_pos (by linarith) _
  apply (div_le_iff₀ den).mpr
  calc
    _ ≤ ∑ x ∈ rows K a b, B * (((qK K)^((commonGcd c x.1.val x.2.val).natDegree) : ℕ) : ℝ) := by
      apply sum_le_sum
      intro x hx
      apply (hpoint x hx).trans
      apply mul_le_mul_of_nonneg_left _ hB
      let z : ℝ := (((qK K)^((commonGcd c x.1.val x.2.val).natDegree) : ℕ) : ℝ)
      have hz : 1 ≤ z := by
        dsimp [z]
        push_cast
        exact one_le_pow₀ q1
      change Real.sqrt z ≤ z
      have he : z ≤ z^2 := by nlinarith
      exact (Real.sqrt_le_sqrt he).trans_eq (Real.sqrt_sq (by linarith))
    _ = B * (∑ x ∈ rows K a b, (((qK K)^((commonGcd c x.1.val x.2.val).natDegree) : ℕ) : ℝ)) := by
      rw [mul_sum]
    _ ≤ B * ((monicDivisorsK c).card * (qK K:ℝ)^(a+b)) := by
      apply mul_le_mul_of_nonneg_left _ hB
      exact_mod_cast common_gcd_amplifier a b hc
    _ = _ := by ring

/-- Input hdiv states only the squarefree monic-divisor count bound.
The full Fourier identity remains a separate theorem. -/
theorem mean_complete_four_pow_of_pointwise (a b ω : ℕ) {c : K[X]} (hc : c.Monic)
    (F : degreeLT K a × degreeLT K b → ℝ) (hdiv : (monicDivisorsK c).card ≤ 2^ω)
    (hpoint : ∀ x ∈ rows K a b, |F x| ≤
      (2:ℝ)^ω * Real.sqrt ((qK K:ℝ)^c.natDegree) *
        Real.sqrt (((qK K)^((commonGcd c x.1.val x.2.val).natDegree) : ℕ) : ℝ)) :
    (∑ x ∈ rows K a b, |F x|) / ((qK K)^(a+b):ℝ) ≤
      (4:ℝ)^ω * Real.sqrt ((qK K:ℝ)^c.natDegree) := by
  let S := Real.sqrt ((qK K:ℝ)^c.natDegree)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  calc
    _ ≤ ((2:ℝ)^ω*S) * (monicDivisorsK c).card :=
      mean_complete_of_pointwise a b hc F _ (mul_nonneg (by positivity) hS) hpoint
    _ ≤ ((2:ℝ)^ω*S)*(2:ℝ)^ω := by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdiv) (mul_nonneg (by positivity) hS)
    _ = _ := by rw [show (4:ℝ)=2*2 by norm_num,mul_pow]; ring


theorem squarefree_divisor_count {c : K[X]} (hc : c.Monic) (hs : Squarefree c) :
    (monicDivisorsK c).card = 2^(irredSuppK c).card := by
  rw [card_monicDivisorsK_eq_prod hc]
  calc
    _ = ∏ P ∈ irredSuppK c, (2:ℕ) := by
      apply prod_congr rfl
      intro P hP
      have hPm := monic_of_mem_irredSuppK hP
      have hPr := prime_of_mem_irredSuppK hP
      have hd := ((mem_irredSuppK_iff hc.ne_zero).mp hP).2.2
      have hp := (dvd_iff_multK_pos hPm hPr hc.ne_zero).mp hd
      have hle : multK c P ≤ 1 := by
        by_contra H
        have H' : 2 ≤ multK c P := by omega
        exact hPr.not_isUnit (hs P (by
          simpa [pow_two] using (pow_dvd_iff_multK_le hPm hPr hc.ne_zero 2).mpr H'))
      omega
    _ = _ := Finset.prod_const _

theorem mean_complete_squarefree (a b : ℕ) {c : K[X]} (hc : c.Monic) (hs : Squarefree c)
    (F : degreeLT K a × degreeLT K b → ℝ)
    (hpoint : ∀ x ∈ rows K a b, |F x| ≤
      (2:ℝ)^(irredSuppK c).card * Real.sqrt ((qK K:ℝ)^c.natDegree) *
        Real.sqrt (((qK K)^((commonGcd c x.1.val x.2.val).natDegree) : ℕ) : ℝ)) :
    (∑ x ∈ rows K a b, |F x|) / ((qK K)^(a+b):ℝ) ≤
      (4:ℝ)^(irredSuppK c).card * Real.sqrt ((qK K:ℝ)^c.natDegree) :=
  mean_complete_four_pow_of_pointwise a b _ hc F (squarefree_divisor_count hc hs).le hpoint

end
end SuperPolyChar2.Part54CStripGcd
#print axioms SuperPolyChar2.Part54CStripGcd.common_gcd_amplifier

#print axioms SuperPolyChar2.Part54CStripGcd.mean_complete_four_pow_of_pointwise

#print axioms SuperPolyChar2.Part54CStripGcd.mean_complete_squarefree
