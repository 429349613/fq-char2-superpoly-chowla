import SuperPolyChar2.Part39mLinearWitnessClosure
import SuperPolyChar2.Part39pFixedShiftClasses

/-! # The fixed-shift two-row estimate on residue classes modulo the shift squared -/

namespace SuperPolyChar2.Part39s

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b1A Char2Chowla.Part27b2A Char2Chowla.Part27b2D
open SuperPolyChar2.Part32a SuperPolyChar2.Part32d SuperPolyChar2.Part37b SuperPolyChar2.Part39a
open SuperPolyChar2.Part39d SuperPolyChar2.Part39j SuperPolyChar2.Part39m
open SuperPolyChar2.Part39p
open scoped Classical Topology

noncomputable local instance part39sAffinePairInst1 (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (degreeLT F n) := fintypeDegreeLTK F n

set_option maxHeartbeats 800000 in
/-- On every residue class modulo the square of a fixed nonzero shift, two
distinct retained slopes have stretched-exponential Möbius cancellation.
Here `n` is the degree of the free variable after the residue-class substitution. -/
theorem fixed_shift_pair_class_sqrt_F2 (h : (ZMod 2)[X]) (hh0 : h ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, B + h.natDegree ≤ n / 1000 →
      ∀ (t : (ZMod 2)[X]), t.natDegree ≤ 2*h.natDegree →
      ∀ b g e H S R : Fin 2 → (ZMod 2)[X],
        (∀ i, b i = g i*e i) → (∀ i, h = g i*H i) → (∀ i, e i = S i*(R i)^2) →
        (∀ i, (b i).Monic) → (∀ i, (b i).natDegree ≤ B) → b 0 ≠ b 1 →
        (∀ i, (S i).Monic) → (∀ i, Squarefree (S i)) → (∀ i, (R i).Monic) →
        (∀ i, (R i).natDegree ≤ 4 * witnessRadius 2 n) → (∀ i, IsCoprime (e i) (H i)) →
        |wAvg (fun x : degreeLT (ZMod 2) n =>
          ((∏ i, muK (b i * (h^2*(monicOfDegLT n x).1+t) + h) : ℤ) : ℝ))| ≤
          Real.exp (-c * Real.sqrt n) := by
  classical
  obtain ⟨c,hc,hpair⟩ := dilated_pair_sqrt_F2
  refine ⟨c,hc,?_⟩
  filter_upwards [hpair, witnessRadius_eventually 2 h.natDegree] with n hn hr
  intro B hB t ht b g e H S R hbe hh he hbM hbdeg hbne hSm hS hRm hR hcop
  let C := fun i => h*S i*R i
  let a := fun i => S i*(e i*t+H i)
  have hhm : h.Monic := by
    exact (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ (Polynomial.leadingCoeff_ne_zero.mpr hh0)
  have hedeg (i : Fin 2) : (e i).natDegree ≤ B := (Polynomial.natDegree_le_of_dvd
    (show e i ∣ b i from ⟨g i, by rw [hbe i,mul_comm]⟩) (hbM i).ne_zero).trans (hbdeg i)
  have hsd (i : Fin 2) : (S i).natDegree + 2*(R i).natDegree ≤ B := by
    have he' := hedeg i
    rwa [he i,Polynomial.natDegree_mul (hSm i).ne_zero (pow_ne_zero _ (hRm i).ne_zero),
      Polynomial.natDegree_pow] at he'
  have hHd (i : Fin 2) : (H i).natDegree ≤ h.natDegree :=
    Polynomial.natDegree_le_of_dvd (show H i ∣ h from ⟨g i, by rw [hh i,mul_comm]⟩) hh0
  have hCdeg (i : Fin 2) : (C i).natDegree ≤ B+h.natDegree := by
    dsimp [C]
    rw [Polynomial.natDegree_mul (hhm.mul (hSm i)).ne_zero (hRm i).ne_zero,
      Polynomial.natDegree_mul hh0 (hSm i).ne_zero]; have := hsd i; omega
  have hadeg (i : Fin 2) : (a i).natDegree ≤ 2*(B+h.natDegree) := by
    apply Polynomial.natDegree_mul_le.trans
    have hob := Polynomial.natDegree_add_le (e i*t) (H i)
    have hp := Polynomial.natDegree_mul_le (p := e i) (q := t)
    have := hedeg i; have := hsd i; have := hHd i; omega
  have hV : C 1^2 * a 0 + C 0^2 * a 1 ≠ 0 := by
    intro hz
    have hcross := fixed_shift_cross_identity t (hbe 0) (hbe 1) (hh 0) (hh 1) (he 0) (he 1)
    change _ * (C 1^2 * a 0 + C 0^2 * a 1) = _ at hcross
    rw [hz,mul_zero] at hcross
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hh0) (hSm 0).ne_zero)
      (hSm 1).ne_zero) (fun heq => hbne (add_eq_zero_iff_eq_polyK.mp heq))) hcross.symm
  have hlocal := hn (B+h.natDegree) hB C a (fun i => (hhm.mul (hSm i)).mul (hRm i)) hCdeg hadeg hV
  have hdil : |wAvg (Part34.dilCorrIntegrandK C a n)| ≤ Real.exp (-c*Real.sqrt n) := by
    apply hlocal
    intro π hp F i P hPi hPd hPD
    have hπ := mem_monicIrredFinsetK_iff.mp hp
    have hSu : IsCoprime (S i) (e i*t+H i) := by
      have hz : IsCoprime (e i) (e i*t+H i) := by
        convert (hcop i).add_mul_right_right t using 1; ring
      rw [he i] at hz
      simpa only [← he i] using hz.of_mul_left_left
    exact not_dvd_class_slope_of_large_dil_conductor hπ.1.ne_zero (hS i) (hRm i).ne_zero
      hh0 hSu (by rw [hπ.2.2]; omega) (hR i) (by have := hr.1; omega) hPi hPd F.1 hPD
  simpa only [wAvg, one_mul] using weighted_mobius_on_fixed_shift_class_le
    (fun x : degreeLT (ZMod 2) n => (monicOfDegLT n x).1) (fun _ => 1)
    h t b g e H S R hbe hh he hS hcop
    (by simpa only [one_mul,wAvg,Part34.dilCorrIntegrandK,C,a] using hdil)

noncomputable local instance part39sAffinePairInst2 (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n

/-- Averaging all residue classes preserves the bound on the original monic
polynomials of degree `n+deg(h²)`. The square-divisor cutoff applies to
the original coefficients. -/
theorem fixed_shift_retained_pair_F2 (h : (ZMod 2)[X]) (hh0 : h ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, B+h.natDegree ≤ n/1000 →
      ∀ b : Fin 2 → (ZMod 2)[X], (∀ i, (b i).Monic) → (∀ i, (b i).natDegree ≤ B) → b 0 ≠ b 1 →
      (∀ i, ¬ ∃ z : (ZMod 2)[X], z.Monic ∧ 4*witnessRadius 2 n < z.natDegree ∧ z^2 ∣ b i) →
      |wAvg (fun F : MonicDegK (ZMod 2) (n+(h^2).natDegree) =>
        ((∏ i, muK (b i * F.1 + h) : ℤ) : ℝ))| ≤ Real.exp (-c*Real.sqrt n) := by
  classical
  obtain ⟨c,hc,hclass⟩ := fixed_shift_pair_class_sqrt_F2 h hh0
  refine ⟨c,hc,?_⟩
  filter_upwards [hclass] with n hn
  intro B hB b hb hbdeg hbne hkeep
  choose g e H S R _ _ hbe hh hcop hSm hSf hRm he hR using
    fun i => fixed_shift_class_factors (b := b i) (h := h) (hb i) (4*witnessRadius 2 n) (hkeep i)
  have hhm : h.Monic :=
    (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ (Polynomial.leadingCoeff_ne_zero.mpr hh0)
  let f := fun F : (ZMod 2)[X] => ((∏ i, muK (b i*F+h) : ℤ) : ℝ)
  change |wAvg (fun F : MonicDegK (ZMod 2) (n+(h^2).natDegree) => f F.1)| ≤ _
  rw [monic_mean_by_classes (hhm.pow 2) n f]
  have hp (t : degreeLT (ZMod 2) (h^2).natDegree) :
      |wAvg (fun G : MonicDegK (ZMod 2) n => f (h^2*G.1+t.1))| ≤ Real.exp (-c*Real.sqrt n) := by
    have ht : t.1.natDegree ≤ 2*h.natDegree := by
      by_cases h0 : t.1 = 0
      · simp [h0]
      · have hlt := natDegree_lt_of_mem_degreeLTK t.2 h0
        exact hlt.le.trans_eq (hhm.natDegree_pow 2)
    have h' := hn B hB t.1 ht b g e H S R hbe hh he hb hbdeg hbne hSm hSf hRm hR hcop
    have hsum := (monicOfDegLT (K := ZMod 2) n).sum_comp
      (fun G : MonicDegK (ZMod 2) n => f (h^2*G.1+t.1))
    have heq : Fintype.card (degreeLT (ZMod 2) n) = Fintype.card (MonicDegK (ZMod 2) n) :=
      Fintype.card_congr (monicOfDegLT (K := ZMod 2) n)
    unfold wAvg at h' ⊢
    rw [← hsum, ← heq]
    exact h'
  have hz : 0 < (Fintype.card (degreeLT (ZMod 2) (h^2).natDegree) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [wAvg,abs_div,abs_of_pos hz,div_le_iff₀ hz]
  calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ Finset.univ
       _ ≤ ∑ _t : degreeLT (ZMod 2) (h^2).natDegree, Real.exp (-c*Real.sqrt n) :=
         Finset.sum_le_sum fun t _ => hp t
       _ = _ := by simp [nsmul_eq_mul,mul_comm]

end SuperPolyChar2.Part39s
