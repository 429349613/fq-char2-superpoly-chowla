import SuperPolyChar2.Part37fAffineHeadCRT
import SuperPolyChar2.Part39mLinearWitnessClosure

/-! # Möbius witnesses on the square-divisor classes for a shifted Liouville pair -/

namespace SuperPolyChar2.Part39u

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A Char2Chowla.Part27b2D
open SuperPolyChar2.Part32a SuperPolyChar2.Part32d SuperPolyChar2.Part34
open SuperPolyChar2.Part36a SuperPolyChar2.Part36b2a SuperPolyChar2.Part36b1b
open SuperPolyChar2.Part37 SuperPolyChar2.Part37b
open SuperPolyChar2.Part39a SuperPolyChar2.Part39d SuperPolyChar2.Part39j SuperPolyChar2.Part39m
open scoped Classical Topology

local notation "BinaryField" => ZMod 2
noncomputable local instance squareClassesMonics (n : ℕ) : Fintype (MonicDegK BinaryField n) := fintypeMonicDegK BinaryField n
noncomputable local instance squareClassesBox (n : ℕ) : Fintype (degreeLT BinaryField n) := fintypeDegreeLTK BinaryField n

/-- The two original primitive affine forms differ only in their slopes.
Their square-class numerators remain coprime to those original slopes. -/
theorem coprime_square_class_constant {b t d a : BinaryField[X]} (h : d^2*a = b*t+1) : IsCoprime b a := by
  exact ⟨-t, d^2, by linear_combination h⟩

theorem square_class_cross_ne_zero {b S R d u a : Fin 2 → BinaryField[X]} {D t : BinaryField[X]}
    (hfac : ∀ i, b i = S i*(R i)^2) (hD : D ≠ 0) (hS : ∀ i, S i ≠ 0)
    (hb : b 0 ≠ b 1) (hu : ∀ i, d i * u i = D)
    (ha : ∀ i, (d i)^2 * a i = b i*t+1) :
    (S 1*(R 1*u 1))^2*(S 0*a 0)+(S 0*(R 0*u 0))^2*(S 1*a 1) ≠ 0 := by
  intro hz
  have hsc (i) : (S i*(R i*u i))^2 = S i*b i*(u i)^2 := by rw [hfac]; ring
  rw [hsc,hsc] at hz
  have hzero : D^2*S 0*S 1*(b 0+b 1) = 0 := by
    calc _ = S 0*S 1*D^2 * ((b 1*(b 0*t+1)+b 0*(b 1*t+1)) - 2*b 0*b 1*t) := by ring
         _ = S 0*S 1*((d 1*u 1)^2*b 1*((d 0)^2*a 0) +
                       (d 0*u 0)^2*b 0*((d 1)^2*a 1)) := by
             rw [hu,hu,ha,ha, two_eq_zero_polyK]; ring
         _ = (d 0)^2*(d 1)^2 *
             (S 1*b 1*(u 1)^2*(S 0*a 0)+S 0*b 0*(u 0)^2*(S 1*a 1)) := by ring
         _ = 0 := by rw [hz,mul_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hD) (hS 0)) (hS 1))
    (fun e => hb (add_eq_zero_iff_eq_polyK.mp e)) hzero

private theorem affine_square_class_mu_bound {n : ℕ} (b S R u a : Fin 2 → BinaryField[X])
    (hb : ∀ i, b i = S i*(R i)^2) (hs : ∀ i, Squarefree (S i))
    (hc : ∀ i, IsCoprime (S i) (a i)) {E : ℝ}
    (hbound : |wAvg (dilCorrIntegrandK (fun i => S i*(R i*u i)) (fun i => S i*a i) n)| ≤ E) :
    |affineMuCorrK (fun i => b i*(u i)^2) a n| ≤ E := by
  let f (i : Fin 2) (x : degreeLT BinaryField n) := muK ((b i*(u i)^2)*(monicOfDegLT n x).1+a i)
  let g (i : Fin 2) (x : degreeLT BinaryField n) := muK ((S i*(R i*u i))^2*(monicOfDegLT n x).1+S i*a i)
  have h1 (i : Fin 2) (x : degreeLT BinaryField n) : f i x = muK (S i) * g i x := by
    have hb' : b i*(u i)^2 = S i*(R i*u i)^2 := by rw [hb]; ring
    exact (mobius_frob_freeze_identity_Fq hb' (hs i) (hc i) (monicOfDegLT n x).1).1
  have hh := weighted_product_le_of_class_factors (X := degreeLT BinaryField n) (fun _ => 1) f g
    (fun i => muK (S i)) E (fun _ => abs_muK_le_one _) h1
    (by simpa only [g,one_mul,wAvg,dilCorrIntegrandK] using hbound)
  simp only [one_mul,f] at hh
  have he := (monicOfDegLT (K := BinaryField) n).sum_comp (fun F =>
    ((∏ i, muK ((b i*(u i)^2)*F.1+a i) : ℤ) : ℝ))
  rw [he, card_degreeLTK, Nat.cast_pow] at hh
  simpa only [affineMuCorrK,Int.cast_sum,one_div_mul_eq_div] using hh

/-- Each compatible head is small uniformly on a fixed linear band; the
square cutoffs are fixed before taking the limit in the long degree. -/
theorem head_class_eventually_small (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ A : ℕ in atTop, ∀ B ≤ A/4000, ∀ (b d : Fin 2 → BinaryField[X]),
      (∀ i, (b i).Monic) → (∀ i, (b i).natDegree ≤ B) → b 0 ≠ b 1 →
      (∀ i, ¬ ∃ s : BinaryField[X], s.Monic ∧ J < s.natDegree ∧ s^2 ∣ b i) →
      (∀ i, (d i).Monic) → (∀ i, (d i).natDegree ≤ J) →
      |affineHeadClass b (fun _ => 1) d A| ≤ ε := by
  classical
  obtain ⟨c,hc,hpair⟩ := dilated_pair_sqrt_F2
  have he : Tendsto (fun n : ℕ => Real.exp (-c * Real.sqrt n)) atTop (𝓝 0) := by
    have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hs.const_mul_atTop hc)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hpair.and ((witnessRadius_eventually 2 (3*J)).and
    (he.eventually_lt_const hε)))
  filter_upwards [eventually_ge_atTop (N + 10000*J + 100)] with A hA
  intro B hB b d hb hbB hne hkeep hd hj
  choose S R hSm hSf hRm hfac using fun i => exists_monic_sqfree_core_mul_sq (hb i)
  have hR (i) : (R i).natDegree ≤ J := by
    by_contra! hz
    exact hkeep i ⟨R i,hRm i,hz, hfac i ▸ dvd_mul_left _ _⟩
  have hSR (i) : (S i).natDegree + (R i).natDegree ≤ B := by
    have ht := hbB i
    rw [hfac, Polynomial.natDegree_mul (hSm i).ne_zero ((hRm i).pow 2).ne_zero, (hRm i).natDegree_pow] at ht
    omega
  let D := tupleLcmK d
  have hDm : D.Monic := lcmModK_monic d
  have hD : D.natDegree ≤ 2*J := (natDegree_lcmModK_le_sum hd).trans
    ((Finset.sum_le_sum (fun i _ => hj i)).trans_eq (by simp))
  let n := A-2*D.natDegree
  have hcut : N ≤ n := by dsimp [n]; omega
  obtain ⟨hp,hr,heps⟩ := hN n hcut
  have hscale : B+2*J ≤ n/1000 := by dsimp [n]; omega
  unfold affineHeadClass
  split_ifs with hsol
  · let r := hsol.choose %ₘ D^2
    let u (i : Fin 2) := D /ₘ d i
    let t (i : Fin 2) := (b i*r+1) /ₘ (d i)^2
    have hdiv : D^2 ∣ hsol.choose-r :=
      ⟨hsol.choose /ₘ D^2, by dsimp [r]; linear_combination (Polynomial.modByMonic_add_div hsol.choose (D^2)).symm⟩
    have hfit (i : Fin 2) : (d i)^2 ∣ b i*r+1 := by
      rw [show b i*r+1 = (b i*hsol.choose+1)-b i*(hsol.choose-r) by ring]
      exact dvd_sub (hsol.choose_spec i) (dvd_mul_of_dvd_right
        (dvd_trans (pow_dvd_pow_of_dvd (dvd_lcmModK (hd i)) 2) hdiv) _)
    have hu (i : Fin 2) : d i*u i = D := by
      have e := Polynomial.modByMonic_add_div D (d i)
      rwa [(Polynomial.modByMonic_eq_zero_iff_dvd (hd i)).mpr (dvd_lcmModK (hd i)), zero_add] at e
    have ht (i : Fin 2) : (d i)^2*t i = b i*r+1 := by
      have e := Polynomial.modByMonic_add_div (b i*r+1) ((d i)^2)
      rwa [(Polynomial.modByMonic_eq_zero_iff_dvd ((hd i).pow 2)).mpr (hfit i),zero_add] at e
    have hcop (i : Fin 2) : IsCoprime (S i) (t i) := by
      have h := coprime_square_class_constant (ht i)
      rw [hfac] at h
      exact h.of_mul_left_left
    have huM (i) : (u i).Monic := Polynomial.Monic.of_mul_monic_left (hd i) ((hu i).symm ▸ hDm)
    have huD (i) : (u i).natDegree ≤ D.natDegree :=
      Polynomial.natDegree_le_of_dvd (dvd_of_mul_left_dvd (by rw [hu i])) hDm.ne_zero
    have hrD : r.natDegree ≤ 2*D.natDegree := by
      by_cases hz : r = 0
      · simp [hz]
      · have hl := Polynomial.degree_modByMonic_lt hsol.choose (hDm.pow 2)
        change r.degree < (D^2).degree at hl
        rw [Polynomial.degree_eq_natDegree hz, Polynomial.degree_eq_natDegree (hDm.pow 2).ne_zero] at hl
        have hlt : r.natDegree < (D^2).natDegree := by exact_mod_cast hl
        rw [hDm.natDegree_pow] at hlt
        omega
    change |affineMuCorrK (fun i => b i*(u i)^2) t n| ≤ ε
    apply affine_square_class_mu_bound b S R u t hfac hSf hcop
    apply le_trans _ heps.le
    apply hp (B+2*J) hscale _ _
    · exact fun i => (hSm i).mul ((hRm i).mul (huM i))
    · intro i
      have h1 := Polynomial.natDegree_mul_le (p := S i) (q := R i*u i)
      have h2 := Polynomial.natDegree_mul_le (p := R i) (q := u i)
      have := hSR i
      have := huD i
      omega
    · intro i
      have h1 := Polynomial.natDegree_mul_le (p := S i) (q := t i)
      have h2 : (t i).natDegree ≤ (b i*r+1).natDegree := by
        by_cases hz : t i = 0
        · simp [hz]
        · rw [← ht, Polynomial.natDegree_mul ((hd i).pow 2).ne_zero hz]; omega
      have h3 := Polynomial.natDegree_add_le (b i*r) (1 : BinaryField[X])
      rw [Polynomial.natDegree_one] at h3
      have := Polynomial.natDegree_mul_le (p := b i) (q := r)
      have := hSR i
      have := hbB i
      omega
    · exact square_class_cross_ne_zero hfac hDm.ne_zero (fun i => (hSm i).ne_zero) hne hu ht
    · intro π hπ F i P hi hdeg hPD
      have hπ' := mem_monicIrredFinsetK_iff.mp hπ
      have hRu := Polynomial.natDegree_mul_le (p := R i) (q := u i)
      have h1 := huD i
      have h2 := hR i
      have h3 := hr.1
      simpa only [one_mul] using not_dvd_class_slope_of_large_dil_conductor
        (h := (1:BinaryField[X])) (R := R i*u i) hπ'.1.ne_zero (hSf i)
        ((hRm i).mul (huM i)).ne_zero one_ne_zero (hcop i)
        (by rw [hπ'.2.2]; omega) (by omega) (by simp) hi hdeg F.1
        (by simpa only [one_mul,rows] using hPD)
  · simpa only [abs_zero] using hε.le

/-- Uniform off-diagonal Liouville cancellation at positive linear bandwidth
after the removal of slopes with a large square factor. The square cutoff is
arbitrary and the error constant is independent of it. -/
theorem retained_lambda_pair_F2 (J : ℕ) :
    ∀ᶠ A : ℕ in atTop, ∀ B ≤ A/4000, ∀ b : Fin 2 → BinaryField[X],
      (∀ i, (b i).Monic) → (∀ i, (b i).natDegree ≤ B) → b 0 ≠ b 1 →
      (∀ i, ¬ ∃ s : BinaryField[X], s.Monic ∧ J < s.natDegree ∧ s^2 ∣ b i) →
      |wAvg (fun a : MonicDegK BinaryField A =>
        ((∏ i, lambdaK (b i*a.1+1) : ℤ):ℝ))| ≤ 17*(1/2:ℝ)^J := by
  classical
  obtain ⟨C,hC,htr⟩ := affine_liouville_mass_transfer (K := BinaryField) 2 0 (by decide)
  let E := (1/2:ℝ)^J / C
  have hE : 0 < E := by dsimp [E]; positivity
  filter_upwards [head_class_eventually_small J hE, eventually_ge_atTop (10*J+10)] with A hhead hA
  intro B hB b hb hbB hne hkeep
  have h := htr b (fun _ => 1) E hE.le (by omega) (by omega : 2*B+2 ≤ A) hb hbB
    (fun _ => isCoprime_one_right) (fun _ => by simp) (by omega : 2*(2*J) ≤ A)
    (fun d hd => by
      simp only [pow_zero,mul_one]
      exact hhead B hB b d hb hbB hne hkeep
        (fun i => (mem_monicDegLeFinsetK.mp (Fintype.mem_piFinset.mp hd i)).1)
        (fun i => (mem_monicDegLeFinsetK.mp (Fintype.mem_piFinset.mp hd i)).2))
  have hq : (qK BinaryField : ℝ) = 2 := by
    exact_mod_cast (show qK BinaryField = 2 by decide)
  have hEC : E*C = (1/2:ℝ)^J := div_mul_cancel₀ _ hC.ne'
  have hg : (A+B+1)/2 + J ≤ A := by omega
  have hlarge : (2:ℝ)^((A+B+1)/2) / 2^A ≤ (1/2:ℝ)^J := by
    rw [one_div,inv_pow,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) hg
  have hsmall : ((2:ℝ)^J)⁻¹ = (1/2:ℝ)^J := by rw [one_div, inv_pow]
  rw [wAvg, card_monicDegK,Nat.cast_pow]
  apply h.trans
  rw [hq,hEC,Real.rpow_natCast, hsmall]
  push_cast
  rw [mul_div_assoc]
  linarith only [hlarge]

end SuperPolyChar2.Part39u
