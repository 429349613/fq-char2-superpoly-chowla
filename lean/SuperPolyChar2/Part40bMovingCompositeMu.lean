import SuperPolyChar2.Part39wMovingLiouvilleClasses
import SuperPolyChar2.Part39pFixedShiftClasses

/-! # Retained composite slopes against a target one degree above the product -/

namespace SuperPolyChar2.Part40b

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A Char2Chowla.Part27b2D Char2Chowla.Part29b
open SuperPolyChar2.Part32a SuperPolyChar2.Part32c SuperPolyChar2.Part32d
open SuperPolyChar2.Part34 SuperPolyChar2.Part36b2a SuperPolyChar2.Part37b SuperPolyChar2.Part37h
open SuperPolyChar2.Part39a SuperPolyChar2.Part39d SuperPolyChar2.Part39j
open SuperPolyChar2.Part39p SuperPolyChar2.Part39u SuperPolyChar2.Part39w
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (degreeLT L n) := fintypeDegreeLTK L n
noncomputable local instance (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (MonicDegK L n) := fintypeMonicDegK L n

omit [Fintype K] in
private theorem cross_on_multiple {b g e H S R : Fin 2 → K[X]} {N W : K[X]} (t : K[X])
    (hW : W ≠ 0) (hn : N ≠ 0) (hs : ∀ i, S i ≠ 0) (hneq : b 0 ≠ b 1)
    (hb : ∀ i, b i=g i*e i) (hN : ∀ i, N=g i*H i) (he : ∀ i, e i=S i*(R i)^2) :
    (W*S 1*R 1)^2*(S 0*(e 0*t+H 0)) + (W*S 0*R 0)^2*(S 1*(e 1*t+H 1)) ≠ 0 := by
  intro hz
  have hh (i) : (W*S i*R i)^2 = W^2*S i*e i := by rw [he]; ring
  rw [hh,hh] at hz
  have h0 : W^2*S 0*S 1*N*(b 0+b 1)=0 := by
    calc _ = W^2*S 0*S 1*((g 0*H 0)*(g 1*e 1)+(g 1*H 1)*(g 0*e 0)) := by
              rw [← hN, ← hN, ← hb, ← hb]; ring
      _ = g 0*g 1*(W^2*S 1*e 1*(S 0*(e 0*t+H 0)) + W^2*S 0*e 0*(S 1*(e 1*t+H 1))) := by
            linear_combination -(W^2*S 0*S 1*g 0*g 1*e 0*e 1*t) * (two_eq_zero_polyK (K:=K))
      _ = 0 := by rw [hz,mul_zero]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hW) (hs 0)) (hs 1)) hn)
    (fun hh => hneq (add_eq_zero_iff_eq_polyK.mp hh))) h0

private theorem mean_of_classes_le {D : K[X]} (hm : D.Monic) {A n : ℕ} (hA : n+D.natDegree=A)
    (f : K[X] → ℝ) (E : ℝ) (hc : ∀ t : degreeLT K D.natDegree,
      |wAvg (fun x : degreeLT K n => f (D*(monicOfDegLT n x).1+t.1))| ≤ E) :
    |wAvg (fun F : MonicDegK K A => f F.1)| ≤ E := by
  subst A
  rw [monic_mean_by_classes hm n f]
  have hh (t : degreeLT K D.natDegree) : |wAvg (fun F : MonicDegK K n => f (D*F.1+t.1))| ≤ E := by
    have he := (monicOfDegLT (K:=K) n).sum_comp (fun F => f (D*F.1+t.1))
    have hcard := Fintype.card_congr (monicOfDegLT (K:=K) n)
    simpa only [wAvg,he,hcard] using hc t
  have hpos : (0:ℝ) < Fintype.card (degreeLT K D.natDegree) := by exact_mod_cast Fintype.card_pos
  rw [wAvg,abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
  calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ univ
    _ ≤ ∑ _t : degreeLT K D.natDegree, E := Finset.sum_le_sum (fun t _ => hh t)
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

/-- The two primitive affine rows, including all Möbius coprimality indicators,
after splitting into classes modulo the square of the product of the gcds. -/
theorem moving_composite_mu_retained :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ A : ℕ in atTop, ∀ B≤A/(40000*(effectiveRows K 2+1)),
      ∀ N : MonicDegK K (A+B+1), ∀ b : Fin 2 → K[X], (∀ i,(b i).Monic) →
      (∀ i,(b i).natDegree=B) → b 0 ≠ b 1 →
      (∀ i,(monicGcdK (b i) N.1).natDegree ≤ classCut K A) →
      (∀ i, ¬ ∃ z : K[X], z.Monic ∧ classCut K A < z.natDegree ∧ z^2 ∣ b i) →
      |(∑ F : MonicDegK K A, ((∏ i, muK (b i*F.1+N.1) : ℤ):ℝ))/(qK K:ℝ)^A| ≤
        Real.exp (-c*Real.sqrt A) := by
  classical
  let s := effectiveRows K 2
  obtain ⟨z,hz,hpair⟩ := moving_dilated_pair_sqrt (K:=K)
  obtain ⟨T,hT⟩ := eventually_atTop.1 hpair
  refine ⟨z/2,by positivity,?_⟩
  filter_upwards [cut_bounds (K:=K), eventually_ge_atTop (2*T+4)] with A hcut hAl
  intro B hB N b hbm hbd hne hgc hkeep
  let J := classCut K A
  let g := fun i => monicGcdK (b i) N.1
  let e := fun i => b i /ₘ g i
  let H := fun i => N.1 /ₘ g i
  have fac (i) : (g i).Monic ∧ (e i).Monic ∧ b i=g i*e i ∧ N.1=g i*H i ∧ IsCoprime (e i) (H i) :=
    coprime_quotient_by_monicGcdK (hbm i)
  have hgm i := (fac i).1
  have hem i := (fac i).2.1
  have hbe i := (fac i).2.2.1
  have hNH i := (fac i).2.2.2.1
  have hcop i := (fac i).2.2.2.2
  have hHm (i) : (H i).Monic := Polynomial.Monic.of_mul_monic_left (hgm i) (hNH i ▸ N.2.1)
  choose S R hSm hSf hRm hSR using fun i => exists_monic_sqfree_core_mul_sq (hem i)
  have hR (i) : (R i).natDegree≤J := by
    by_contra! hgt
    apply hkeep i ⟨R i,hRm i,hgt,?_⟩
    rw [hbe i,hSR i]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have heg (i) : (g i).natDegree + (e i).natDegree = B := by
    rw [← hbd i, hbe i, Polynomial.natDegree_mul (hgm i).ne_zero (hem i).ne_zero]
  have hRH (i) : (g i).natDegree + (H i).natDegree=A+B+1 := by
    rw [← N.2.2, hNH i,Polynomial.natDegree_mul (hgm i).ne_zero (hHm i).ne_zero]
  have hes (i) : (e i).natDegree = (S i).natDegree + 2*(R i).natDegree := by
    rw [hSR i,Polynomial.natDegree_mul (hSm i).ne_zero ((hRm i).pow 2).ne_zero,(hRm i).natDegree_pow]
  let W := g 0*g 1
  have hWm : W.Monic := (hgm 0).mul (hgm 1)
  have hWd : W.natDegree≤2*J := by
    change (g 0*g 1).natDegree ≤ 2*J
    rw [Polynomial.natDegree_mul (hgm 0).ne_zero (hgm 1).ne_zero]
    have hg₀ : (g 0).natDegree≤J := hgc 0
    have hg₁ : (g 1).natDegree≤J := hgc 1
    omega
  have hgW (i : Fin 2) : g i ∣ W := by fin_cases i <;> dsimp [W] <;> first | apply dvd_mul_right | apply dvd_mul_left
  let n := A-2*W.natDegree
  have cut := hcut.2.2 B W.natDegree hB hWd
  change A/2 ≤ n ∧ B+2*J ≤ n/(10000*(s+1)) ∧ 2*J≤4*witnessRadius s n at cut
  have hAn : n+2*W.natDegree=A := by have hh := cut.1; dsimp only [n] at hh ⊢; omega
  have hp := hT n (by omega)
  have hroot : Real.sqrt A ≤ 2*Real.sqrt n := by
    have h := Real.sqrt_le_sqrt (by exact_mod_cast (show A ≤ 4*n by omega) : (A:ℝ) ≤ 4*(n:ℝ))
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4)] at h
    norm_num at h; exact h
  let f := fun F : K[X] => ((∏ i,muK (b i*F+N.1):ℤ):ℝ)
  have hbound : |wAvg (fun G : MonicDegK K A => f G.1)| ≤ Real.exp (-z*Real.sqrt n) := by
    apply mean_of_classes_le (hWm.pow 2) (n:=n) (by rwa [hWm.natDegree_pow]) f
    intro t
    have ht : t.1.natDegree ≤ 2*W.natDegree := by
      by_cases ht : t.1=0
      · simp [ht]
      · exact (natDegree_lt_of_mem_degreeLTK t.2 ht).le.trans_eq (hWm.natDegree_pow 2)
    let C := fun i => W*S i*R i
    let a := fun i => S i*(e i*t.1+H i)
    have hCm (i) : (C i).Monic := (hWm.mul (hSm i)).mul (hRm i)
    have hCd (i) : (C i).natDegree=W.natDegree+(S i).natDegree+(R i).natDegree := by
      dsimp only [C]; rw [Polynomial.natDegree_mul (hWm.mul (hSm i)).ne_zero (hRm i).ne_zero,
        Polynomial.natDegree_mul hWm.ne_zero (hSm i).ne_zero]
    have hdom (i) : (e i*t.1+H i).Monic ∧ (e i*t.1+H i).natDegree = (H i).natDegree := by
      rw [add_comm]
      apply monic_add_shift_of_lt (hHm i) rfl
      refine Polynomial.natDegree_mul_le.trans_lt ?_
      have := hRH i; have := heg i
      omega
    have hshape (i) : (a i).natDegree=n+2*(C i).natDegree+1 := by
      dsimp only [a]; rw [Polynomial.natDegree_mul (hSm i).ne_zero (hdom i).1.ne_zero,(hdom i).2,hCd i]
      have := hes i; have := heg i; have := hRH i; omega
    have hdil : |wAvg (dilCorrIntegrandK C a n)| ≤ Real.exp (-z*Real.sqrt n) := by
      refine hp (B+2*J) cut.2.1 C a hCm ?_ (fun i => (hSm i).mul (hdom i).1) hshape ?_ ?_
      · intro i; rw [hCd i]; have := hes i; have := heg i; omega
      · exact cross_on_multiple t.1 hWm.ne_zero N.2.1.ne_zero (fun i => (hSm i).ne_zero) hne hbe hNH hSR
      · intro π hπ F i P hPi hdeg hPD
        have hπ' := mem_monicIrredFinsetK_iff.mp hπ
        have hSoff : IsCoprime (S i) (e i*t.1+H i) := by
          have hEoff : IsCoprime (e i) (e i*t.1+H i) := by
            convert (hcop i).add_mul_right_right t.1 using 1; ring
          rw [hSR i] at hEoff
          simpa only [← hSR i] using hEoff.of_mul_left_left
        apply not_dvd_class_slope_of_large_dil_conductor hπ'.1.ne_zero (hSf i) (hRm i).ne_zero
          hWm.ne_zero hSoff _ _ _ hPi hdeg F.1 hPD
        · rw [hπ'.2.2]; change witnessRadius s n-1 ≤ 4*witnessRadius s n; omega
        · change (R i).natDegree ≤ 4*witnessRadius s n
          have := cut.2.2; have := hR i; omega
        · exact hWd.trans cut.2.2
    let X := degreeLT K n
    have hcopy := weighted_product_le_of_class_factors (X:=X) (fun _ => 1)
      (fun i x => muK (b i*(W^2*(monicOfDegLT n x).1+t.1)+N.1))
      (fun i x => muK ((C i)^2*(monicOfDegLT n x).1+a i))
      (fun i => (if IsCoprime (g i) (e i*t.1+H i) then muK (g i) else 0)*muK (S i))
      (Real.exp (-z*Real.sqrt n)) (fun i => by
        rw [abs_mul]; split_ifs
        · simpa only [one_mul] using mul_le_mul (abs_muK_le_one _) (abs_muK_le_one _)
            (abs_nonneg _) (by decide : (0:ℤ)≤1)
        · simp)
      (fun i x => mobius_on_gcd_multiple_class t.1 (monicOfDegLT n x).1 (hbe i) (hNH i) (hSR i)
        (hSf i) (hcop i) (hgW i)) (by simpa only [wAvg,one_mul,dilCorrIntegrandK] using hdil)
    simpa only [wAvg,one_mul,f] using hcopy
  rw [wAvg,card_monicDegK,Nat.cast_pow] at hbound
  exact hbound.trans (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hroot hz.le]))

end SuperPolyChar2.Part40b
