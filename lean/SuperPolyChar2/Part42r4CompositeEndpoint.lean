import SuperPolyChar2.Part41n6DilatedSchedule
import SuperPolyChar2.Part42r2SharpBilinear
import SuperPolyChar2.Part39wMovingLiouvilleClasses
import SuperPolyChar2.Part39pFixedShiftClasses

/-! # Uniform composite slopes below the leading height -/

namespace SuperPolyChar2.Part42r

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


/-- Uniform fixed-slope two-point cancellation for every nonzero shift below
the leading degree. The slopes may have arbitrary square factors and arbitrary
common factors with the moving shift. -/
theorem composite_pair_lower_exponential :
    ∃ v : ℝ, 0<v ∧ ∀ᶠ A : ℕ in atTop, ∀ B ≤ A/30000, ∀ h : K[X], h≠0 →
      h.natDegree < A+B → ∀ b : Fin 2 → K[X], (∀ i,(b i).Monic) →
      (∀ i,(b i).natDegree=B) → b 0 ≠ b 1 →
      |wAvg (fun a : MonicDegK K A => ((∏ i,muK (b i*a.1+h):ℤ):ℝ))| ≤ Real.exp (-v*A) := by
  classical
  let v := Part41n6.rate 2*Real.log (qK K)/4
  have hq : 1<(qK K:ℝ) := by exact_mod_cast two_le_qK (K:=K)
  have hv : 0<v := div_pos (mul_pos (Part41n6.rate_pos 2) (Real.log_pos hq)) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Part41n6.dilated_rows_exponential (K:=K) 2 (by decide))
  refine ⟨v,hv,?_⟩
  filter_upwards [eventually_ge_atTop (2*N+2)] with A hAl B hB h h0 hdeg b hbm hbd hne
  let g i := monicGcdK (b i) h
  let e i := b i /ₘ g i
  let H i := h /ₘ g i
  have hf (i) : (g i).Monic ∧ (e i).Monic ∧ b i=g i*e i ∧
      h=g i*H i ∧ IsCoprime (e i) (H i) := coprime_quotient_by_monicGcdK (hbm i)
  have hgm i := (hf i).1
  have hem i := (hf i).2.1
  have hbe i := (hf i).2.2.1
  have hh i := (hf i).2.2.2.1
  have hcop i := (hf i).2.2.2.2
  choose S R hSm hSf hRm hSR using fun i => exists_monic_sqfree_core_mul_sq (hem i)
  have heg (i) : (g i).natDegree+(e i).natDegree=B := by
    rw [← hbd i,hbe i,natDegree_mul (hgm i).ne_zero (hem i).ne_zero]
  have hH0 (i) : H i≠0 := fun he => h0 (by rw [hh i,he,mul_zero])
  have hRH (i) : (g i).natDegree+(H i).natDegree=h.natDegree := by
    rw [hh i,natDegree_mul (hgm i).ne_zero (hH0 i)]
  have hES (i) : (e i).natDegree=(S i).natDegree+2*(R i).natDegree := by
    rw [hSR i,natDegree_mul (hSm i).ne_zero ((hRm i).pow 2).ne_zero,(hRm i).natDegree_pow]
  let W := g 0*g 1
  have hW : W.Monic := (hgm 0).mul (hgm 1)
  have hWd : W.natDegree ≤ 2*B := by
    change (g 0*g 1).natDegree ≤ 2*B
    rw [natDegree_mul (hgm 0).ne_zero (hgm 1).ne_zero]
    have := heg 0;have := heg 1;omega
  have hgW (i : Fin 2) : g i ∣ W := by
    fin_cases i <;> dsimp [W] <;> first | apply dvd_mul_right | apply dvd_mul_left
  let n := A-2*W.natDegree
  have cut : n+2*W.natDegree=A ∧ N≤n ∧ A≤2*n ∧ 3*B ≤ Part41i.unitWidth 2 n := by
    change n+2*W.natDegree=A ∧ N≤n ∧ A≤2*n ∧ 3*B ≤ n/9000
    dsimp only [n];omega
  let f (a : K[X]) := ((∏ i,muK (b i*a+h):ℤ):ℝ)
  have hpair : |wAvg (fun a : MonicDegK K A => f a.1)| ≤ (qK K:ℝ)^(-(Part41n6.rate 2/2)*n) := by
    apply mean_of_classes_le (hW.pow 2) (n:=n) (by rw [hW.natDegree_pow];exact cut.1)
    intro t
    have ht : t.1.natDegree ≤ 2*W.natDegree := by
      by_cases hz : t.1=0
      · simp [hz]
      · exact (natDegree_lt_of_mem_degreeLTK t.2 hz).le.trans_eq (hW.natDegree_pow 2)
    let C := fun i => W*S i*R i
    let z := fun i => S i*(e i*t.1+H i)
    have hCm i : (C i).Monic := (hW.mul (hSm i)).mul (hRm i)
    have hCd i : (C i).natDegree=W.natDegree+(S i).natDegree+(R i).natDegree := by
      dsimp only [C]
      rw [natDegree_mul (hW.mul (hSm i)).ne_zero (hRm i).ne_zero,natDegree_mul hW.ne_zero (hSm i).ne_zero]
    have hCl i : (C i).natDegree≤Part41i.unitWidth 2 n := by
      rw [hCd];have := hES i;have := heg i;omega
    have hzl i : (z i).natDegree < n+2*(C i).natDegree := by
      rw [hCd]
      have h₁ := Polynomial.natDegree_mul_le (p:=e i) (q:=t.1)
      have h₂ := Polynomial.natDegree_add_le (e i*t.1) (H i)
      have h₃ := Polynomial.natDegree_mul_le (p:=S i) (q:=e i*t.1+H i)
      change (z i).natDegree ≤ _ at h₃
      have := hES i;have := heg i;have := hRH i;omega
    have hcross := cross_on_multiple t.1 hW.ne_zero h0 (fun i => (hSm i).ne_zero) hne hbe hh hSR
    have hcore (i j : Fin 2) (hij : i≠j) : Part37f.rowCore C z i j≠0 := by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hcross
      · exact fun he => hcross ((add_comm _ _).trans he)
      · exact (hij rfl).elim
    have hdil := hN n cut.2.1 C z hCm hCl hzl hcore
    have hcopy := weighted_product_le_of_class_factors (X:=degreeLT K n) (fun _ => 1)
      (fun i x => muK (b i*(W^2*(monicOfDegLT n x).1+t.1)+h))
      (fun i x => muK ((C i)^2*(monicOfDegLT n x).1+z i))
      (fun i => (if IsCoprime (g i) (e i*t.1+H i) then muK (g i) else 0)*muK (S i))
      _ (fun i => by
        rw [abs_mul];split_ifs
        · simpa only [one_mul] using mul_le_mul (abs_muK_le_one _) (abs_muK_le_one _)
            (abs_nonneg _) (by decide : (0:ℤ)≤1)
        · simp)
      (fun i x => mobius_on_gcd_multiple_class t.1 (monicOfDegLT n x).1 (hbe i) (hh i) (hSR i)
        (hSf i) (hcop i) (hgW i)) (by simpa only [wAvg,one_mul,dilCorrIntegrandK] using hdil)
    simpa only [wAvg,one_mul,f] using hcopy
  apply hpair.trans
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hq)]
  apply Real.exp_le_exp.mpr
  have hn' : (A:ℝ)≤2*(n:ℝ) := by exact_mod_cast cut.2.2.1
  dsimp only [v]
  nlinarith only [mul_le_mul_of_nonneg_left hn' (mul_nonneg (Part41n6.rate_pos 2).le (Real.log_pos hq).le)]

/-- True exponential error for every bounded complex weight in a positive
linear band, uniformly in the low moving nonzero shift over any binary field. -/
theorem composite_typeII_lower_exponential :
    ∃ v : ℝ, 0<v ∧ ∀ᶠ A : ℕ in atTop, ∀ B ≤ A/30000, ∀ h : K[X],
      h≠0 → h.natDegree < A+B → ∀ α β : K[X] → ℂ,
      (∀ a, ‖α a‖≤1) → (∀ b, ‖β b‖≤1) →
      ‖Part40d.weightedShift muK h A B α β‖ ≤ 1/Real.sqrt ((qK K:ℝ)^B) +
        Real.sqrt 5*Real.exp (-v*A) := by
  obtain ⟨u,hu,hp⟩ := composite_pair_lower_exponential (K:=K)
  let S (A B : ℕ) (h : K[X]) := B≤A/30000 ∧ h≠0 ∧ h.natDegree < A+B
  have hdom {A B : ℕ} {h : K[X]} (hv : S A B h) : h≠0 ∧ h.natDegree≤2*A+2 :=
    ⟨hv.2.1,by have := hv.1;have := hv.2.2;omega⟩
  obtain ⟨v,hv,he⟩ := true_typeII_of_retained (K:=K) muK abs_muK_le_one 1 (by decide)
    S hdom (C:=1) hu (by norm_num) (by
      filter_upwards [hp] with A hA B h hs b₁ b₂ hne _ _
      have hb := hA B hs.1 h hs.2.1 hs.2.2 ![b₁.1,b₂.1]
        (by intro i;fin_cases i; exact b₁.2.1;exact b₂.2.1)
        (by intro i;fin_cases i; exact b₁.2.2;exact b₂.2.2) (fun h => hne (Subtype.ext h))
      simpa [Fin.prod_univ_two] using hb)
  refine ⟨v,hv,?_⟩
  filter_upwards [he] with A hA B hB h h0 hd α β hα hβ
  simpa only [show (1:ℝ)+4=5 by norm_num] using hA B h ⟨hB,h0,hd⟩ α β hα hβ

end SuperPolyChar2.Part42r
