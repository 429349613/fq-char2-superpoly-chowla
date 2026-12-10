import SuperPolyChar2.Part39pFixedShiftClasses
import SuperPolyChar2.Part37hFiniteFieldParameters
import SuperPolyChar2.Part37bSquareTails
import SuperPolyChar2.Part37fSemiprimeConductors
import SuperPolyChar2.Part39xOddLeadingRows
import SuperPolyChar2.Part39wMovingLiouvilleClasses
import SuperPolyChar2.Part39wOutputStrata
import SuperPolyChar2.Part37kGcdRankinTail

/-! # The two affine Möbius rows within a common leading-coefficient layer -/
namespace SuperPolyChar2.Part39y

open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2D
open SuperPolyChar2.Part32a SuperPolyChar2.Part32d SuperPolyChar2.Part34
open SuperPolyChar2.Part37b SuperPolyChar2.Part37f SuperPolyChar2.Part37h
open SuperPolyChar2.Part39a SuperPolyChar2.Part39d SuperPolyChar2.Part39p
open scoped Topology Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance part39yStratumAffineKernelInst1 (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (degreeLT L n) := fintypeDegreeLTK L n
noncomputable local instance part39yStratumAffineKernelInst2 (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (MonicDegK L n) := fintypeMonicDegK L n

omit [Fintype K] [CharP K 2] in
theorem class_offset_degree {b h g e H S R G t : K[X]} {n : ℕ}
    (hb : b=g*e) (hh : h=g*H) (he : e=S*R^2)
    (hg : g.Monic) (hS : S.Monic) (hR : R.Monic) (hG : G.Monic)
    (ht : t.natDegree ≤ 2*G.natDegree) (hn : 0<n)
    (hhd : h.natDegree < n+2*G.natDegree+b.natDegree) :
    (S*(e*t+H)).natDegree < n+2*(G*S*R).natDegree := by
  have hde : e.natDegree = S.natDegree + 2*R.natDegree := by
    rw [he,Polynomial.natDegree_mul hS.ne_zero (pow_ne_zero _ hR.ne_zero),Polynomial.natDegree_pow]
  have heb : e ≠ 0 := by rw [he]; exact mul_ne_zero hS.ne_zero (pow_ne_zero _ hR.ne_zero)
  have hdb : b.natDegree=g.natDegree+e.natDegree := by rw [hb,Polynomial.natDegree_mul hg.ne_zero heb]
  have hc : (G*S*R).natDegree=G.natDegree+S.natDegree+R.natDegree := by
    rw [Polynomial.natDegree_mul (mul_ne_zero hG.ne_zero hS.ne_zero) hR.ne_zero,
      Polynomial.natDegree_mul hG.ne_zero hS.ne_zero]
  have hDH : H.natDegree < n+2*G.natDegree+e.natDegree := by
    by_cases h0 : H=0
    · simp only [h0,Polynomial.natDegree_zero]; omega
    · rw [hh,Polynomial.natDegree_mul hg.ne_zero h0] at hhd; omega
  have hx := (Polynomial.natDegree_add_le (e*t) H).trans
    (max_le_max (Polynomial.natDegree_mul_le) (le_refl H.natDegree))
  have hy := Polynomial.natDegree_mul_le (p := S) (q := e*t+H)
  omega

omit [Fintype K] in
theorem class_core_nonzero {b h g e H S R : Fin 2 → K[X]} {G : K[X]} (t : K[X])
    (hb : ∀ i, b i=g i*e i) (hh : ∀ i,h i=g i*H i) (he : ∀ i,e i=S i*R i^2)
    (hS : ∀ i,(S i).Monic) (hG : G.Monic)
    (hcross : b 1*h 0 + b 0*h 1 ≠ 0) :
    ∀ i j, i ≠ j → rowCore (fun i => G*S i*R i) (fun i => S i*(e i*t+H i)) i j ≠ 0 := by
  have hfac (i : Fin 2) : (G*S i*R i)^2=G^2*S i*e i := by rw [he i]; ring
  have hkey : g 0*g 1*rowCore (fun i => G*S i*R i) (fun i => S i*(e i*t+H i)) 0 1 =
      G^2*S 0*S 1*(b 1*h 0+b 0*h 1) := by
    unfold rowCore
    rw [hfac 0,hfac 1,hb 0,hb 1,hh 0,hh 1]
    linear_combination (G^2*g 0*g 1*S 0*S 1*e 0*e 1*t)*(two_eq_zero_polyK (K:=K))
  have hne : rowCore (fun i => G*S i*R i) (fun i => S i*(e i*t+H i)) 0 1 ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hkey
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hG.ne_zero) (hS 0).ne_zero) (hS 1).ne_zero) hcross hkey.symm
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hne
  · change (G*S 0*R 0)^2*(S 1*(e 1*t+H 1)) + (G*S 1*R 1)^2*(S 0*(e 0*t+H 0)) ≠ 0
    rw [add_comm]; exact hne
  · exact (hij rfl).elim

theorem class_large_unit {e H S R G π : K[X]} {J : ℕ} (t F : K[X])
    (he : e=S*R^2) (hcop : IsCoprime e H) (hS : Squarefree S) (hR : R.Monic) (hG : G.Monic)
    (hπ : π ≠ 0) (hπd : π.natDegree ≤ J) (hRd : R.natDegree ≤ J) (hGd : G.natDegree ≤ J)
    {p : K[X]} (hp : Irreducible p) (hpd : J < p.natDegree)
    (hdiv : p ∣ axisD π ((G*S*R)^2*F+S*(e*t+H))) : ¬ p ∣ G*S*R := by
  have hcop' : IsCoprime e (e*t+H) := by
    obtain ⟨u,v,hu⟩ := hcop
    exact ⟨u-v*t,v,by linear_combination hu⟩
  have hS' : IsCoprime S (e*t+H) := by
    have he' := hcop'; rw [he] at he'
    rw [he]; exact he'.of_mul_left_left
  exact not_dvd_class_slope_of_large_dil_conductor hπ hS hR.ne_zero hG.ne_zero hS'
    hπd hRd hGd hp hpd F hdiv

private theorem abs_avg_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) {E : ℝ}
    (hf : ∀ x, |f x| ≤ E) : |wAvg f| ≤ E := by
  have hcard : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [wAvg,abs_div,abs_of_pos hcard,div_le_iff₀ hcard]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => hf x))).trans_eq
    (by simp [nsmul_eq_mul,mul_comm])

/-- All gcd residue classes have been averaged here. The constant bound is uniform
over the two distinct affine rows and over both offsets, including moving ones. -/
theorem stratum_affine_pair_Fq :
    ∃ v : ℝ, 0<v ∧ ∀ᶠ n : ℕ in atTop,
    let σ := effectiveRows K 2
    let J := 4*witnessRadius σ n
    ∀ (B : ℕ), 1 ≤ B → B ≤ n/(10000*(σ+1)) →
    ∀ (G : K[X]) (b h g e H S R : Fin 2 → K[X]),
    G.Monic → (∀ i,g i ∣ G) → G.natDegree ≤ J →
    (∀ i,b i=g i*e i) → (∀ i,h i=g i*H i) → (∀ i,e i=S i*R i^2) →
    (∀ i,(g i).Monic) → (∀ i,(S i).Monic) → (∀ i,Squarefree (S i)) →
    (∀ i,(R i).Monic) → (∀ i,IsCoprime (e i) (H i)) →
    (∀ i,(R i).natDegree ≤ J) → (∀ i,(G*S i*R i).natDegree ≤ B) →
    (∀ i,(h i).natDegree<n+2*G.natDegree+(b i).natDegree) →
    b 1*h 0 + b 0*h 1 ≠ 0 →
    |wAvg (fun x : MonicDegK K (n + (G^2).natDegree) =>
      ((∏ i, muK (b i*x.1+h i) : ℤ) : ℝ))| ≤ Real.exp (-v*Real.sqrt n) := by
  classical
  obtain ⟨v,hv,hall⟩ := Part39x.odd_leading_rows_linear_Fq (K:=K) 2 (by decide)
  refine ⟨v,hv,?_⟩
  filter_upwards [hall,eventually_ge_atTop 1] with n hn hpos
  intro σ J B hB hBn G b h g e H S R hG hdiv hdG hb hh he hg hSm hS hRm hcop hdR hgcdeg hhd hcross
  rw [monic_mean_by_classes (hG.pow 2) n (fun x => ((∏ i, muK (b i*x+h i) : ℤ) : ℝ))]
  apply abs_avg_le
  intro t
  let c : Fin 2 → K[X] := fun i => G*S i*R i
  let z : Fin 2 → K[X] := fun i => S i*(e i*t.1+H i)
  have htd : t.1.natDegree ≤ 2*G.natDegree := by
    by_cases ht : t.1=0
    · simp [ht]
    · have hlt := natDegree_lt_of_mem_degreeLTK t.2 ht
      exact hlt.le.trans_eq (Polynomial.natDegree_pow G 2)
  have hw := hn B hB hBn c z (fun i => ((hG.mul (hSm i)).mul (hRm i)))
    hgcdeg (fun i => class_offset_degree (hb i) (hh i) (he i) (hg i) (hSm i) (hRm i) hG htd hpos (hhd i))
    (class_core_nonzero t.1 hb hh he hSm hG hcross)
    (fun π hπ i F p _ hp hpd hrow =>
      class_large_unit (J:=J) t.1 F.1 (he i) (hcop i) (hS i) (hRm i) hG
        (mem_monicIrredFinsetK_iff.mp hπ).1.ne_zero
        ((mem_monicIrredFinsetK_iff.mp hπ).2.2.le.trans (by dsimp [J,σ]; omega))
        (hdR i) hdG hp hpd hrow)
  let kernel (x : K[X]) (i : Fin 2) := muK ((c i)^2*x+z i)
  have hsum :
      (∑ x : MonicDegK K n, ((∏ i, kernel x.1 i : ℤ) : ℝ)) =
      ∑ x : degreeLT K n, dilCorrIntegrandK c z n x := by
    symm
    exact Fintype.sum_equiv (monicOfDegLT (K:=K) n) _ _ (fun _ => rfl)
  have hkernel : |wAvg (fun x : MonicDegK K n => ((∏ i, kernel x.1 i : ℤ) : ℝ))| ≤ Real.exp (-v*Real.sqrt n) := by
    rw [wAvg,hsum,card_monicDegK]
    simpa only [wAvg,card_degreeLTK] using hw
  have hmul := Part39j.weighted_product_le_of_class_factors (X:=MonicDegK K n)
    (fun _ => 1) (fun i x : _ => muK (b i*(G^2*x.1+t.1)+h i)) (fun i x => kernel x.1 i)
    (fun i => (if IsCoprime (g i) (e i*t.1+H i) then muK (g i) else 0) * muK (S i))
    (Real.exp (-v*Real.sqrt n)) (fun i => by
      rw [abs_mul]
      split_ifs
      · exact (mul_le_mul (abs_muK_le_one _) (abs_muK_le_one _) (abs_nonneg _) (by decide)).trans_eq (one_mul _)
      · simp)
    (fun i x => mobius_on_gcd_multiple_class t.1 x.1 (hb i) (hh i) (he i) (hS i) (hcop i) (hdiv i))
    (by simpa only [one_mul,wAvg] using hkernel)
  simpa only [one_mul,wAvg] using hmul

open SuperPolyChar2.Part39w

/-- Allow both the layer depth and the two gcds to vary with the original
degree. Half the class cutoff leaves room for all three losses. -/
theorem retained_strict_pair_Fq :
    ∃ v : ℝ, 0<v ∧ ∀ᶠ A : ℕ in atTop, let T := classCut K A / 2
    ∀ s ≤ T, ∀ B ≤ A/(40000*(effectiveRows K 2+1)), ∀ b h : Fin 2 → K[X],
    (∀ i,(b i).Monic) → (∀ i,(b i).natDegree ≤ B) →
    (∀ i,(h i).natDegree<A-s+(b i).natDegree) → b 1*h 0+b 0*h 1 ≠ 0 →
    (∀ i, ¬ ∃ z : K[X], z.Monic ∧ T<z.natDegree ∧ z^2 ∣ b i) →
    (∀ i, ∀ z : K[X], z.Monic → z ∣ b i → z ∣ h i → z.natDegree ≤ T) →
    |wAvg (fun x : MonicDegK K (A-s) => ((∏ i, muK (b i*x.1+h i) : ℤ) : ℝ))| ≤
      Real.exp (-v*Real.sqrt A) := by
  classical
  obtain ⟨v,hv,hpair⟩ := stratum_affine_pair_Fq (K:=K)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hpair
  obtain ⟨N',hJ⟩ := eventually_atTop.1 (witnessRadius_eventually (effectiveRows K 2) 8)
  refine ⟨v/2,by positivity,?_⟩
  filter_upwards [cut_bounds (K:=K),eventually_ge_atTop (2*(N+N'+10))] with A hcA hA
  intro T s hs B hB b h hb hbd hhd hcross hsquare hgcd
  let J := classCut K A
  let σ := effectiveRows K 2
  have hJ8 : 8≤J := (hJ (A/2) (by omega)).1
  choose g e H S R hg hem hbf hh hcop hSm hSf hRm he hRd using
    fun i => fixed_shift_class_factors (b:=b i) (h:=h i) (hb i) T (hsquare i)
  have hgT (i : Fin 2) : (g i).natDegree ≤ T :=
    hgcd i _ (hg i) ⟨e i,hbf i⟩ ⟨H i,hh i⟩
  let G := g 0*g 1
  have hG : G.Monic := (hg 0).mul (hg 1)
  have hGd : G.natDegree ≤ 2*T := by
    dsimp only [G]; rw [Polynomial.natDegree_mul (hg 0).ne_zero (hg 1).ne_zero]
    have := hgT 0; have := hgT 1; omega
  have hgdvd (i : Fin 2) : g i ∣ G := by
    fin_cases i
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  have hsr (i : Fin 2) : (S i*R i).natDegree ≤ B := by
    have h := hbd i
    rw [hbf i, Polynomial.natDegree_mul (hg i).ne_zero (hem i).ne_zero,he i,
      Polynomial.natDegree_mul (hSm i).ne_zero (pow_ne_zero _ (hRm i).ne_zero),
      Polynomial.natDegree_pow] at h
    rw [Polynomial.natDegree_mul (hSm i).ne_zero (hRm i).ne_zero]; omega
  let n := A-s-2*G.natDegree
  have cut := hcA.2.2 B (2*J) hB (le_refl _)
  change A/2 ≤ A-2*(2*J) ∧ B+2*J ≤ (A-2*(2*J))/(10000*(σ+1)) ∧
    2*J ≤ 4*witnessRadius σ (A-2*(2*J)) at cut
  have hTJ : T=J/2 := rfl
  have hn : A-2*(2*J) ≤ n := by dsimp only [n]; omega
  have hnA := cut.1.trans hn
  have hlo : n+(G^2).natDegree = A-s := by
    rw [Polynomial.natDegree_pow]; dsimp only [n] at *; omega
  have hbudget := cut.2.1.trans (Nat.div_le_div_right hn)
  have hrmono : witnessRadius σ (A-2*(2*J)) ≤ witnessRadius σ n + 1 := by
    have h := Nat.div_le_div_right (c:=2000*(σ+1)) (Nat.sqrt_le_sqrt hn)
    unfold witnessRadius; omega
  have hGJ : G.natDegree ≤ 4*witnessRadius σ n := by omega
  have hRJ (i : Fin 2) : (R i).natDegree ≤ 4*witnessRadius σ n := by have := hRd i; omega
  have hcr (i : Fin 2) : (G*S i*R i).natDegree ≤ B+2*J := by
    rw [mul_assoc,Polynomial.natDegree_mul hG.ne_zero (mul_ne_zero (hSm i).ne_zero (hRm i).ne_zero)]
    have := hsr i; omega
  have he' := hN n (by omega) (B+2*J) (by omega) hbudget G b h g e H S R
    hG hgdvd hGJ hbf hh he hg hSm hSf hRm hcop hRJ hcr (fun i => by
      have h := hhd i; rw [Polynomial.natDegree_pow] at hlo; omega) hcross
  rw [hlo] at he'
  refine he'.trans (Real.exp_le_exp.mpr ?_)
  have hsqrt := Real.sqrt_le_sqrt (by exact_mod_cast (show A ≤ 4*n by omega) : (A:ℝ) ≤ 4*(n:ℝ))
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4)] at hsqrt
  norm_num at hsqrt
  nlinarith [mul_le_mul_of_nonneg_left hsqrt hv.le]

open Char2Chowla.Part29b SuperPolyChar2.Part37k

/-- This is the common-prefix off-diagonal hypothesis of the stratified
Cauchy bound, for the actual Möbius of the shifted product. No size or
leading-coefficient restriction is imposed on h here. -/
theorem output_layer_mobius_offdiag :
    ∃ v : ℝ, 0<v ∧ ∀ᶠ A : ℕ in atTop, let T := classCut K A / 2
    ∀ B ≤ A/(40000*(effectiveRows K 2+1)), ∀ h : K[X], h≠0 →
    ∀ s ≤ T, ∀ u : K, u≠0 → ∀ i j : MonicDegK K B, i≠j →
    ¬ exceptSlope h T i.1 → ¬ exceptSlope h T j.1 →
    ∀ a₀ : MonicDegK K A, inOutputLayer i.1 h A B s u a₀.1 →
      inOutputLayer j.1 h A B s u a₀.1 →
      |wAvg (fun G : MonicDegK K (A-s) => let x := a₀.1+C u*(G.1-X^(A-s))
        (muK (i.1*x+h):ℝ)*(muK (j.1*x+h):ℝ))| ≤ Real.exp (-v*Real.sqrt A) := by
  classical
  obtain ⟨v,hv,hpair⟩ := retained_strict_pair_Fq (K:=K)
  refine ⟨v,hv,?_⟩
  filter_upwards [hpair,cut_bounds (K:=K),eventually_ge_atTop 1] with A hA hcA hpos
  intro T B hB h hne s hs u hu i j hij hi hj a₀ h₀ h₁
  let b : Fin 2 → K[X] := ![i.1,j.1]
  let z (l : Fin 2) := recenteredShift u a₀.1 (b l) h (A-s)
  have hb (l : Fin 2) : (b l).Monic ∧ (b l).natDegree = B := by
    fin_cases l
    · exact i.2
    · exact j.2
  have hkeep (l : Fin 2) : ¬ exceptSlope h T (b l) := by fin_cases l <;> assumption
  have hl (l : Fin 2) : inOutputLayer (b l) h A B s u a₀.1 := by fin_cases l <;> assumption
  have h8 := hcA.1
  have hsp : s < A := by dsimp [T] at hs; omega
  have hz (l : Fin 2) : (z l).natDegree < A-s+(b l).natDegree := by
    rw [(hb l).2]
    obtain ⟨hdeg,_⟩ := recentered_offset hu (hb l).1 (hb l).2 hsp.le (hl l)
    change (z l).degree < (↑(A-s+B):WithBot ℕ) at hdeg
    by_cases heq : z l=0
    · rw [heq,Polynomial.natDegree_zero]; omega
    · rw [Polynomial.degree_eq_natDegree heq] at hdeg
      exact WithBot.coe_lt_coe.mp hdeg
  have hcore : b 1*z 0 + b 0*z 1 ≠ 0 := by
    dsimp only [z]
    rw [recenteredShift_cross u a₀.1 (b 0) (b 1) h (A-s)]
    exact mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hu))
      (fun he => hij (Subtype.ext (add_eq_zero_iff_eq_polyK.mp he).symm))) hne
  have hr := hA s hs B hB b z (fun l => (hb l).1) (fun l => (hb l).2.le) hz hcore
    (fun l he => hkeep l (Or.inr he)) (fun l p _ hpb hpz => by
      have hph := (dvd_recenteredShift_iff hu hpb a₀.1 h (A-s)).mp hpz
      have hdvd := dvd_monicGcdK (Or.inl (hb l).1.ne_zero) hpb hph
      exact (Polynomial.natDegree_le_of_dvd hdvd (monicGcdK_monic _ _).ne_zero).trans
        (Nat.le_of_not_gt (fun he => hkeep l (Or.inl he))))
  refine le_trans ?_ hr
  apply le_of_eq
  congr 1
  apply congrArg wAvg
  funext G
  dsimp only
  rw [mu_recenteredShift hu a₀.1 i.1 h G.1 (A-s),mu_recenteredShift hu a₀.1 j.1 h G.1 (A-s)]
  simp only [Fin.prod_univ_two,Int.cast_mul,b,z,Matrix.cons_val_zero,Matrix.cons_val_one]

end SuperPolyChar2.Part39y
