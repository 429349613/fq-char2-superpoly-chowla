import SuperPolyChar2.Part42s5LambdaMarkedTransfer
import SuperPolyChar2.Part42s4MarkedLambdaFibre
import SuperPolyChar2.Part40dMovingBilinearClosure
import SuperPolyChar2.Part45qFibrePacking
import SuperPolyChar2.Part45vMarkedMobius

/-! # Liouville reduction on the full monic rectangle

Square divisors are truncated inside each primitive row, after extraction
of its monic gcd with the shift. The two reduced rows can have different
square divisors. The only remaining signed input in the bilinear estimate
is an estimate of the indicated, genuinely sliced Möbius averages.
-/

namespace SuperPolyChar2.Part45r

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part29b Part32a
open Part32d Part36b1b Part36b2b Part37 Part39a Part39s Part40c Part40d
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (d : ℕ) : Fintype (MonicDegK K d) := fintypeMonicDegK K d

/-- The shifted row after dividing out its common factor with the slope. -/
noncomputable def primitiveRow (b h a : K[X]) : K[X] :=
  (b /ₘ monicGcdK b h) * a + h /ₘ monicGcdK b h

/-- One actual pair of square-divisor slices on a monic row. -/
noncomputable def slicedPair {B : ℕ} (b : Fin 2 → MonicDegK K B)
    (h : K[X]) (d : Fin 2 → K[X]) (a : K[X]) : ℝ :=
  ((if ∀ i, (d i)^2 ∣ primitiveRow (b i).1 h a then
    ∏ i, muK (primitiveRow (b i).1 h a /ₘ (d i)^2) else 0 : ℤ) : ℝ)

private theorem count_divisors (J : ℕ) :
    ((monicDegLeFinsetK K J).card : ℝ) ≤ 2 * (qK K : ℝ)^J := by
  have H : (monicDegLeFinsetK K J).card ≤ ∑ d ∈ range (J+1), qK K^d := by
    unfold monicDegLeFinsetK
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d _ => ?_)
    rw [Finset.card_image_of_injective _ Subtype.val_injective, card_univ, card_monicDegK]
  have hq := qK_cast_ge_two (K:=K)
  calc _ ≤ ∑ d ∈ range (J+1), (qK K : ℝ)^d := by exact_mod_cast H
       _ = ((qK K : ℝ)^(J+1)-1)/((qK K : ℝ)-1) := geom_sum_eq (by linarith) _
       _ ≤ _ := by
         apply (div_le_iff₀ (by linarith)).mpr
         rw [pow_succ]
         nlinarith [mul_nonneg (sub_nonneg.mpr hq) (pow_nonneg (qK_cast_pos (K:=K)).le J)]

/-- The loss on the two short square divisors is at most `4 q^(2J)`.
The tail is taken on the full box and is uniform in the shift and both slopes. -/
theorem pair_from_sliced_mobius {A B J : ℕ} (hA : 4 ≤ A) (hB : 2*B+2 ≤ A)
    (hfit : J + (A+B+1)/2 ≤ A) (h : K[X]) (dh : h.natDegree ≤ A+B+1)
    (b : Fin 2 → MonicDegK K B) {E : ℝ} (hE : 0 ≤ E)
    (hslice : ∀ d : Fin 2 → K[X], (∀ i, (d i).Monic ∧ (d i).natDegree ≤ J) →
      |wAvg (fun a : MonicDegK K A => slicedPair b h d a.1)| ≤ E) :
    |wAvg (fun a : MonicDegK K A => ∏ i, (lambdaK ((b i).1*a.1+h) : ℝ))| ≤
      (2 * (qK K : ℝ)^J)^2 * E + 16 / (qK K : ℝ)^J := by
  classical
  let g i := monicGcdK (b i).1 h
  let e i := (b i).1 /ₘ g i
  let z i := h /ₘ g i
  have splitRow (i) : (g i).Monic ∧ (e i).Monic ∧ (b i).1 = g i*e i ∧
      h = g i*z i ∧ IsCoprime (e i) (z i) :=
    Part36b2a.coprime_quotient_by_monicGcdK (b i).2.1
  have dE (i) : (e i).natDegree ≤ B := by
    have hb := (b i).2.2
    rw [(splitRow i).2.2.1, (splitRow i).1.natDegree_mul (splitRow i).2.1] at hb
    omega
  have dz (i) : (z i).natDegree ≤ A+B+1 := by
    by_cases hn : z i = 0
    · simp [hn]
    have hv := dh
    rw [(splitRow i).2.2.2.1, natDegree_mul (splitRow i).1.ne_zero hn] at hv
    omega
  let P (a : MonicDegK K A) := ∏ i, (lambdaK ((b i).1*a.1+h) : ℝ)
  let H (a : MonicDegK K A) := ∏ i, (lambdaHeadK K J (e i*a.1+z i) : ℝ)
  let G : ℝ := ∏ i, (lambdaK (g i) : ℝ)
  have hl := Part42s.weighted_lambda_truncation (C:=1) (J:=J) hA hB
    (fun i => (b i).1) (fun _ => h) g e z (fun i => (splitRow i).2.2.1)
    (fun i => (splitRow i).2.2.2.1) (fun i => (splitRow i).2.1) dE
    (fun i => (splitRow i).2.2.2.2) dz (fun _ => 1) zero_le_one (fun _ => by norm_num)
  have hpos := qK_cast_pos (K:=K)
  have ht : (qK K : ℝ)^((A+B+1)/2) / (qK K : ℝ)^A ≤ ((qK K : ℝ)^J)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (pow_pos hpos _) (pow_pos hpos _), one_mul, ← pow_add]
    apply pow_le_pow_right₀ (by linarith [qK_cast_ge_two (K:=K)])
    omega
  simp only [one_mul, Nat.cast_ofNat, Real.rpow_natCast] at hl
  have herr : wAvg (fun a => |P a-G*H a|) ≤ 16 / (qK K : ℝ)^J := by
    change wAvg (fun a => |P a-G*H a|) ≤ _ at hl
    rw [div_eq_mul_inv]
    rw [mul_div_assoc] at hl
    linarith only [hl, ht]
  let S := Fintype.piFinset (fun _ : Fin 2 => monicDegLeFinsetK K J)
  have head (a : MonicDegK K A) : H a = ∑ d ∈ S, slicedPair b h d a.1 := by
    have hh := congrArg (Int.cast : ℤ → ℝ) (affine_head_tuple_expansion (J:=J) e z a.1)
    simp only [H,S,slicedPair,primitiveRow,e,z,g,Int.cast_sum,Int.cast_prod] at hh ⊢
    rw [hh]
    congr!
  have hmean : wAvg H = ∑ d ∈ S, wAvg (fun a : MonicDegK K A => slicedPair b h d a.1) := by
    simp only [wAvg,head,← Finset.sum_div]
    rw [Finset.sum_comm]
  have hH : |wAvg H| ≤ (2*(qK K : ℝ)^J)^2 * E := by
    rw [hmean]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    refine (Finset.sum_le_sum (fun d hd => hslice d
      (fun i => mem_monicDegLeFinsetK.mp (Fintype.mem_piFinset.mp hd i)))).trans ?_
    simp only [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hE
    rw [show S.card=(monicDegLeFinsetK K J).card^2 by simp [S,Fintype.card_piFinset]]
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (count_divisors (K:=K) J) 2
  have hG : |G| ≤ 1 := by
    unfold G
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
      (fun i _ => by exact_mod_cast Part34.abs_lamK_le_one (g i))
  have havg : wAvg P - G*wAvg H = wAvg (fun a => P a-G*H a) := by
    simp only [wAvg,Finset.sum_sub_distrib,←Finset.mul_sum,sub_div,mul_div_assoc]
  have hdiff : |wAvg P-G*wAvg H| ≤ wAvg (fun a => |P a-G*H a|) := by
    have hc : |(Fintype.card (MonicDegK K A) : ℝ)| = (Fintype.card (MonicDegK K A) : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [havg,wAvg,wAvg,abs_div,hc]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (Nat.cast_nonneg _)
  have hprod := mul_le_mul_of_nonneg_right hG (abs_nonneg (wAvg H))
  have htri := abs_sub_le (wAvg P) (G*wAvg H) 0
  rw [sub_zero,sub_zero,abs_mul] at htri
  change |wAvg P| ≤ _
  linarith only [herr,hH,hprod,hdiff,htri]

/-- Quantitative transfer to arbitrary bounded complex weights with the
original diagonal and an explicit exceptional-slope density. -/
theorem weighted_liouville_from_slices {A B J : ℕ} (hA : 4 ≤ A) (hB : 2*B+2 ≤ A)
    (hfit : J + (A+B+1)/2 ≤ A) (h : K[X]) (dh : h.natDegree ≤ A+B+1)
    (α β : K[X] → ℂ) (hα : ∀ a, ‖α a‖ ≤ 1) (hβ : ∀ b, ‖β b‖ ≤ 1)
    (bad : MonicDegK K B → Prop) {E : ℝ} (hE : 0 ≤ E)
    (hslice : ∀ i j : MonicDegK K B, i ≠ j → ¬bad i → ¬bad j →
      ∀ d : Fin 2 → K[X], (∀ k, (d k).Monic ∧ (d k).natDegree ≤ J) →
        |wAvg (fun a : MonicDegK K A => slicedPair ![i,j] h d a.1)| ≤ E) :
    ‖weightedShift lambdaK h A B α β‖^2 ≤
      (2*(qK K : ℝ)^J)^2*E + 16/(qK K : ℝ)^J + 1/(qK K : ℝ)^B +
        2*((univ.filter bad).card : ℝ)/(qK K : ℝ)^B := by
  classical
  let _ : Nonempty (MonicDegK K A) := ⟨(monicOfDegLT A) 0⟩
  let _ : Nonempty (MonicDegK K B) := ⟨(monicOfDegLT B) 0⟩
  have H := complex_bilinear_sq_le
    (fun (a : MonicDegK K A) (b : MonicDegK K B) => (lambdaK (b.1*a.1+h) : ℝ))
    (fun _ _ => by exact_mod_cast Part34.abs_lamK_le_one _) (fun a => α a.1) (fun b => β b.1)
    (fun a => hα _) (fun b => hβ _) bad
    (show 0 ≤ (2*(qK K : ℝ)^J)^2*E + 16/(qK K : ℝ)^J by positivity)
    (fun i j hij hi hj => by
      simpa [Fin.prod_univ_two] using
        pair_from_sliced_mobius hA hB hfit h dh ![i,j] hE (hslice i j hij hi hj))
  rw [card_monicDegK,Nat.cast_pow] at H
  exact H

/-- A square cutoff small enough to pay for two slices and the 512th root in
the three-bin estimate. The base `q` and all margins remain explicit. -/
theorem absorb_three_bin_slices {q v : ℝ} {m t s J : ℕ} (hq : 2 ≤ q)
    (hs : 1536*J+10 ≤ s) (hm : 3072*J+20 ≤ m-t)
    (hv : v^512 ≤ 33/Real.sqrt (q^(m-t)) + 511*(q^s)⁻¹) :
    v ≤ 1 / q^(3*J) := by
  have hp : 0 < q := by linarith
  have h1 : 1 ≤ q := by linarith
  have hpow : q^(1536*J+10) ≤ q^s := pow_le_pow_right₀ h1 hs
  have hsqrt : q^(1536*J+10) ≤ Real.sqrt (q^(m-t)) := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact pow_le_pow_right₀ h1 (by omega)
  have hnum : 544 ≤ q^10 := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) hq 10
    norm_num at h
    linarith only [h]
  have t₁ := div_le_div_of_nonneg_left (by norm_num : 0 ≤ (33:ℝ))
    (pow_pos hp _) hsqrt
  have t₂ := div_le_div_of_nonneg_left (by norm_num : 0 ≤ (511:ℝ))
    (pow_pos hp _) hpow
  apply le_of_pow_le_pow_left₀ (by decide : 512 ≠ 0) (by positivity)
  calc
    v^512 ≤ 544 / q^(1536*J+10) := by
      rw [←div_eq_mul_inv] at hv
      refine hv.trans ((add_le_add t₁ t₂).trans_eq ?_)
      rw [←add_div]
      norm_num
    _ ≤ 1 / q^(1536*J) := by
      rw [div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _),pow_add,one_mul,mul_comm (544:ℝ)]
      exact mul_le_mul_of_nonneg_left hnum (pow_pos hp _).le
    _ = _ := by rw [div_pow,one_pow,←pow_mul,show (3*J)*512=1536*J by omega]

/-- An explicit cutoff for both total-degree conventions, including shrinking
relative gaps. No fixed-epsilon threshold is built into this schedule. -/
theorem square_cut_schedule {A B n gap : ℕ} (hdeg : A+B=n ∨ A+B+1=n)
    (hgap : 3*B+gap=n) (hg : 32768 ≤ gap) :
    let J := gap / 4194304
    4 ≤ A ∧ 2*B+2 ≤ A ∧ J+(A+B+1)/2 ≤ A ∧
    2*J + (3072*J+20) ≤ gap / 400 ∧
    1536*J+10 ≤ gap / 400 ∧ gap < 4194304*(J+1) := by
  dsimp
  omega

open Part34 Part41e Part42k Part45q

noncomputable local instance (m : ℕ) : Fintype (degreeLT K m) := fintypeDegreeLTK K m

set_option maxHeartbeats 1200000 in
/-- In a marked physical fibre of either parity, the two short square divisors
may be chosen independently. Each is divided out before applying the old
two-row incomplete-marker bound on the smaller box. -/
theorem marked_primitive_liouville_head {a π s h : K[X]} (q P : Fin 2 → K[X])
    {B d g j J : ℕ} (ha : a.Monic) (hπ : π.Monic) (hs : s.Monic) (hq : ∀ i, (q i).Monic)
    (height : ∀ i, RowHeight a π s (q i) h d)
    (short_deg : ∀ i, (s^2*q i).natDegree = B)
    (hn : a.natDegree+B=3*B+g) (hwide : a.natDegree+B≤5*B) (hgap : 400≤g)
    (hr : π.natDegree=g/20 ∨ π.natDegree=g/20+1)
    (hroot : s.natDegree≤g/400) (hPm : ∀ i, (P i).Monic) (hPi : ∀ i, Irreducible (P i))
    (hPt : ∀ i, (P i).natDegree=B+3*g/20)
    (hmark : ∀ i, P i ∣ conductor a π s (q i) h)
    (hiso : ¬ P 0 ∣ conductor a π s (q 1) h)
    (hfull : ∀ i, (sqfullPartK (conductor a π s (q i) h)).natDegree ≤ g/100)
    (hiπ : Irreducible π) (hπq : ∀ i, ¬π∣q i) (hsf : ∀ i, Squarefree (q i))
    (hcop : ∀ i, IsCoprime (q i*s^2) h) (hgoodπ : ∀ i, ¬π ∣ conductor a π s (q i) h)
    (hj : 0<j) (hJ : 2*J+j ≤ 4*j) (hmargin : 4*j ≤ g/400) :
    |wAvg (fun x : degreeLT K (a.natDegree-d) => ∏ i : Fin 2,
      (lambdaHeadK K J ((q i*s^2)*(a+π*x.1^2)+h) : ℝ))| ≤
      (2*(qK K:ℝ)^J)^2*(2*Real.exp (-(Real.log (qK K:ℝ))*(j:ℝ)/2048)) := by
  classical
  let D i := conductor a π s (q i) h
  let R := commonFreeze s D
  let c (i : Fin 2) := π*(q i*s)
  let U (i : Fin 2) := axisE π ((q i*s)^2*a+q i*h)
  let Z : RetainedInput K := {
    b := fun i => q i*s^2, h := fun _ => h, g := fun _ => 1, core := q, root := fun _ => s,
    reduced := fun _ => h, b_eq := fun _ => (one_mul _).symm,
    h_eq := fun _ => (one_mul _).symm, sqfree := hsf, coprime := hcop }
  let m := a.natDegree-d
  have geo := pack_affine_rows q P ha hπ hs hq height short_deg hn hwide hgap hr hroot hPm hPi
    hPt hmark hiso hfull
  have hD (i : Fin 2) := conductor_height ha hπ hs (hq i) (height i)
  have hR := common_freeze_degree hs D hfull
  have par : 2*d≤a.natDegree+π.natDegree ∧ a.natDegree+π.natDegree≤2*d+1 := by
    rcases height 0 with ⟨_,ho⟩|⟨_,_,he⟩ <;> omega
  have margins : 4*j + 2*R.natDegree ≤ m ∧ (m+1)/2 ≤ B+3*g/20 ∧ 4*j < B+3*g/20 := by
    dsimp [m]
    have hR' : R.natDegree ≤ 2+2*s.natDegree+4*(g/100) := hR.2
    omega
  have hunit : ¬P 0 ∣ c 0 * R := by
    simpa only [c,mul_comm (q 0) s] using geo.targetUnit
  have hRcop : IsCoprime R (P 0) :=
    ((hPi 0).coprime_iff_not_dvd.mpr (fun p => hunit (dvd_mul_of_dvd_right p _))).symm
  have squarefull (i : Fin 2) : sqfullPartK (D i) ∣ R := by
    have hp := Finset.dvd_prod_of_mem (fun i => sqfullPartK (D i)^2) (Finset.mem_univ i)
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hp) _) _
  have hadd : (m+1)/2+m/2=m := by omega
  have hlarge : ∀ i, 2*J < (P i).natDegree := by
    intro i
    rw [hPt]
    omega
  let w : WideRows K := {
    α := (m+1)/2, β := m/2, J := 4*j, hbal := by omega, R := R, D := D, P := P,
    c := c, U := U, monicR := hR.1, monicD := geo.monicD, monicP := hPm,
    primeP := hPi, mark := geo.mark, distinct := geo.distinct, targetUnique := hiso,
    targetUnit := fun p => hunit (dvd_mul_of_dvd_left p _), coprimeR := hRcop,
    squarefull := squarefull, freezeGap := by omega, freezeA := by omega, freezeB := by omega,
    targetA := by rw [hPt]; omega, targetB := by rw [hPt]; omega,
    targetGap := by
      have t := geo.otherGap
      change B+3*g/20 + g/400 ≤ m - R.natDegree at t
      rw [hPt]; omega
    primeGap := by rw [hPt]; omega, gapPos := by omega,
    rowGap := by
      intro i
      have t := geo.rowGap i
      change (D i).natDegree+g/400 ≤ m-R.natDegree + (P i).natDegree at t
      omega
    otherGap := by
      have t := geo.otherGap
      change B+3*g/20 + g/400 ≤ m-R.natDegree at t
      rw [hPt]; omega }
  let C : AxisCertificate m (4*j) π a Z P := {
    w := w, box := hadd, margin := rfl, marker := rfl,
    frozen := fun _ => one_dvd _, conductor := by
      intro i
      change conductor a π s (q i) h = axisD π ((q i*s)^2*a+q i*h)
      rw [axisD_dil]; simp only [Part45q.conductor,mul_comm s (q i)]
    offset := fun _ => rfl, slope := fun _ => rfl, axis_unit := hgoodπ,
    height := by
      intro i
      change (U i).natDegree ≤ (D i).natDegree ∧ (c i).natDegree+(m-1)≤(D i).natDegree
      have he : (q i*s)^2*a+q i*h = q i*(a*(s^2*q i)+h) := by ring
      constructor
      · dsimp only [U,D]
        rw [he,(hD i).2.1]
        exact (hD i).2.2
      · dsimp only [c,m,D]
        rw [natDegree_mul hπ.ne_zero ((hq i).mul hs).ne_zero,
          natDegree_mul (hq i).ne_zero hs.ne_zero,(hD i).2.1]
        have deg := short_deg i
        rw [natDegree_mul (hs.pow 2).ne_zero (hq i).ne_zero,natDegree_pow] at deg
        omega }
  exact Part42s.marked_lambdaHead_fibre (K:=K) (m:=m) (j:=j) (J:=J) (π:=π)
    (a:=a) (Z:=Z) (p:=P) C hiπ hπq hj hJ hlarge

/-- With this variable cutoff the 2048th-root saving survives both divisor
sums. It applies along every sequence on which the absolute third-gap grows. -/
theorem marked_head_schedule (g : ℕ) (hg : 33554432 ≤ g) :
    let J := g/33554432
    let j := 8192*J+4096
    0 < J ∧ 2*J+j ≤ 4*j ∧ 4*j ≤ g/400 ∧ 2048*(3*J+1) ≤ j ∧
      g < 33554432*(J+1) := by
  dsimp
  omega

/-- The marked fibre estimate at this cutoff still decays after summing both
square divisors. No multiplicative constant depends on the relative gap. -/
theorem marked_head_absorption {q : ℝ} {j J : ℕ} (hq : 2 ≤ q)
    (hmargin : 2048*(3*J+1) ≤ j) :
    (2*q^J)^2 * (2*Real.exp (-(Real.log q)*(j:ℝ)/2048)) ≤ 4 / q^J := by
  have hq' : 0 < q := by linarith
  have hc : 2048*(3*(J:ℝ)+1) ≤ (j:ℝ) := by exact_mod_cast hmargin
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have h := mul_le_mul_of_nonneg_left hc hlog
  have he : Real.exp (-(Real.log q)*(j:ℝ)/2048) ≤ (q^(3*J+1))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hq'.le,Real.rpow_def_of_pos hq']
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith only [h]
  calc
    _ ≤ (2*q^J)^2 * (q * (q^(3*J+1))⁻¹) := by gcongr
    _ = _ := by
      rw [pow_succ q (3*J),show 3*J=J*3 by omega,pow_mul]
      field_simp
      ring

/-- Pass from short-square heads on the good marked fibres to the actual
Liouville pair. The exceptional fibres are charged by their witness weight.
The slopes here belong to a common square-part class; no condition is used
on rows or slopes outside that class. -/
theorem marked_lambda_transfer {A B m J : ℕ} (π s h : K[X]) (q : Fin 2 → K[X])
    (hs : s.Monic) (hq : ∀ i, (q i).Monic) (hsf : ∀ i, Squarefree (q i))
    (hcop : ∀ i, IsCoprime (q i*s^2) h) (hdegree : ∀ i, (q i*s^2).natDegree=B)
    (hA : 4 ≤ A) (hB : 2*B+2 ≤ A) (dh : h.natDegree ≤ A+B+1)
    (hfit : J + (A+B+1)/2 ≤ A) (hbox : π.natDegree+2*m ≤ A+1)
    (Y : K[X] → ℝ) {M η : ℝ} (hM : 0≤M) (hη : 0≤η) (hY : ∀ a, 0≤Y a)
    (hfix : ∀ a u, Y (a+π*u^2)=Y a) (hbd : ∀ a : MonicDegK K A, |Y a.1|≤M)
    (Bad : MonicDegK K A → Prop) [DecidablePred Bad]
    (good : ∀ a : MonicDegK K A, ¬ Bad a → 0<Y a.1 →
      |wAvg (fun x : degreeLT K m => ∏ i, (lambdaHeadK K J ((q i*s^2)*(a.1+π*x.1^2)+h):ℝ))| ≤ η) :
    |wAvg (fun a : MonicDegK K A => Y a.1 * ∏ i, (lambdaK ((q i*s^2)*a.1+h):ℝ))| ≤
      16*M/(qK K : ℝ)^J + η*wAvg (fun a : MonicDegK K A => Y a.1) +
        wAvg (fun a => if Bad a then Y a.1 else 0) := by
  classical
  let b (i : Fin 2) : MonicDegK K B := ⟨q i*s^2, (hq i).mul (hs.pow 2), hdegree i⟩
  let Z : RetainedInput K := {
    b := fun i => q i*s^2, h := fun _ => h, g := fun _ => 1, core := q, root := fun _ => s,
    reduced := fun _ => h, b_eq := fun _ => (one_mul _).symm,
    h_eq := fun _ => (one_mul _).symm, sqfree := hsf, coprime := hcop }
  let v : Part42m.RetainedPair h b (s.natDegree) := {
    Z := Z, b_eq := fun _ => rfl, h_eq := fun _ => rfl, gm := fun _ => monic_one,
    corem := hq, rootm := fun _ => hs, gdeg := fun _ => by change (1:K[X]).natDegree≤_; simp,
    rootdeg := fun _ => le_rfl, slope_degree := by
      intro i
      have H := hdegree i
      rw [natDegree_mul (hq i).ne_zero (hs.pow 2).ne_zero, natDegree_pow] at H
      change (q i*s).natDegree ≤ _
      rw [natDegree_mul (hq i).ne_zero hs.ne_zero]
      omega }
  have H := Part42s.marked_lambda_of_good_heads (π:=π) (j:=J) v hA hB dh hbox Y hM hη hY
    hfix hbd Bad good
  apply H.trans
  gcongr
  have hp := qK_cast_pos (K:=K)
  have ht : (qK K : ℝ)^((A+B+1)/2) / (qK K : ℝ)^A ≤ ((qK K : ℝ)^J)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _), one_mul, ← pow_add]
    apply pow_le_pow_right₀ (by linarith [qK_cast_ge_two (K:=K)])
    omega
  rw [Real.rpow_natCast,mul_div_assoc]
  calc
    _ ≤ 4*M*(2*((qK K:ℝ)^J)⁻¹+2*((qK K:ℝ)^J)⁻¹) := by gcongr
    _ = _ := by ring

/-- Global signed estimate in one primitive square-part class. A good
positively weighted input need only provide the two actual markers and the
squarefull cut. The bound includes the entire weighted exceptional mass. -/
theorem marked_class_liouville {A B d g : ℕ} (π s h : K[X]) (q : Fin 2 → K[X])
    (hπ : π.Monic) (hs : s.Monic) (hq : ∀ i, (q i).Monic)
    (height : ∀ a : MonicDegK K A, ∀ i, RowHeight a.1 π s (q i) h d)
    (short_deg : ∀ i, (s^2*q i).natDegree = B)
    (hn : A+B=3*B+g) (hwide : A+B≤5*B) (hgap : 33554432≤g)
    (hr : π.natDegree=g/20 ∨ π.natDegree=g/20+1) (hroot : s.natDegree≤g/400)
    (hiπ : Irreducible π) (hπq : ∀ i, ¬π∣q i) (hsf : ∀ i, Squarefree (q i))
    (hcop : ∀ i, IsCoprime (q i*s^2) h) (dh : h.natDegree ≤ A+B+1)
    (Y : K[X] → ℝ) {M : ℝ} (hM : 0≤M) (hY : ∀ a, 0≤Y a)
    (hfix : ∀ a u, Y (a+π*u^2)=Y a) (hbd : ∀ a : MonicDegK K A, |Y a.1|≤M)
    (Bad : MonicDegK K A → Prop) [DecidablePred Bad]
    (marked : ∀ a : MonicDegK K A, ¬Bad a → 0<Y a.1 →
      (∀ i, (sqfullPartK (conductor a.1 π s (q i) h)).natDegree ≤ g/100) ∧
      (∀ i, ¬π ∣ conductor a.1 π s (q i) h) ∧ ∃ P : Fin 2 → K[X],
      (∀ i, (P i).Monic) ∧ (∀ i, Irreducible (P i)) ∧
      (∀ i, (P i).natDegree=B+3*g/20) ∧ (∀ i, P i ∣ conductor a.1 π s (q i) h) ∧
      ¬P 0 ∣ conductor a.1 π s (q 1) h) :
    let J := g/33554432
    |wAvg (fun a : MonicDegK K A => Y a.1 * ∏ i, (lambdaK ((q i*s^2)*a.1+h):ℝ))| ≤
      16*M/(qK K : ℝ)^J + (4/(qK K:ℝ)^J)*wAvg (fun a : MonicDegK K A => Y a.1) +
        wAvg (fun a => if Bad a then Y a.1 else 0) := by
  classical
  intro J
  let j := 8192*J+4096
  have sched := marked_head_schedule g hgap
  change 0<J ∧ 2*J+j ≤ 4*j ∧ 4*j ≤ g/400 ∧ 2048*(3*J+1) ≤ j ∧ _ at sched
  let a₀ : MonicDegK K A := (monicOfDegLT A) 0
  have par : 2*d≤A+π.natDegree ∧ A+π.natDegree≤2*d+1 := by
    rcases height a₀ 0 with ⟨_,hp⟩|⟨_,_,hp⟩ <;> rw [a₀.2.2] at hp <;> omega
  apply marked_lambda_transfer (m:=A-d) π s h q hs hq hsf hcop
    (fun i => by simpa only [mul_comm (q i)] using short_deg i) (by omega) (by omega)
    dh (by dsimp [J]; omega) (by omega) Y hM (by positivity) hY hfix hbd Bad
  intro a ha hpos
  obtain ⟨cut,allow,P,hm,hi,dp,hit,isol⟩ := marked a ha hpos
  have H := marked_primitive_liouville_head (j:=j) (J:=J) q P a.2.1 hπ hs hq
    (height a) short_deg (by rw [a.2.2]; exact hn) (by rw [a.2.2]; exact hwide)
    (by omega) hr hroot hm hi dp
    hit isol cut hiπ hπq hsf hcop allow (by dsimp [j]; omega) sched.2.1 sched.2.2.1
  rw [a.2.2] at H
  exact H.trans (marked_head_absorption (qK_cast_ge_two (K:=K)) sched.2.2.2.1)

open Part45v Part39j Char2Chowla.Part27a3A Char2Chowla.Part27b2A Part42m

/-- Uniform signed Liouville error on a pair of distinct primitive slopes.
The square cutoff is explicit in the absolute gap. -/
noncomputable def markedLambdaRate (K : Type*) [Field K] [Fintype K] (B g : ℕ) : ℝ :=
  let J := g/400
  80/(qK K:ℝ)^(g/33554432) +
    4*(8*((qK K:ℝ)^(B+3*g/20))⁻¹ +
      2*((1-(qK K:ℝ)^(-(1/2:ℝ)))⁻¹^2*(1+B)*(qK K:ℝ)^(-(J:ℝ)) +
        ((qK K:ℝ)^(g/20))⁻¹))

theorem marked_liouville_uniform {A B g d : ℕ} {π s h : K[X]} (Q : Fin 2 → K[X])
    (hp : π.Monic) (hi : Irreducible π) (hs : s.Monic) (hq : ∀ i, (Q i).Monic)
    (hSq : ∀ i, Squarefree (Q i)) (hc : ∀ i, IsCoprime (Q i) h) (hsH : IsCoprime s h)
    (haxis : ∀ i, ¬ π ∣ Q i) (hne : Q 0 ≠ Q 1)
    (hdeg : ∀ i, (s^2*Q i).natDegree=B)
    (hcase : (A+π.natDegree=2*d+1 ∧ h.natDegree<A+B) ∨
      (A+π.natDegree=2*d ∧ h.Monic ∧ h.natDegree=A+B+1))
    (hg : A+B=3*B+g) (hwide : A+B≤5*B) (hgap : 33554432≤g)
    (hr : π.natDegree=g/20 ∨ π.natDegree=g/20+1) (hroot : s.natDegree≤g/400) :
    |wAvg (fun a : MonicDegK K A => pairCount (B+3*g/20) π s h Q a.1 *
      ∏ i, (lambdaK ((s^2*Q i)*a.1+h):ℝ))| ≤ markedLambdaRate K B g := by
  classical
  let t := B+3*g/20
  let j := g/400
  let J := g/33554432
  let b i := Q i*s^2
  let Δ := b 1*axisD π (b 0*h)+b 0*axisD π (b 1*h)
  let Y := pairCount t π s h Q
  have hpG : 400≤g := by omega
  obtain ⟨Bad,geo⟩ := primitive_pair_geometry Q hp hi hs hq hSq hc haxis hne hdeg hcase
    hg hwide hpG hr hroot
  have dh : h.natDegree ≤ A+B+1 := by rcases hcase with H|H <;> omega
  have H := marked_class_liouville (A:=A) (B:=B) (d:=d) (g:=g) π s h Q
    hp hs hq geo.height hdeg hg hwide hgap hr hroot hi haxis hSq
    (fun i => (hc i).mul_left hsH.pow_left) dh Y (by norm_num : (0:ℝ)≤4) geo.nonneg
    geo.invariant (fun a => by rw [abs_of_nonneg (geo.nonneg _)]; exact geo.cap a)
    (fun a => Bad a.1) (fun a ha hy => by
      obtain ⟨cut,allow,P,hm,hdvd,hiso⟩ := geo.marks a ha hy
      exact ⟨cut,allow,P,fun i => (mem_monicIrredFinsetK_iff.mp (hm i)).1,
        fun i => (mem_monicIrredFinsetK_iff.mp (hm i)).2.1,
        fun i => (mem_monicIrredFinsetK_iff.mp (hm i)).2.2,hdvd,hiso⟩)
  have hr₈ : Δ.natDegree/t ≤ 8 := raw_det_marker_budget (A:=A) (π:=π) Q hdeg dh hwide hpG hr
  have hsf := (Part45t.third_squarefull_margin (K:=K) (A:=A) (B:=B) (n:=A+B)
    (g:=g) (r:=π.natDegree) (d:=d) rfl hg.symm (by rcases hcase with H|H <;> omega)).2
  have hq₂ := qK_cast_ge_two (K:=K)
  have hb := geo.bad_mass
  have hcap := geo.mean_cap
  have hjpos : 0 ≤ 4/(qK K : ℝ)^J := by positivity
  have capped := mul_le_mul_of_nonneg_left hcap hjpos
  simp only [mul_comm (s^2) (Q _)]
  apply H.trans
  calc
    _ ≤ 80/(qK K:ℝ)^J + 4*((Δ.natDegree/t:ℕ)*((qK K:ℝ)^t)⁻¹ +
        2*(squarefullError K d B (2*j)+((qK K:ℝ)^π.natDegree)⁻¹)) := by
      apply add_le_add _ hb
      change 16*4/(qK K:ℝ)^J+4/(qK K:ℝ)^J*wAvg (fun a : MonicDegK K A => Y a.1) ≤ _
      calc
        _ ≤ 16*4/(qK K:ℝ)^J + 4/(qK K:ℝ)^J*4 := add_le_add (le_refl _) capped
        _ = _ := by ring
    _ ≤ _ := by
      unfold markedLambdaRate
      dsimp only [t,j,J] at hr₈ ⊢
      gcongr <;> first | exact_mod_cast hr₈ | omega | linarith

end SuperPolyChar2.Part45r
