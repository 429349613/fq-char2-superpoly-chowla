import SuperPolyChar2.Part39wMovingLiouvilleClasses
import SuperPolyChar2.Part39xOddLeadingRows
import SuperPolyChar2.Part39pFixedShiftClasses
import SuperPolyChar2.Part39wOutputStrata

/-! # Primitive Liouville rows with lower-order or moving leading terms -/
namespace SuperPolyChar2.Part40a
open Filter Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A Char2Chowla.Part27b2D Char2Chowla.Part29b Char2Chowla.Part29c1
open SuperPolyChar2.Part32a SuperPolyChar2.Part32c SuperPolyChar2.Part32d
open SuperPolyChar2.Part34 SuperPolyChar2.Part36a SuperPolyChar2.Part36b1b SuperPolyChar2.Part37 SuperPolyChar2.Part37b
open SuperPolyChar2.Part37h SuperPolyChar2.Part39a SuperPolyChar2.Part39d
open SuperPolyChar2.Part39j SuperPolyChar2.Part39u
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (degreeLT L n) := fintypeDegreeLTK L n
noncomputable local instance (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (MonicDegK L n) := fintypeMonicDegK L n


open SuperPolyChar2.Part37f SuperPolyChar2.Part39w SuperPolyChar2.Part39x

/-- The square-divisor classes preserve the degree branch of both rows,
even when their squarefree cores and removed gcds have different degrees. -/
def RowShape (A : ℕ) (p h : Fin 2 → K[X]) : Prop :=
  (∀ i, (h i).natDegree < A+(p i).natDegree) ∨
  (∀ i, (h i).Monic ∧ (h i).natDegree = A+(p i).natDegree+1)

omit [Fintype K] in
private theorem cross_nz {p S R d u t h : Fin 2 → K[X]} {r D : K[X]}
    (hS : ∀ i, S i ≠ 0) (hD : D ≠ 0) (hp : ∀ i,p i = S i*(R i)^2)
    (hc : p 1*h 0+p 0*h 1 ≠ 0) (hu : ∀ i,d i*u i=D)
    (ht : ∀ i,(d i)^2*t i=p i*r+h i) :
    (S 1*(R 1*u 1))^2*(S 0*t 0)+(S 0*(R 0*u 0))^2*(S 1*t 1) ≠ 0 := by
  intro hz
  have hsc (i) : (S i*(R i*u i))^2=S i*p i*(u i)^2 := by rw [hp]; ring
  rw [hsc,hsc] at hz
  have hzero : S 0*S 1*D^2 * (p 1*h 0+p 0*h 1)=0 := by
    calc _ = S 0*S 1*D^2 * ((p 1*(p 0*r+h 0)+p 0*(p 1*r+h 1))-2*p 0*p 1*r) := by ring
         _ = S 0*S 1*((d 1*u 1)^2*p 1*((d 0)^2*t 0)+(d 0*u 0)^2*p 0*((d 1)^2*t 1)) := by
           rw [hu,hu,ht,ht,two_eq_zero_polyK]; ring
         _ = (d 0)^2*(d 1)^2*((S 1*p 1*(u 1)^2)*(S 0*t 0)+(S 0*p 0*(u 0)^2)*(S 1*t 1)) := by ring
         _ = 0 := by rw [hz,mul_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hS _) (hS _)) (pow_ne_zero _ hD)) hc hzero

private theorem class_mu_bound {n : ℕ} (p S R u t : Fin 2 → K[X]) (hp : ∀ i,p i=S i*(R i)^2)
    (hs : ∀ i, Squarefree (S i)) (hc : ∀ i, IsCoprime (S i) (t i)) :
    |affineMuCorrK (fun i => p i*(u i)^2) t n| ≤
    |wAvg (dilCorrIntegrandK (fun i => S i*(R i*u i)) (fun i => S i*t i) n)| := by
  let f (i : Fin 2) (x : degreeLT K n) := muK ((p i*(u i)^2)*(monicOfDegLT n x).1+t i)
  let g (i : Fin 2) (x : degreeLT K n) := muK ((S i*(R i*u i))^2*(monicOfDegLT n x).1+S i*t i)
  have h1 (i : Fin 2) (x : degreeLT K n) : f i x = muK (S i)*g i x :=
    (mobius_frob_freeze_identity_Fq (show p i*(u i)^2=S i*(R i*u i)^2 by rw [hp];ring)
      (hs i) (hc i) (monicOfDegLT n x).1).1
  have hh := weighted_product_le_of_class_factors (X := degreeLT K n) (fun _ => 1) f g
    (fun i => muK (S i)) _ (fun _ => abs_muK_le_one _) h1 (le_refl _)
  simp only [one_mul,f,g] at hh
  have he := (monicOfDegLT (K := K) n).sum_comp (fun F =>
    ((∏ i,muK ((p i*(u i)^2)*F.1+t i) : ℤ) : ℝ))
  rw [he,card_degreeLTK,Nat.cast_pow] at hh
  simpa only [affineMuCorrK,Int.cast_sum,one_div_mul_eq_div,wAvg,dilCorrIntegrandK,card_degreeLTK,Nat.cast_pow] using hh

set_option maxHeartbeats 700000 in
theorem affine_head_sqrt :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1≤B → B≤A/(40000*(effectiveRows K 2+1)) →
      ∀ p h S R d : Fin 2 → K[X], (∀ i,p i=S i*(R i)^2) → (∀ i,(S i).Monic) →
      (∀ i,Squarefree (S i)) → (∀ i,(R i).Monic) → (∀ i,(R i).natDegree ≤ classCut K A) →
      (∀ i,(p i).natDegree ≤ B) → (∀ i,IsCoprime (p i) (h i)) → RowShape A p h →
      p 1*h 0+p 0*h 1 ≠ 0 → (∀ i,(d i).Monic) → (∀ i,(d i).natDegree ≤ classCut K A) →
      |affineHeadClass p h d A| ≤ Real.exp (-c*Real.sqrt A) := by
  classical
  let s := effectiveRows K 2
  obtain ⟨v,hv,hoddrows⟩ := odd_leading_rows_linear_Fq (K:=K) 2 (by decide)
  obtain ⟨z,hz,hpair⟩ := moving_dilated_pair_sqrt (K:=K)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hpair.and hoddrows)
  let w:=min v z
  have hw : 0<w := lt_min hv hz
  refine ⟨w/2,by positivity,?_⟩
  filter_upwards [cut_bounds (K:=K),eventually_ge_atTop (2*T+6)] with A hcut hA
  intro B hB1 hB p h S R d hp hSm hSf hRm hR hpB hcop hshape hcross hd hj
  let J := classCut K A
  let D := tupleLcmK d
  let n := A-2*D.natDegree
  have hDm : D.Monic := lcmModK_monic d
  have hD : D.natDegree≤2*J := (natDegree_lcmModK_le_sum hd).trans
    ((Finset.sum_le_sum (fun i _ => hj i)).trans_eq (by simp [J]))
  have cut := hcut.2.2 B D.natDegree hB hD
  change A/2 ≤ n ∧ B+2*J ≤ n/(10000*(s+1)) ∧ 2*J≤4*witnessRadius s n at cut
  have hDn : 2*D.natDegree ≤ A := by have := cut.1; dsimp only [n] at this; omega

  obtain ⟨hmove,hodd⟩ := hT n (by omega)
  have hn : 0<n := by omega
  have hsqrt : Real.sqrt A ≤ 2*Real.sqrt n := by
    have hh := Real.sqrt_le_sqrt (by exact_mod_cast (show A≤4*n by omega) : (A:ℝ)≤4*(n:ℝ))
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)] at hh; norm_num at hh; exact hh
  have hE (c : ℝ) (hwc : w ≤ c) : Real.exp (-c*Real.sqrt n) ≤ Real.exp (-(w/2)*Real.sqrt A) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hwc (Real.sqrt_nonneg n)
    nlinarith only [this, mul_le_mul_of_nonneg_left hsqrt hw.le]
  have hpm (i) : (p i).Monic := (hp i) ▸ (hSm i).mul ((hRm i).pow 2)
  unfold affineHeadClass
  split_ifs with hsol
  · let r := hsol.choose %ₘ D^2
    let u (i : Fin 2) := D /ₘ d i
    let t (i : Fin 2) := (p i*r+h i) /ₘ (d i)^2
    have hdiv : D^2 ∣ hsol.choose-r :=
      ⟨hsol.choose /ₘ D^2, by dsimp [r]; linear_combination (Polynomial.modByMonic_add_div hsol.choose (D^2)).symm⟩
    have hfit (i) : (d i)^2 ∣ p i*r+h i := by
      rw [show p i*r+h i=(p i*hsol.choose+h i)-p i*(hsol.choose-r) by ring]
      exact dvd_sub (hsol.choose_spec i) (dvd_mul_of_dvd_right
        (dvd_trans (pow_dvd_pow_of_dvd (dvd_lcmModK (hd i)) 2) hdiv) _)
    have hu (i) : d i*u i=D := by
      have e := Polynomial.modByMonic_add_div D (d i)
      rwa [(Polynomial.modByMonic_eq_zero_iff_dvd (hd i)).mpr (dvd_lcmModK (hd i)),zero_add] at e
    have ht (i) : (d i)^2*t i=p i*r+h i := by
      have e := Polynomial.modByMonic_add_div (p i*r+h i) ((d i)^2)
      rwa [(Polynomial.modByMonic_eq_zero_iff_dvd ((hd i).pow 2)).mpr (hfit i),zero_add] at e
    have huM (i) : (u i).Monic := Polynomial.Monic.of_mul_monic_left (hd i) ((hu i).symm ▸ hDm)
    have huD (i) : (d i).natDegree + (u i).natDegree = D.natDegree := by
      have h := congrArg Polynomial.natDegree (hu i)
      rwa [Polynomial.natDegree_mul (hd i).ne_zero (huM i).ne_zero] at h
    have hrD : r.natDegree ≤ 2*D.natDegree := by
      by_cases h : r=0
      · simp [h]
      · have hlt := Polynomial.degree_modByMonic_lt hsol.choose (hDm.pow 2)
        change r.degree < (D^2).degree at hlt
        rw [Polynomial.degree_eq_natDegree h,Polynomial.degree_eq_natDegree (hDm.pow 2).ne_zero] at hlt
        have hlt' : r.natDegree < (D^2).natDegree := by exact_mod_cast hlt
        rw [hDm.natDegree_pow] at hlt'; omega

    let C := fun i => S i*(R i*u i)
    let a := fun i => S i*t i
    have hped (i) : (p i).natDegree=(S i).natDegree+2*(R i).natDegree := by
      rw [hp,Polynomial.natDegree_mul (hSm i).ne_zero ((hRm i).pow 2).ne_zero, Polynomial.natDegree_pow]
    have hCm (i) : (C i).Monic := (hSm i).mul ((hRm i).mul (huM i))
    have hCd (i) : (C i).natDegree=(S i).natDegree+(R i).natDegree+(u i).natDegree := by
      dsimp [C]; rw [Polynomial.natDegree_mul (hSm i).ne_zero ((hRm i).mul (huM i)).ne_zero,
        Polynomial.natDegree_mul (hRm i).ne_zero (huM i).ne_zero]; omega
    have hCB (i) : (C i).natDegree ≤ B+2*J := by
      have := hped i; have := huD i; have := hpB i; rw [hCd]; omega
    have hSt (i) : IsCoprime (S i) (t i) := by
      obtain ⟨v,w,hw⟩ := hcop i
      have hc' : IsCoprime (p i) (t i) := ⟨v-w*r,w*(d i)^2,by linear_combination hw+w*ht i⟩
      rw [hp] at hc'; exact hc'.of_mul_left_left
    have hdet : (C 1)^2*a 0+(C 0)^2*a 1 ≠ 0 :=
      cross_nz (fun i => (hSm i).ne_zero) hDm.ne_zero hp hcross hu ht
    have hlarge (π : K[X]) (hπ : π ≠ 0) (hπd : π.natDegree≤4*witnessRadius s n)
        (F : MonicDegK K n) (i) (P : K[X]) (hi : Irreducible P) (hpd : 4*witnessRadius s n<P.natDegree)
        (hdiv : P ∣ rows π C a F.1 i) : ¬ P ∣ C i := by
      have hhC : u i*S i*R i=C i := by dsimp [C]; ring
      rw [← hhC]
      apply not_dvd_class_slope_of_large_dil_conductor (S := S i) (R := R i) (h := u i)
        (u := t i) hπ (hSf i) (hRm i).ne_zero (huM i).ne_zero (hSt i) hπd _ _ hi hpd F.1
      · change P ∣ axisD π ((C i)^2*F.1+S i*t i) at hdiv
        simpa only [hhC] using hdiv
      · have hhJ : J ≤ 2*J := by omega
        exact (hR i).trans (hhJ.trans cut.2.2)
      · exact (Nat.le.intro (by simpa [Nat.add_comm] using huD i)).trans (hD.trans cut.2.2)
    change |affineMuCorrK (fun i => p i*(u i)^2) t n| ≤ _
    apply (class_mu_bound p S R u t hp hSf hSt).trans
    rcases hshape with hlo | hhi
    · apply le_trans _ (hE v (min_le_left ..))
      apply hodd (B+2*J) (by omega) cut.2.1 C a hCm hCB
      · intro i
        by_cases ht0 : t i=0
        · simp only [a,ht0,mul_zero,Polynomial.natDegree_zero];omega
        have htd := congrArg Polynomial.natDegree (ht i)
        rw [Polynomial.natDegree_mul ((hd i).pow 2).ne_zero ht0, (hd i).natDegree_pow] at htd
        have hrd : r.natDegree < A := by have := cut.1;dsimp [n] at *;omega
        have hnum := (Polynomial.natDegree_add_le (p i*r) (h i)).trans_lt
          (max_lt (Polynomial.natDegree_mul_le.trans_lt (by omega)) (hlo i))
        dsimp only [a]
        rw [Polynomial.natDegree_mul (hSm i).ne_zero ht0,hCd]
        have := hped i; have := huD i; dsimp only [n]; omega
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact hdet
        · change C 0^2*a 1 + C 1^2*a 0 ≠ 0
          rw [add_comm]; exact hdet
        · exact (hij rfl).elim
      · intro π hπ i F P _ hi hpd hdiv
        have hm := mem_monicIrredFinsetK_iff.mp hπ
        exact hlarge π hm.1.ne_zero (by rw [hm.2.2];change witnessRadius s n ≤ 4*witnessRadius s n;omega) F i P hi hpd hdiv
    · apply le_trans _ (hE z (min_le_right ..))
      have hnum (i) : (p i*r+h i).Monic ∧ (p i*r+h i).natDegree=A+(p i).natDegree+1 := by
        rw [add_comm]
        apply monic_add_shift_of_lt (hhi i).1 (hhi i).2
        apply Polynomial.natDegree_mul_le.trans_lt
        have := cut.1; dsimp only [n] at *;omega
      have htM (i) : (t i).Monic := Polynomial.Monic.of_mul_monic_left ((hd i).pow 2) ((ht i).symm ▸ (hnum i).1)
      apply hmove (B+2*J) cut.2.1 C a hCm hCB (fun i => (hSm i).mul (htM i)) _ hdet
      · intro π hπ F i P hi hpd hdiv
        have hm := mem_monicIrredFinsetK_iff.mp hπ
        exact hlarge π hm.1.ne_zero (by rw [hm.2.2];change witnessRadius s n-1 ≤ 4*witnessRadius s n;omega) F i P hi hpd hdiv
      · intro i
        have htd := congrArg Polynomial.natDegree (ht i)
        rw [Polynomial.natDegree_mul ((hd i).pow 2).ne_zero (htM i).ne_zero,(hd i).natDegree_pow,(hnum i).2] at htd
        dsimp only [a];rw [Polynomial.natDegree_mul (hSm i).ne_zero (htM i).ne_zero,hCd]
        have := hped i;have := huD i;dsimp only [n];omega
  · exact (abs_zero.le).trans (Real.exp_pos _).le

/-- Unconditional two-row Liouville cancellation for primitive affine data
with either uniform leading-degree shape. -/
theorem primitive_liouville_pair_sqrt :
    ∃ v : ℝ, 0<v ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1≤B → B≤A/(40000*(effectiveRows K 2+1)) →
      ∀ p h S R : Fin 2 → K[X], (∀ i,p i=S i*(R i)^2) → (∀ i,(S i).Monic) →
      (∀ i,Squarefree (S i)) → (∀ i,(R i).Monic) → (∀ i,(R i).natDegree ≤ classCut K A) →
      (∀ i,(p i).natDegree ≤ B) → (∀ i,IsCoprime (p i) (h i)) → RowShape A p h →
      p 1*h 0+p 0*h 1 ≠ 0 →
      |wAvg (fun F : MonicDegK K A => ((∏ i, lambdaK (p i*F.1+h i):ℤ):ℝ))| ≤
        Real.exp (-v*Real.sqrt A) := by
  classical
  let s := effectiveRows K 2
  let L := 4000*((s:ℝ)+1)
  have hL : 0<L := by dsimp [L]; positivity
  let b := Real.log 2/L
  have hb : 0<b := div_pos (by positivity) hL
  obtain ⟨c,hc,hhead⟩ := affine_head_sqrt (K:=K)
  obtain ⟨C,hC,transf⟩ := Part37i.lambda_mean_of_head_bound_at_cut (K:=K) 2 (by decide)
  let v := min c b
  have hv : 0<v := lt_min hc hb
  obtain ⟨T,hT⟩ := exists_nat_gt (C+16)
  refine ⟨v/2,by positivity,?_⟩
  filter_upwards [hhead,cut_bounds (K:=K), eventually_ge_atTop 8, eventually_ge_atTop T,
    absorb_polynomial (P:=1) hv] with A hheadA hcut h8 hAT habs
  intro B hB1 hB p h S R hp hSm hSf hRm hR hpB hcP hshape hx
  let J := classCut K A
  let X := Real.exp (-v*Real.sqrt A)
  have hX : 0<X := Real.exp_pos _
  have hJ : 8*J≤A := hcut.1
  have hB4 : 4*B ≤ A := by
    have hc₄ : 4 ≤ 40000*(s+1) := by omega
    change B≤A/(40000*(s+1)) at hB
    have h := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0<40000) (Nat.succ_pos s))).mp hB
    exact (Nat.mul_le_mul_right B hc₄).trans (by simpa [Nat.mul_comm] using h)

  have hμ : ∀ d ∈ Fintype.piFinset (fun _ : Fin 2 => monicDegLeFinsetK K J),
      |affineHeadClass p h d A| ≤ Real.exp (-c*Real.sqrt A) := by
    intro d hd
    have hd' i := mem_monicDegLeFinsetK.mp (Fintype.mem_piFinset.mp hd i)
    exact hheadA B hB1 hB p h S R d hp hSm hSf hRm hR hpB hcP hshape hx
      (fun i => (hd' i).1) (fun i => (hd' i).2)
  have hhd (i) : (h i).natDegree ≤ A+B+1 := by
    have := hpB i
    rcases hshape with hlo|hhi
    · have := hlo i; omega
    · have := (hhi i).2; omega
  have hit := transf (A:=A) (B:=B) (J:=J) p h (Real.exp_pos _).le
    (by omega) (by omega) (fun i => (hp i) ▸ (hSm i).mul ((hRm i).pow 2))
    hpB hcP hhd (by omega) (by omega) hμ
  simp only [Nat.cast_ofNat] at hit
  rw [wAvg, card_monicDegK, Nat.cast_pow]
  have hrow : Real.exp (-c*Real.sqrt A) ≤ X :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (Real.sqrt_nonneg _))
  have htail : ((qK K:ℝ)^J)⁻¹ ≤ X := by
    refine (inv_anti₀ (pow_pos (by norm_num : (0:ℝ)<2) _) (pow_le_pow_left₀
      (by norm_num : (0:ℝ)≤2) (qK_cast_ge_two (K:=K)) _)).trans ?_
    rw [← zpow_natCast, ← zpow_neg, ← Real.rpow_intCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    apply Real.exp_le_exp.mpr
    have hroot : Real.sqrt A ≤ L*J := hcut.2.1
    have hmul := mul_le_mul_of_nonneg_left hroot hb.le
    rw [show b*(L*J)=Real.log 2*J by dsimp [b]; field_simp] at hmul
    have hmin := mul_le_mul_of_nonneg_right (show v ≤ b from min_le_right ..) (Real.sqrt_nonneg A)
    push_cast
    linarith
  have hfactor : C+16 ≤ (A:ℝ) := hT.le.trans (by exact_mod_cast hAT)
  refine hit.trans ?_
  calc _ ≤ X*C + 8*2*X := add_le_add (mul_le_mul_of_nonneg_right hrow hC.le)
            (mul_le_mul_of_nonneg_left htail (by norm_num))
    _ = (C+16)*X := by ring
    _ ≤ (A:ℝ)*X := mul_le_mul_of_nonneg_right hfactor hX.le
    _ ≤ _ := by simpa only [pow_one] using habs

/-- Removing the whole gcd only multiplies each Liouville value by a
constant. The two resulting primitive rows can have different degrees;
their lower-order or moving shape is preserved exactly. -/
theorem liouville_pair_of_shape_sqrt :
    ∃ v : ℝ, 0<v ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1≤B → B≤A/(40000*(effectiveRows K 2+1)) →
      ∀ b z : Fin 2 → K[X], (∀ i,(b i).Monic) → (∀ i,(b i).natDegree≤B) →
      RowShape A b z → b 1*z 0+b 0*z 1≠0 →
      (∀ i, ¬∃ d:K[X], d.Monic ∧ classCut K A < d.natDegree ∧ d^2 ∣ b i) →
      |wAvg (fun F : MonicDegK K A => ((∏ i,lambdaK (b i*F.1+z i):ℤ):ℝ))| ≤
        Real.exp (-v*Real.sqrt A) := by
  classical
  obtain ⟨v,hv,H⟩ := primitive_liouville_pair_sqrt (K:=K)
  refine ⟨v,hv,?_⟩
  filter_upwards [H,eventually_ge_atTop 1] with A hh hA
  intro B hB hlin b z hbm hbdeg hz hcross hkeep
  choose g e t S R hgm hem hb hzt hcop hSm hS hRm he hR using fun i =>
    Part39p.fixed_shift_class_factors (h:=z i) (hbm i) (classCut K A) (hkeep i)
  have hbd (i) : (b i).natDegree=(g i).natDegree+(e i).natDegree := by
    rw [hb,Polynomial.natDegree_mul (hgm i).ne_zero (hem i).ne_zero]
  have hed (i) : (e i).natDegree ≤ B := by have := hbd i;have := hbdeg i;omega
  have hshape : RowShape A e t := by
    rcases hz with hlow|hhigh
    · left;intro i
      by_cases h0 : t i=0
      · simp only [h0,Polynomial.natDegree_zero];omega
      have hi := hlow i
      rw [hzt i,Polynomial.natDegree_mul (hgm i).ne_zero h0,hbd i] at hi;omega
    · right;intro i
      have hm := Polynomial.Monic.of_mul_monic_left (hgm i) ((hzt i) ▸ (hhigh i).1)
      have hi := (hhigh i).2
      rw [hzt i,Polynomial.natDegree_mul (hgm i).ne_zero hm.ne_zero,hbd i] at hi
      exact ⟨hm,by omega⟩
  have hx : e 1*t 0+e 0*t 1 ≠ 0 := by
    intro h0;apply hcross
    rw [hb,hb,hzt,hzt]
    calc _ = g 1*g 0*(e 1*t 0+e 0*t 1) := by ring
         _ = 0 := by rw [h0,mul_zero]
  have hprim := hh B hB hlin e t S R he hSm hS hRm hR hed hcop hshape hx
  have hf (i) (F : MonicDegK K A) : lambdaK (b i*F.1+z i) = lambdaK (g i)*lambdaK (e i*F.1+t i) := by
    rw [show b i*F.1+z i = g i*(e i*F.1+t i) by rw [hb,hzt];ring,lambdaK_mul]
  simpa only [wAvg,one_mul] using weighted_product_le_of_class_factors (X := MonicDegK K A) (fun _ => 1)
    (fun i F => lambdaK (b i*F.1+z i)) (fun i F => lambdaK (e i*F.1+t i))
    (fun i => lambdaK (g i)) _ (fun i => by unfold lambdaK;split_ifs <;> simp [abs_pow]) hf
    (by simpa only [wAvg,one_mul] using hprim)

omit [Field K] [CharP K 2] in
theorem classCut_on_half_interval :
    ∀ᶠ A : ℕ in atTop, ∀ n : ℕ, A ≤ 2*n → A.sqrt.sqrt ≤ classCut K n := by
  let C : ℕ := 8000*(effectiveRows K 2+1)
  have hc : 0<C := by dsimp [C]; positivity
  obtain ⟨T,hT⟩ := eventually_atTop.1 (cut_bounds (K:=K))
  filter_upwards [eventually_ge_atTop (2*T+((C^2)^2))] with A hA
  intro n hn
  have h := hT n (by omega)
  have hC : C ≤ A.sqrt.sqrt := Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr (by omega))
  have hi : (A.sqrt:ℝ) ≤ Real.sqrt A :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.sqrt_le' A)
  have hq : (A.sqrt.sqrt:ℝ)^2 ≤ Real.sqrt A :=
    (show (A.sqrt.sqrt:ℝ)^2 ≤ A.sqrt by exact_mod_cast Nat.sqrt_le' A.sqrt).trans hi
  have hr := Real.sqrt_le_sqrt (by exact_mod_cast (show A≤4*n by omega) : (A:ℝ) ≤ 4*(n:ℝ))
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4)] at hr;norm_num at hr
  have hx : (C:ℝ)*(A.sqrt.sqrt:ℝ) ≤ (C:ℝ)*(classCut K n:ℝ) := calc
    _ ≤ (A.sqrt.sqrt:ℝ)^2 := by rw [sq];gcongr
    _ ≤ Real.sqrt A := hq
    _ ≤ 2*Real.sqrt n := hr
    _ ≤ _ := by
      have hcR : (C:ℝ) = 8000*((effectiveRows K 2:ℝ)+1) := by dsimp [C];push_cast;ring
      rw [hcR]
      have hroot := h.2.1
      linarith
  exact Nat.le_of_mul_le_mul_left (by exact_mod_cast hx : C*A.sqrt.sqrt ≤ C*classCut K n) hc

/-- Off-diagonal estimate on an occupied common output layer, in the precise
coordinates of the bilinear layer inequality. It applies uniformly to nonzero shifts. -/
theorem lambda_output_layer_of_cut (U : ℕ → ℕ)
    (hU : ∀ᶠ A : ℕ in atTop, ∀ n : ℕ, A ≤ 2*n → U A ≤ classCut K n) :
    ∃ v : ℝ, 0<v ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1≤B → B≤A/(80000*(effectiveRows K 2+1)) →
      ∀ h : K[X], h≠0 → ∀ s ≤ A/2, ∀ u : K, u≠0 →
      ∀ i j : MonicDegK K B, i≠j →
      (¬ ∃ d : K[X], d.Monic ∧ U A<d.natDegree ∧ d^2∣i.1) →
      (¬ ∃ d : K[X], d.Monic ∧ U A<d.natDegree ∧ d^2∣j.1) →
      ∀ a₀ : MonicDegK K A, inOutputLayer i.1 h A B s u a₀.1 → inOutputLayer j.1 h A B s u a₀.1 →
      |wAvg (fun G : MonicDegK K (A-s) =>
        let x := a₀.1+Polynomial.C u*(G.1-X^(A-s))
        (lambdaK (i.1*x+h):ℝ)*(lambdaK (j.1*x+h):ℝ))| ≤ Real.exp (-v*Real.sqrt A) := by
  classical
  obtain ⟨v,hv,H⟩ := liouville_pair_of_shape_sqrt (K:=K)
  obtain ⟨T,hT⟩ := eventually_atTop.1 H
  refine ⟨v/2,by positivity,?_⟩
  filter_upwards [hU,eventually_ge_atTop (2*T+4)] with A hh hA
  intro B hB hcap h hnz s hs u hu i j hij hki hkj a₀ hi hj
  let n := A-s
  let p : Fin 2 → K[X] := ![i.1,j.1]
  let z := fun l => recenteredShift u a₀.1 (p l) h n
  have hn : A ≤ 2*n := by dsimp [n];omega
  have hpos : 0<n := by omega
  have hscale : B≤n/(40000*(effectiveRows K 2+1)) := by
    have hmul := (Nat.le_div_iff_mul_le (by positivity : 0<80000*(effectiveRows K 2+1))).mp hcap
    apply (Nat.le_div_iff_mul_le (by positivity : 0<40000*(effectiveRows K 2+1))).mpr
    rw [show B*(80000*(effectiveRows K 2+1))=2*(B*(40000*(effectiveRows K 2+1))) by ring] at hmul
    omega
  have hpM (l : Fin 2) : (p l).Monic := by fin_cases l;exact i.2.1;exact j.2.1
  have hpB (l : Fin 2) : (p l).natDegree=B := by fin_cases l;exact i.2.2;exact j.2.2
  have hlayer (l : Fin 2) : inOutputLayer (p l) h A B s u a₀.1 := by fin_cases l;exact hi;exact hj
  have hsh : RowShape n p z := by
    left;intro l
    have hl := (recentered_offset hu (hpM l) (hpB l) (by omega : s≤A) (hlayer l)).1
    change (z l).degree < (↑(n+B) : WithBot ℕ) at hl
    by_cases hz : z l=0
    · rw [hz,Polynomial.natDegree_zero];omega
    · rw [Polynomial.degree_eq_natDegree hz] at hl
      rw [hpB]; exact_mod_cast hl
  have hx : p 1*z 0+p 0*z 1≠0 := by
    dsimp only [z]
    rw [recenteredShift_cross]
    exact mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hu))
      (fun e => hij (Subtype.ext ((add_eq_zero_iff_eq_polyK.mp e).symm)))) hnz
  have hk (l : Fin 2) : ¬∃ d:K[X],d.Monic ∧ classCut K n < d.natDegree ∧ d^2 ∣ p l := by
    rintro ⟨d,hm,hj',hd⟩
    have hd' := (hh n hn).trans_lt hj'
    fin_cases l
    · exact hki ⟨d,hm,hd',hd⟩
    · exact hkj ⟨d,hm,hd',hd⟩
  have hbnd := hT n (by omega) B hB hscale p z hpM (fun l => (hpB l).le) hsh hx hk
  have hsum (G : MonicDegK K n) :
      (lambdaK (i.1*(a₀.1+C u*(G.1-X^n))+h):ℝ) *
        (lambdaK (j.1*(a₀.1+C u*(G.1-X^n))+h):ℝ) =
        ((∏ l, lambdaK (p l*G.1+z l):ℤ):ℝ) := by
    rw [lambda_recenteredShift hu,lambda_recenteredShift hu,Fin.prod_univ_two,Int.cast_mul];rfl
  change |wAvg (fun G : MonicDegK K n => (lambdaK (i.1*(a₀.1+C u*(G.1-X^n))+h):ℝ) *
      (lambdaK (j.1*(a₀.1+C u*(G.1-X^n))+h):ℝ))| ≤ _
  simp_rw [hsum]
  refine hbnd.trans (Real.exp_le_exp.mpr ?_)
  have hr := Real.sqrt_le_sqrt (by exact_mod_cast (show A≤4*n by omega) : (A:ℝ)≤4*(n:ℝ))
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4)] at hr; norm_num at hr
  nlinarith only [mul_le_mul_of_nonneg_left hr hv.le]

theorem lambda_output_layer_hoff :
    ∃ v : ℝ, 0<v ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1≤B → B≤A/(80000*(effectiveRows K 2+1)) →
      ∀ h : K[X], h≠0 → ∀ s ≤ A/2, ∀ u : K, u≠0 →
      ∀ i j : MonicDegK K B, i≠j →
      (¬ ∃ d : K[X], d.Monic ∧ A.sqrt.sqrt<d.natDegree ∧ d^2∣i.1) →
      (¬ ∃ d : K[X], d.Monic ∧ A.sqrt.sqrt<d.natDegree ∧ d^2∣j.1) →
      ∀ a₀ : MonicDegK K A, inOutputLayer i.1 h A B s u a₀.1 → inOutputLayer j.1 h A B s u a₀.1 →
      |wAvg (fun G : MonicDegK K (A-s) =>
        let x := a₀.1+Polynomial.C u*(G.1-X^(A-s))
        (lambdaK (i.1*x+h):ℝ)*(lambdaK (j.1*x+h):ℝ))| ≤ Real.exp (-v*Real.sqrt A) :=
  lambda_output_layer_of_cut (fun A => A.sqrt.sqrt) classCut_on_half_interval

omit [Field K] [CharP K 2] in
/-- One cutoff works simultaneously on every interval of at least half
the original dimension. The parity correction in the radius costs at most one. -/
theorem classCut_half_le_on_interval :
    ∀ᶠ A : ℕ in atTop, ∀ n : ℕ, A ≤ 2*n → classCut K A / 2 ≤ classCut K n := by
  let D := 2000 * (effectiveRows K 2 + 1)
  have hD : 0<D := by dsimp [D]; positivity
  filter_upwards [eventually_ge_atTop (4*D^2+4)] with A hA
  intro n hn
  let y := (n/2).sqrt / D
  have hy : 1 ≤ y := by
    apply (Nat.le_div_iff_mul_le hD).mpr
    simpa only [one_mul] using (Nat.le_sqrt'.mpr (by omega : D^2 ≤ n/2))
  have hylt : (n/2).sqrt < (y+1)*D := by
    rw [mul_comm];exact Nat.lt_mul_div_succ _ hD
  have hnlt : n/2 < ((y+1)*D)^2 := by
    by_contra! hh
    exact (Nat.not_le_of_gt hylt) (Nat.le_sqrt'.mpr hh)
  have hsq : 2*(y+1)^2 ≤ (2*y+1)^2 := by nlinarith [Nat.mul_self_le_mul_self hy]
  have hcomp : 2*((y+1)*D)^2 ≤ ((2*y+1)*D)^2 := by
    simpa only [mul_pow,mul_assoc] using Nat.mul_le_mul_right (D^2) hsq
  have hlt : (A/2).sqrt < (2*y+1)*D := Nat.sqrt_lt'.mpr (by omega)
  have hquot : (A/2).sqrt / D ≤ 2*y := by
    have he : (A/2).sqrt / D < 2*y+1 := (Nat.div_lt_iff_lt_mul hD).mpr hlt
    omega
  change (2*((A/2).sqrt / D)+(A/2+1)%2)/2 ≤ 2*y+(n/2+1)%2
  omega

theorem lambda_output_layer_hoff_half_cut :
    ∃ v : ℝ, 0<v ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1≤B → B≤A/(80000*(effectiveRows K 2+1)) →
      ∀ h : K[X], h≠0 → ∀ s ≤ A/2, ∀ u : K, u≠0 →
      ∀ i j : MonicDegK K B, i≠j →
      (¬ ∃ d : K[X], d.Monic ∧ classCut K A/2<d.natDegree ∧ d^2∣i.1) →
      (¬ ∃ d : K[X], d.Monic ∧ classCut K A/2<d.natDegree ∧ d^2∣j.1) →
      ∀ a₀ : MonicDegK K A, inOutputLayer i.1 h A B s u a₀.1 → inOutputLayer j.1 h A B s u a₀.1 →
      |wAvg (fun G : MonicDegK K (A-s) =>
        let x := a₀.1+Polynomial.C u*(G.1-X^(A-s))
        (lambdaK (i.1*x+h):ℝ)*(lambdaK (j.1*x+h):ℝ))| ≤ Real.exp (-v*Real.sqrt A) :=
  lambda_output_layer_of_cut (fun A => classCut K A/2) classCut_half_le_on_interval

/-- Distinct retained slopes at every monic moving target of degree one
above the product, including slopes with an arbitrary gcd with the target. -/
theorem lambda_moving_hoff_half_cut :
    ∃ v : ℝ, 0<v ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1≤B → B≤A/(40000*(effectiveRows K 2+1)) →
      ∀ N : MonicDegK K (A+B+1), ∀ i j : MonicDegK K B, i≠j →
      (¬ ∃ d : K[X], d.Monic ∧ classCut K A/2<d.natDegree ∧ d^2∣i.1) →
      (¬ ∃ d : K[X], d.Monic ∧ classCut K A/2<d.natDegree ∧ d^2∣j.1) →
      |wAvg (fun F : MonicDegK K A => (lambdaK (i.1*F.1+N.1):ℝ) * (lambdaK (j.1*F.1+N.1):ℝ))| ≤
        Real.exp (-v*Real.sqrt A) := by
  obtain ⟨v,hv,H⟩ := liouville_pair_of_shape_sqrt (K:=K)
  refine ⟨v,hv,?_⟩
  filter_upwards [H] with A hh
  intro B hB hlin N i j hij hi hj
  let p : Fin 2 → K[X] := ![i.1,j.1]
  have hpM (l : Fin 2) : (p l).Monic := by fin_cases l;exact i.2.1;exact j.2.1
  have hpB (l : Fin 2) : (p l).natDegree=B := by fin_cases l;exact i.2.2;exact j.2.2
  have hsh : RowShape A p (fun _ => N.1) := Or.inr (fun l => ⟨N.2.1,(hpB l).symm ▸ N.2.2⟩)
  have hcross : p 1*N.1+p 0*N.1≠0 := by
    rw [← add_mul]
    exact mul_ne_zero (fun he => hij (Subtype.ext ((add_eq_zero_iff_eq_polyK.mp he).symm))) N.2.1.ne_zero
  have hk (l : Fin 2) : ¬ ∃ d:K[X], d.Monic ∧ classCut K A<d.natDegree ∧ d^2∣p l := by
    rintro ⟨d,hm,ht,hd⟩
    have hlt := (Nat.div_le_self (classCut K A) 2).trans_lt ht
    fin_cases l
    · exact hi ⟨d,hm,hlt,hd⟩
    · exact hj ⟨d,hm,hlt,hd⟩
  simpa only [Fin.prod_univ_two,Int.cast_mul,p,Matrix.cons_val_zero,Matrix.cons_val_one] using
    hh B hB hlin p (fun _ => N.1) hpM (fun l => (hpB l).le) hsh hcross hk

end SuperPolyChar2.Part40a
