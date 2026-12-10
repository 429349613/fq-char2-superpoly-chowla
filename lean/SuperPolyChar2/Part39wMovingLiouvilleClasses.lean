import SuperPolyChar2.Part39uMovingPair
import SuperPolyChar2.Part37fAffineHeadCRT
import SuperPolyChar2.Part37bSquareTails
import SuperPolyChar2.Part39eLinearTypeII
import SuperPolyChar2.Part37iSemiprimeLiouville

/-! # Square-class cancellation for prime slopes and a moving Liouville shift -/

namespace SuperPolyChar2.Part39w

open Filter Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b2A Char2Chowla.Part27b2D Char2Chowla.Part29b Char2Chowla.Part29c1
open SuperPolyChar2.Part32a SuperPolyChar2.Part32c SuperPolyChar2.Part32d
open SuperPolyChar2.Part34 SuperPolyChar2.Part36a SuperPolyChar2.Part36b1b SuperPolyChar2.Part37 SuperPolyChar2.Part37b
open SuperPolyChar2.Part37h SuperPolyChar2.Part39a SuperPolyChar2.Part39d
open SuperPolyChar2.Part39j SuperPolyChar2.Part39u
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance part39wMovingLiouvilleClassesInst1 (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (degreeLT L n) := fintypeDegreeLTK L n
noncomputable local instance part39wMovingLiouvilleClassesInst2 (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (MonicDegK L n) := fintypeMonicDegK L n

/-- The cutoff is taken at half the original degree, so it fits the local unit
condition at every degree reached by the two square divisions. -/
def classCut (K : Type*) [Fintype K] (A : ℕ) := witnessRadius (effectiveRows K 2) (A/2)

private theorem sqrt_of_half_le {n A : ℕ} (hA : 2 ≤ A) (h : A/2 ≤ n) :
    Real.sqrt A ≤ 2*Real.sqrt n := by
  have hh := Real.sqrt_le_sqrt (by exact_mod_cast (show A ≤ 4*n by omega) : (A:ℝ) ≤ 4*(n:ℝ))
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4)] at hh
  norm_num at hh
  exact hh

omit [Field K] [CharP K 2] in
theorem cut_bounds :
    ∀ᶠ A : ℕ in atTop, let s := effectiveRows K 2; let J := classCut K A
      8*J ≤ A ∧ Real.sqrt A ≤ (4000*((s:ℝ)+1))*J ∧
      ∀ B δ : ℕ, B≤A/(40000*(s+1)) → δ ≤ 2*J →
        A/2 ≤ A-2*δ ∧ B+2*J ≤ (A-2*δ)/(10000*(s+1)) ∧
        2*J ≤ 4*witnessRadius s (A-2*δ) := by
  let s := effectiveRows K 2
  let cap := 10000*(s+1)
  have hcap : 0<cap := by dsimp [cap]; omega
  obtain ⟨N₀,hN⟩ := eventually_atTop.1 (witnessRadius_eventually s 8)
  filter_upwards [eventually_ge_atTop (2*N₀+4)] with A hA
  let J := classCut K A
  obtain ⟨hJ,hJsq,hroot⟩ := hN (A/2) (by omega)
  change 8 ≤ J at hJ
  change cap*J^2 ≤ A/2 at hJsq
  have h4 : 4*J ≤ J^2 := by nlinarith only [Nat.mul_le_mul_right J hJ]
  have hJ8 : 8*(J*cap) ≤ A := by
    have hh := (Nat.mul_le_mul_left cap h4).trans hJsq
    rw [show cap*(4*J)=4*(J*cap) by ring] at hh
    omega
  have hJ1 : J ≤ J*cap := by simpa using Nat.mul_le_mul_left J hcap
  refine ⟨by omega,?_,?_⟩
  · have hh := (sqrt_of_half_le (n := A/2) (by omega : 2≤A) (le_refl _)).trans
        (mul_le_mul_of_nonneg_left hroot (by norm_num : (0:ℝ) ≤ 2))
    change Real.sqrt A ≤ 2*(2000*((s:ℝ)+1)*J) at hh
    linarith
  intro B δ hB hδ
  change δ ≤ 2*J at hδ
  have hhalf : A/2 ≤ A-2*δ := by omega
  have h4c : 40000*(s+1) = 4*cap := by dsimp [cap]; ring
  rw [h4c] at hB
  have hb' := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0<4) hcap)).mp hB
  rw [show B*(4*cap) = 4*(B*cap) by ring] at hb'
  refine ⟨hhalf, (Nat.le_div_iff_mul_le hcap).mpr ?_,?_⟩
  · change (B+2*J)*cap ≤ A-2*δ
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  · have hh := Nat.div_le_div_right (c := 2000*(s+1)) (Nat.sqrt_le_sqrt hhalf)
    change 2*(2*((A/2).sqrt/(2000*(s+1))) + (A/2+1)%2) ≤
      4*(2*((A-2*δ).sqrt/(2000*(s+1))) + (A-2*δ+1)%2)
    change 8 ≤ 2*((A/2).sqrt/(2000*(s+1))) + (A/2+1)%2 at hJ
    omega

omit [Field K] [CharP K 2] in
/-- The same cutoff is above the fourth-root threshold in the uniform gcd-tail estimate. -/
theorem fourth_root_le_classCut :
    ∀ᶠ A : ℕ in atTop, A.sqrt.sqrt ≤ classCut K A := by
  let s := effectiveRows K 2
  let C := 4000*(s+1)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (witnessRadius_eventually s C)
  filter_upwards [cut_bounds (K:=K),eventually_ge_atTop (2*N)] with A hcut hA
  let J := classCut K A
  have hC : C ≤ J := (hN (A/2) (by omega)).1
  have hC' : (C:ℝ) ≤ J := by exact_mod_cast hC
  have hr : Real.sqrt A ≤ (C:ℝ)*J := by
    simpa only [C,s,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,J] using hcut.2.1
  have hs : (A.sqrt:ℝ) ≤ Real.sqrt A :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' A)
  have hd : A.sqrt ≤ J*J := by
    exact_mod_cast hs.trans (hr.trans (mul_le_mul_of_nonneg_right hC' (Nat.cast_nonneg J)))
  change A.sqrt.sqrt ≤ J
  by_contra! hgt
  have hpow := Nat.pow_le_pow_left (Nat.succ_le_of_lt hgt) 2
  nlinarith only [hpow, Nat.sqrt_le' A.sqrt, hd]

omit [Fintype K] in
private theorem cross_class_ne_zero {p d u t : Fin 2 → K[X]} {N r D : K[X]}
    (hN : N ≠ 0) (hD : D ≠ 0) (hp : ∀ i, p i ≠ 0) (hne : p 0 ≠ p 1)
    (hu : ∀ i, d i*u i=D) (ht : ∀ i, (d i)^2*t i=p i*r+N) :
    (p 1*u 1)^2*(p 0*t 0)+(p 0*u 0)^2*(p 1*t 1) ≠ 0 := by
  intro hz
  have he : D^2*p 0*p 1*N*(p 0+p 1)=0 := by
    calc _ = p 0*p 1*D^2*((p 1*(p 0*r+N)+p 0*(p 1*r+N))-2*p 0*p 1*r) := by ring
      _ = p 0*p 1*((d 1*u 1)^2*p 1*((d 0)^2*t 0)+(d 0*u 0)^2*p 0*((d 1)^2*t 1)) := by
             rw [hu,hu,ht,ht,two_eq_zero_polyK]; ring
      _ = (d 0)^2*(d 1)^2*((p 1*u 1)^2*(p 0*t 0)+(p 0*u 0)^2*(p 1*t 1)) := by ring
      _ = 0 := by rw [hz,mul_zero]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hD) (hp 0)) (hp 1)) hN)
    (fun h => hne (add_eq_zero_iff_eq_polyK.mp h))) he

private theorem class_mu_le_dilated {n : ℕ} (p u t : Fin 2 → K[X]) (hs : ∀ i, Squarefree (p i))
    (hc : ∀ i, IsCoprime (p i) (t i)) :
    |affineMuCorrK (fun i => p i*(u i)^2) t n| ≤
    |wAvg (dilCorrIntegrandK (fun i => p i*u i) (fun i => p i*t i) n)| := by
  let f (i : Fin 2) (x : degreeLT K n) := muK ((p i*(u i)^2)*(monicOfDegLT n x).1+t i)
  let g (i : Fin 2) (x : degreeLT K n) := muK ((p i*u i)^2*(monicOfDegLT n x).1+p i*t i)
  have h1 (i : Fin 2) (x : degreeLT K n) : f i x = muK (p i)*g i x :=
    (mobius_frob_freeze_identity_Fq (R_b := u i) rfl (hs i) (hc i) (monicOfDegLT n x).1).1
  have hh := weighted_product_le_of_class_factors (X := degreeLT K n) (fun _ => 1) f g
    (fun i => muK (p i)) _ (fun _ => abs_muK_le_one _) h1 (le_refl _)
  simp only [one_mul,f,g] at hh
  have he := (monicOfDegLT (K := K) n).sum_comp (fun F =>
    ((∏ i,muK ((p i*(u i)^2)*F.1+t i) : ℤ):ℝ))
  rw [he,card_degreeLTK,Nat.cast_pow] at hh
  simpa only [affineMuCorrK,Int.cast_sum,one_div_mul_eq_div,wAvg,dilCorrIntegrandK,card_degreeLTK,Nat.cast_pow] using hh

/-- Every compatible small-square class reduces to the moving, dilated Möbius
estimate with two distinct prime slopes. -/
theorem moving_head_class_sqrt :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ A : ℕ in atTop, ∀ B ≤ A/(40000*(effectiveRows K 2+1)),
      ∀ (p d : Fin 2 → K[X]) (N : K[X]), (∀ i, p i ∈ monicIrredFinsetK K B) →
      p 0 ≠ p 1 → N.Monic → N.natDegree=A+B+1 → (∀ i, ¬p i ∣ N) →
      (∀ i, (d i).Monic) → (∀ i, (d i).natDegree ≤ classCut K A) →
      |affineHeadClass p (fun _ => N) d A| ≤ Real.exp (-c*Real.sqrt A) := by
  classical
  let s := effectiveRows K 2
  obtain ⟨z,hz,hpair⟩ := moving_dilated_pair_sqrt (K:=K)
  obtain ⟨T,hT⟩ := eventually_atTop.1 hpair
  refine ⟨z/2,by positivity,?_⟩
  filter_upwards [cut_bounds (K:=K),eventually_ge_atTop (2*T+4)] with A hcut hA
  intro B hB p d N hp hpne hNm hNd hndvd hd hj
  let J := classCut K A
  let D := tupleLcmK d
  let n := A-2*D.natDegree
  have hDm : D.Monic := lcmModK_monic d
  have hD : D.natDegree≤2*J := (natDegree_lcmModK_le_sum hd).trans
    ((Finset.sum_le_sum (fun i _ => hj i)).trans_eq (by simp [J]))
  have cut := hcut.2.2 B D.natDegree hB hD
  change A/2 ≤ n ∧ B+2*J ≤ n/(10000*(s+1)) ∧ 2*J≤4*witnessRadius s n at cut
  have hDn : 2*D.natDegree ≤ A := by have := cut.1; dsimp only [n] at this; omega
  have hpn := hT n (by omega)
  have hsqrt := sqrt_of_half_le (by omega : 2≤A) cut.1
  have hE : Real.exp (-z*Real.sqrt n) ≤ Real.exp (-(z/2)*Real.sqrt A) := by
    apply Real.exp_le_exp.mpr; nlinarith only [mul_le_mul_of_nonneg_left hsqrt hz.le]
  have hprime (i) := mem_monicIrredFinsetK_iff.mp (hp i)
  unfold affineHeadClass
  split_ifs with hsol
  · let r := hsol.choose %ₘ D^2
    let u (i : Fin 2) := D /ₘ d i
    let t (i : Fin 2) := (p i*r+N) /ₘ (d i)^2
    have hdiv : D^2 ∣ hsol.choose-r :=
      ⟨hsol.choose /ₘ D^2, by dsimp [r]; linear_combination (Polynomial.modByMonic_add_div hsol.choose (D^2)).symm⟩
    have hfit (i) : (d i)^2 ∣ p i*r+N := by
      rw [show p i*r+N=(p i*hsol.choose+N)-p i*(hsol.choose-r) by ring]
      exact dvd_sub (hsol.choose_spec i) (dvd_mul_of_dvd_right
        (dvd_trans (pow_dvd_pow_of_dvd (dvd_lcmModK (hd i)) 2) hdiv) _)
    have hu (i) : d i*u i=D := by
      have e := Polynomial.modByMonic_add_div D (d i)
      rwa [(Polynomial.modByMonic_eq_zero_iff_dvd (hd i)).mpr (dvd_lcmModK (hd i)),zero_add] at e
    have ht (i) : (d i)^2*t i=p i*r+N := by
      have e := Polynomial.modByMonic_add_div (p i*r+N) ((d i)^2)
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
    have hnum (i) : (p i*r+N).Monic ∧ (p i*r+N).natDegree=A+B+1 := by
      rw [add_comm]
      apply monic_add_shift_of_lt hNm hNd
      refine Polynomial.natDegree_mul_le.trans_lt ?_
      rw [(hprime i).2.2]; omega
    have htM (i) : (t i).Monic :=
      Polynomial.Monic.of_mul_monic_left ((hd i).pow 2) ((ht i).symm ▸ (hnum i).1)
    have htD (i) : 2*(d i).natDegree+(t i).natDegree=A+B+1 := by
      have h := congrArg Polynomial.natDegree (ht i)
      rwa [Polynomial.natDegree_mul ((hd i).pow 2).ne_zero (htM i).ne_zero,
        (hd i).natDegree_pow,(hnum i).2] at h
    have hcop (i) : IsCoprime (p i) (t i) := by
      apply (hprime i).2.1.coprime_iff_not_dvd.mpr
      intro hz'
      have hboth : p i ∣ p i*r+N := (ht i) ▸ dvd_mul_of_dvd_right hz' _
      exact hndvd i ((dvd_add_right (dvd_mul_right (p i) r)).mp hboth)
    change |affineMuCorrK (fun i => p i*(u i)^2) t n| ≤ _
    refine (class_mu_le_dilated p u t (fun i => (hprime i).2.1.squarefree) hcop).trans
      (le_trans ?_ hE)
    apply hpn (B+2*J) cut.2.1 _ _
    · exact fun i => (hprime i).1.mul (huM i)
    · intro i
      rw [Polynomial.natDegree_mul (hprime i).1.ne_zero (huM i).ne_zero,(hprime i).2.2]
      have := huD i; omega
    · exact fun i => (hprime i).1.mul (htM i)
    · intro i
      rw [Polynomial.natDegree_mul (hprime i).1.ne_zero (htM i).ne_zero,
        Polynomial.natDegree_mul (hprime i).1.ne_zero (huM i).ne_zero,(hprime i).2.2]
      have := huD i; have := htD i; dsimp only [n]; omega
    · exact cross_class_ne_zero hNm.ne_zero hDm.ne_zero (fun i => (hprime i).1.ne_zero) hpne hu ht
    · intro π hπ F i P hi hdeg hpd
      have hπ' := mem_monicIrredFinsetK_iff.mp hπ
      have hπd : π.natDegree ≤ 4*witnessRadius s n := by
        rw [hπ'.2.2]; change witnessRadius s n - 1 ≤ 4*witnessRadius s n; omega
      have hur : (u i).natDegree ≤ 4*witnessRadius s n := by have := huD i; have := cut.2.2; omega
      simpa only [one_mul] using not_dvd_class_slope_of_large_dil_conductor
        (h := (1:K[X])) (R := u i) hπ'.1.ne_zero (hprime i).2.1.squarefree (huM i).ne_zero
        one_ne_zero (hcop i) hπd hur (by simp) hi hdeg F.1
        (by simpa only [one_mul,rows] using hpd)
  · exact (abs_zero.le).trans (Real.exp_pos _).le

/-- Uniform off-diagonal Liouville cancellation for two prime slopes coprime to
the moving target. Both square-class truncation and the reduced Möbius sums save
an exponential in the square root of the long degree. -/
theorem moving_lambda_prime_pair_offdiag :
    ∃ z : ℝ, 0<z ∧ ∀ᶠ A : ℕ in atTop, ∀ B : ℕ, 1≤B →
      B≤A/(40000*(effectiveRows K 2+1)) → ∀ N : MonicDegK K (A+B+1),
      ∀ p ∈ monicIrredFinsetK K B, ∀ q ∈ monicIrredFinsetK K B,
      ¬p ∣ N.1 → ¬q ∣ N.1 → p ≠ q →
      |(∑ a : MonicDegK K A, (lambdaK (a.1*p+N.1):ℝ)*(lambdaK (a.1*q+N.1):ℝ))/(qK K:ℝ)^A|
        ≤ Real.exp (-z*Real.sqrt A) := by
  classical
  let s := effectiveRows K 2
  let L := 4000*((s:ℝ)+1)
  have hL : 0<L := by dsimp [L]; positivity
  let b := Real.log 2/L
  have hb : 0<b := div_pos (by positivity) hL
  obtain ⟨c,hc,hhead⟩ := moving_head_class_sqrt (K:=K)
  obtain ⟨C,hC,transf⟩ := Part37i.lambda_mean_of_head_bound_at_cut (K:=K) 2 (by decide)
  let v := min c b
  have hv : 0<v := lt_min hc hb
  obtain ⟨T,hT⟩ := exists_nat_gt (C+16)
  refine ⟨v/2,by positivity,?_⟩
  filter_upwards [hhead,cut_bounds (K:=K), eventually_ge_atTop 8, eventually_ge_atTop T,
    absorb_polynomial (P:=1) hv] with A hheadA hcut h8 hAT habs
  intro B _ hB N p hp q hq hNp hNq hpq
  let J := classCut K A
  let X := Real.exp (-v*Real.sqrt A)
  have hX : 0<X := Real.exp_pos _
  have hJ : 8*J≤A := hcut.1
  have hB4 : 4*B ≤ A := by
    have hc₄ : 4 ≤ 40000*(s+1) := by omega
    change B≤A/(40000*(s+1)) at hB
    have h := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0<40000) (Nat.succ_pos s))).mp hB
    exact (Nat.mul_le_mul_right B hc₄).trans (by simpa [Nat.mul_comm] using h)
  let bs : Fin 2 → K[X] := ![p,q]
  have hpqB (i : Fin 2) : bs i ∈ monicIrredFinsetK K B := by fin_cases i <;> assumption
  have hprime (i) := mem_monicIrredFinsetK_iff.mp (hpqB i)
  have hnot (i : Fin 2) : ¬ bs i ∣ N.1 := by fin_cases i <;> assumption
  have hμ : ∀ d ∈ Fintype.piFinset (fun _ : Fin 2 => monicDegLeFinsetK K J),
      |affineHeadClass bs (fun _ => N.1) d A| ≤ Real.exp (-c*Real.sqrt A) := by
    intro d hd
    have hdi i := mem_monicDegLeFinsetK.mp (Fintype.mem_piFinset.mp hd i)
    exact hheadA B hB bs d N.1 hpqB hpq N.2.1 N.2.2 hnot (fun i => (hdi i).1) (fun i => (hdi i).2)
  have hit := transf (A:=A) (B:=B) (J:=J) bs (fun _ => N.1) (Real.exp_pos _).le
    (by omega) (by omega) (fun i => (hprime i).1) (fun i => (hprime i).2.2.le)
    (fun i => (hprime i).2.1.coprime_iff_not_dvd.mpr (hnot i)) (fun _ => N.2.2.le)
    (by omega) (by omega) hμ
  have he (a : MonicDegK K A) : ((∏ i,lambdaK (bs i*a.1+N.1):ℤ):ℝ) =
      (lambdaK (a.1*p+N.1):ℝ)*(lambdaK (a.1*q+N.1):ℝ) := by
    simp only [Fin.prod_univ_two,Int.cast_mul,bs,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [mul_comm p,mul_comm q]
  simp only [he,Nat.cast_ofNat] at hit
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

end SuperPolyChar2.Part39w
