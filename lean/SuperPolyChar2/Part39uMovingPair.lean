import SuperPolyChar2.Part39qEvenAxis
import SuperPolyChar2.Part39mLinearWitnessClosure
import SuperPolyChar2.Part37hFiniteFieldParameters
import SuperPolyChar2.Part37dSemiprimeTransfer

/-! # Uniform cancellation for a moving shift one degree above the product -/

namespace SuperPolyChar2.Part39u

open Filter Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A Char2Chowla.Part27b1A Char2Chowla.Part27b1
open Char2Chowla.Part27b2A Char2Chowla.Part27b2C Char2Chowla.Part27b2D
open Char2Chowla.Part29c1
open SuperPolyChar2.Part32a SuperPolyChar2.Part32c SuperPolyChar2.Part32d
open SuperPolyChar2.Part34 SuperPolyChar2.Part37d SuperPolyChar2.Part37h
open SuperPolyChar2.Part39a SuperPolyChar2.Part39b SuperPolyChar2.Part39d
open SuperPolyChar2.Part39f SuperPolyChar2.Part39g SuperPolyChar2.Part39j
open SuperPolyChar2.Part39m SuperPolyChar2.Part39q
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance part39uMovingPairInst1 (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (degreeLT L n) := fintypeDegreeLTK L n

noncomputable local instance part39uMovingPairInst2 (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (MonicDegK L n) := fintypeMonicDegK L n

/-- Pairwise independent conductor witnesses for the large moving shift. -/
theorem moving_dilated_full_mean_le {ι : Type*} [Fintype ι] [Nontrivial ι]
    {k n r d m δ H J D W y a e : ℕ} (budget : DilatedBudget K k n (r+1) d m δ H J D W y a e)
    (π : ι → K[X]) (hπ : ∀ j, π j ∈ monicIrredFinsetK K r) (hπinj : Function.Injective π)
    (c a₀ : Fin k → K[X]) (hcm : ∀ i, (c i).Monic) (hδ : ∀ i, (c i).natDegree ≤ δ)
    (ha : ∀ i, (a₀ i).Monic) (hs : ∀ i, (a₀ i).natDegree=n+2*(c i).natDegree+1)
    (hlocal : ∀ (j) (F : MonicDegK K n) i (P : K[X]), P.Monic → Irreducible P →
      J < P.natDegree → P ∣ rows (π j) c a₀ F.1 i → ¬ P ∣ c i)
    (t : Fin k → ℕ) (ht : Function.Injective t) (hsep : ∀ i, 2*r < t i)
    (hmark : ∀ i, W < t i ∧ t i < y) (htot : ∑ i, t i ≤ m)
    (E : ℝ) (hE : 0 ≤ E)
    (hcollision : ∀ j, probMonicDegK K n (commonPrime (π j) c a₀ J) ≤ E) :
    |wAvg (dilCorrIntegrandK c a₀ n)| ≤
      ((d + δ : ℕ) : ℝ)^k * (2*n : ℝ)^k *
      (dilAxisError K k d m δ H J D a + E + 1 / Real.sqrt (Fintype.card ι : ℝ)) := by
  classical
  have heven : n+r=2*d := by have := budget.odd; omega
  let u : ℝ := (primeTuples K t).card / (qK K : ℝ)^(∑ i, t i)
  let M : ℝ := ((d + δ : ℕ) : ℝ)^k
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let Y (j : ι) (x : degreeLT K n) := conductorWeight t (rows (π j) c a₀ (monicOfDegLT n x).1)
  let f := dilCorrIntegrandK c a₀ n
  have hp (j : ι) := mem_monicIrredFinsetK_iff.mp (hπ j)
  have hdeg (j : ι) : (π j).natDegree + 2*m ≤ n+1 := by
    rw [(hp j).2.2]; have := budget.odd; have := budget.split; omega
  have hslope (p) (hp' : p ∈ primeTuples K t) (i : Fin k) : IsCoprime (p i) (c i) := by
    obtain ⟨_, hpi, hpd⟩ := primeTuple_spec hp' i
    apply hpi.coprime_iff_not_dvd.mpr
    intro hdiv
    have hle := Polynomial.natDegree_le_of_dvd hdiv (hcm i).ne_zero
    have hle' := hδ i
    have hw := hmark i
    have hW := budget.dilCofactor
    omega
  have hunit (i j : ι) (hne : i ≠ j) (p) (hmem : p ∈ primeTuples K t) :=
    primeTuple_axis_unit hsep hmem (hπ i) (hπ j) (fun eq => hne (hπinj eq))
  have hmean (j : ι) : wAvg (Y j) = u := by
    obtain ⟨l, hlj⟩ := exists_ne j
    exact dilated_weight_mean t (π j) (π l) c a₀ ht hslope (hunit j l (Ne.symm hlj)) htot (hdeg l)
  have hmix (i j : ι) (hne : i ≠ j) : wAvg (fun x => Y i x * Y j x) = u^2 :=
    dilated_weight_mixed_mean t (π i) (π j) c a₀ ht hslope (hunit j i (Ne.symm hne))
      htot (hdeg i) (hdeg j)
  have hw (j : ι) (F : MonicDegK K n) : |conductorWeight t (rows (π j) c a₀ F.1)| ≤ M := by
    have hd (i : Fin k) := dil_axisD_monic_and_deg_moving (hp j).1 (hp j).2.2 heven
      (hcm i) F.2.1 F.2.2 (ha i) (hs i)
    exact abs_conductorWeight_le (d := d+δ) (fun i => (hd i).1)
      (fun i => (hd i).2.1.le.trans (Nat.add_le_add_left (hδ i) d))
  have hdiag (j : ι) : wAvg (fun x => Y j x ^ 2) ≤ M^2 := by
    have hN : (0 : ℝ) < Fintype.card (degreeLT K n) := by exact_mod_cast Fintype.card_pos
    rw [wAvg, div_le_iff₀ hN]
    calc
      _ ≤ ∑ _x : degreeLT K n, M^2 := Finset.sum_le_sum fun x _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (Y j x)) (hw j (monicOfDegLT n x)) 2
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hweighted (j : ι) : |wAvg (fun x => Y j x * f x)| ≤ M * (dilAxisError K k d m δ H J D a + E) := by
    apply (weighted_moving_dilated_axis_le budget (π j) (hp j).1 (hp j).2.1 (hp j).2.2
      c a₀ hcm hδ ha hs (hlocal j) (conductorWeight t) M hM (hw j) ?_).trans
    · exact mul_le_mul_of_nonneg_left (add_le_add_right (hcollision j) _) hM
    · intro F hw' i
      obtain ⟨p,hpm,hpi,hdiv,hd⟩ := conductorWeight_has_marker hw' i
      exact ⟨p,hpm,hpi,hdiv,hd ▸ (hmark i).1,hd ▸ (hmark i).2⟩
  have hlb := primeTuple_density_lb (K := K) (t := t) (n := n)
    (fun i => by have := hsep i; omega)
    (fun i => by have := (hmark i).2; have := budget.y_hi; have := budget.split; omega)
  have hc : 0 < (primeTuples K t).card := by
    by_contra! hz
    rw [Nat.le_zero.mp hz, Nat.mul_zero] at hlb
    exact (not_le_of_gt (Nat.pow_pos qK_pos)) hlb
  have hcR : 0 < ((primeTuples K t).card : ℝ) := by exact_mod_cast hc
  have hu : 0 < u := div_pos hcR (pow_pos (qK_cast_pos (K := K)) _)
  have hb := abs_mean_le_of_witness_moments Y f hu hmean hmix hdiag
    (abs_dilCorrIntegrandK_le_one c a₀ n) hweighted
  rw [Real.sqrt_div (sq_nonneg M), Real.sqrt_sq hM, Real.sqrt_mul (by positivity), Real.sqrt_sq hu.le] at hb
  have hinv : M/u ≤ M*(2*n : ℝ)^k := by
    dsimp only [u]
    rw [div_div_eq_mul_div, div_le_iff₀ hcR, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlb) hM
  refine hb.trans ?_
  calc M * _ / u + M / (Real.sqrt _ * u) =
      M/u * (dilAxisError K k d m δ H J D a + E + 1/Real.sqrt (Fintype.card ι : ℝ)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hinv (by
          unfold dilAxisError
          have hq := qK_cast_pos (K := K)
          unfold Char2Chowla.Part29c1.vdcPowConst Char2Chowla.Part29c1.vdcTailConst Char2Chowla.Part29c1.vdcWalshConst
          positivity)

/-- Two moving dilated rows have square-root exponential cancellation up to a
positive fraction of the long degree. The only local input is primitivity at
large conductor primes, and the two raw cross terms must be distinct. -/
theorem moving_dilated_pair_sqrt :
    ∃ z : ℝ, 0 < z ∧ ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, B ≤ n/(10000*(effectiveRows K 2+1)) →
      ∀ c a : Fin 2 → K[X], (∀ i, (c i).Monic) → (∀ i, (c i).natDegree ≤ B) →
      (∀ i, (a i).Monic) → (∀ i, (a i).natDegree = n+2*(c i).natDegree+1) →
      (c 1)^2*a 0+(c 0)^2*a 1 ≠ 0 →
      (∀ π ∈ monicIrredFinsetK K (witnessRadius (effectiveRows K 2) n-1),
        ∀ F : MonicDegK K n, ∀ i (P : K[X]), Irreducible P →
          4*witnessRadius (effectiveRows K 2) n < P.natDegree → P ∣ rows π c a F.1 i → ¬ P ∣ c i) →
      |wAvg (dilCorrIntegrandK c a n)| ≤ Real.exp (-z*Real.sqrt n) := by
  classical
  let s := effectiveRows K 2
  obtain ⟨c,hc,C,hC,hcert⟩ := finite_field_linear_certificate (K:=K) 2 (by decide)
  let L : ℝ := 2000*((s:ℝ)+1)
  have hL : 0<L := by dsimp [L]; positivity
  let b := (Real.log 2/16)/L
  have hb : 0<b := div_pos (by positivity) hL
  let v := min c b
  have hv : 0<v := lt_min hc hb
  obtain ⟨N,hN⟩ := exists_nat_gt (4*(C+8))
  refine ⟨v/2,by positivity,?_⟩
  filter_upwards [hcert 16, eventually_ge_atTop 10, eventually_ge_atTop N,
    absorb_polynomial (P:=2) hv, absorb_polynomial (P:=6) hv] with n hn hn10 hnN hpoly2 hpoly6
  intro B hB c₀ a₀ hcm hcB ham had hV hlarge
  let R := witnessRadius s n
  let r := R-1
  let d := (n+R)/2
  let m := n-d
  let X := Real.exp (-v*Real.sqrt n)
  have hX : 0<X := Real.exp_pos _
  obtain ⟨hr16,hsqrt,pow,hpars⟩ := hn
  obtain ⟨ht,hmark,hsum,hroom,budget,herr⟩ := hpars B hB
  change 16 ≤ R at hr16
  change Real.sqrt n ≤ L*R at hsqrt
  have hrR : r+1=R := by dsimp [r]; omega
  have hr10 : 10 ≤ r := by omega
  obtain ⟨hIq0,hIq⟩ := iq_sqrt_error (K:=K) hr10 (two_le_qK (K:=K))
  have hr2 : (R:ℝ) ≤ 2*(r:ℝ) := by exact_mod_cast (show R ≤ 2*r by omega)
  have hexpr : Real.exp (-(Real.log 2/8)*r) ≤ X := by
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left hsqrt hb.le
    have he : b*(L*R) = (Real.log 2/16)*R := by dsimp [b]; field_simp
    rw [he] at h1
    have h2 := mul_le_mul_of_nonneg_right (show v ≤ b from min_le_right ..) (Real.sqrt_nonneg n)
    have h3 := mul_le_mul_of_nonneg_left hr2 (show 0 ≤ Real.log 2/16 by positivity)
    linarith only [h1,h2,h3]
  have hIqX := hIq.trans hexpr
  have hden : 0 < Real.sqrt (Iq K r : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.zero_lt_of_lt hIq0)
  have hsmall : (n:ℝ)^2*(1/Real.sqrt (Iq K r : ℝ)) ≤ 1 :=
    ((mul_le_mul_of_nonneg_left hIqX (sq_nonneg _)).trans hpoly2).trans
      (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hv.le (Real.sqrt_nonneg n)]))
  have h4 : 4 ≤ Iq K r := by
    have h := mul_le_mul_of_nonneg_right hsmall hden.le
    rw [mul_assoc,one_div_mul_cancel hden.ne',mul_one,one_mul] at h
    have hnR : (10:ℝ) ≤ n := by exact_mod_cast hn10
    by_contra! hnIq
    have htR : (Iq K r : ℝ)<4 := by exact_mod_cast hnIq
    nlinarith only [h,hnR,htR,Real.sq_sqrt (Nat.cast_nonneg (Iq K r)),hden.le,sq_nonneg ((n:ℝ)-5)]
  let V := (c₀ 1)^2*a₀ 0+(c₀ 0)^2*a₀ 1
  let Ax := ↥(admissibleAxes r V)
  have hAx : Iq K r ≤ Fintype.card Ax + 1 := by
    rw [Fintype.card_coe]; exact admissibleAxes_card hV
  let : Nontrivial Ax := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hp (j : Ax) := admissibleAxes_spec j.2
  have hπ (j : Ax) : j.1 ∈ monicIrredFinsetK K r := (Finset.mem_filter.mp j.2).1
  have hsplit : d+m=n := budget.split
  have heven : n+r=2*d := by have := budget.odd; change n+R=2*d+1 at this; omega
  have hjd : 4*R ≤ d := by
    have hh := budget.smoothSize
    change 128*(qK K + 1)*R^2 + 4*R ≤ d at hh
    omega
  have hdegV : V.natDegree ≤ n+4*B+1 := by
    dsimp [V]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_pow,had]
      have := hcB 1; have := hcB 0; omega
    · refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_pow,had]
      have := hcB 1; have := hcB 0; omega
  have hcolraw (j : Ax) : probMonicDegK K n (commonPrime j.1 c₀ a₀ (4*R)) ≤
      (6*(n:ℝ))*((qK K:ℝ)^(4*R))⁻¹ := by
    let Δ := axisD j.1 V
    have hδ : Δ.natDegree ≤ 6*n := by
      have hd' := Part32c.axisD_natDegree_le (hp j).2.2.1.le hdegV
      have := hroom
      change R+4*B ≤ d at this
      dsimp [Δ]; omega
    refine (moving_commonPrime_pair_le (hp j).1 (hp j).2.1 (hp j).2.2.1 heven hsplit hjd c₀ a₀
      (Δ := Δ) (by simp only [Δ,V,axisD_add,axisD_mul_sq]) (hp j).2.2.2 ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hδ) (by positivity))
    exact fun F P _ hi hJ hdiv => hlarge j.1 (hπ j) F 0 P hi hJ hdiv
  have hbudget : DilatedBudget K 2 n (r+1) d m B (16*R) (4*R) (128*(qK K+1)*R^2)
      (5*R+B) (m/3) pow (vdcExpThreshold (4*2) pow) := hrR.symm ▸ budget
  have hraw := moving_dilated_full_mean_le (ι:=Ax) hbudget (fun j : Ax => j.1) hπ
    Subtype.val_injective c₀ a₀ hcm hcB ham had
    (fun j F i P _ => hlarge j.1 (hπ j) F i P) _ ht
    (fun i => by have := (hmark i).1; change 2*R < _ at this; omega)
    (fun i => (hmark i).2) hsum _ (by positivity) hcolraw
  have haxpos : 0<Real.sqrt (Fintype.card Ax : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hrec : 1/Real.sqrt (Fintype.card Ax : ℝ) ≤ 2*(1/Real.sqrt (Iq K r : ℝ)) := by
    have hh : (Iq K r:ℝ) ≤ 4*(Fintype.card Ax:ℝ) := by
      exact_mod_cast (show Iq K r ≤ 4*Fintype.card Ax by omega)
    have hh' := Real.sqrt_le_sqrt hh
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)] at hh'
    norm_num at hh'
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ haxpos hden,one_mul]; exact hh'
  have hq2 : (2:ℝ) ≤ qK K := qK_cast_ge_two (K:=K)
  have hdec : ((qK K:ℝ)^(4*R))⁻¹ ≤ X := by
    refine (inv_anti₀ (pow_pos (by norm_num : (0:ℝ)<2) _) (pow_le_pow_left₀ (by norm_num) hq2 _)).trans ?_
    rw [← zpow_natCast, ← zpow_neg, ← Real.rpow_intCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    apply le_trans (Real.exp_le_exp.mpr ?_) hexpr
    push_cast
    have hh := mul_le_mul_of_nonneg_left (show (r:ℝ) ≤ R by exact_mod_cast (show r ≤ R by omega))
      (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
    nlinarith only [hh,mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) (Nat.cast_nonneg r)]
  have hbase := herr.trans (mul_le_mul_of_nonneg_left
    (show Real.exp (-c*Real.sqrt n) ≤ X from Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (Real.sqrt_nonneg n))) hC.le)
  have hcoll := mul_le_mul_of_nonneg_left hdec (show 0≤6*(n:ℝ) by positivity)
  have hrecX := hrec.trans (mul_le_mul_of_nonneg_left hIqX (by norm_num : (0:ℝ)≤2))
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hcombined : dilAxisError K 2 d m B (16*R) (4*R) (128*(qK K+1)*R^2) pow +
      (6*(n:ℝ))*((qK K:ℝ)^(4*R))⁻¹ + 1/Real.sqrt (Fintype.card Ax:ℝ) ≤ (C+8)*n*X := by
    refine (add_le_add (add_le_add hbase hcoll) hrecX).trans ?_
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn1 (show 0≤C+2 by linarith)) hX.le
    linarith only [hh]
  have hnB : ((d+B:ℕ):ℝ) ≤ n := by
    have := hbudget.dilSize
    have := hbudget.dilSlack
    exact_mod_cast (show d+B≤n by omega)
  have hC' : 4*(C+8) ≤ (n:ℝ) := hN.le.trans (by exact_mod_cast hnN)
  calc _ ≤ _ := hraw
    _ ≤ ((d+B:ℕ):ℝ)^2*(2*n:ℝ)^2*((C+8)*n*X) := mul_le_mul_of_nonneg_left hcombined (by positivity)
    _ ≤ (n:ℝ)^2*(2*n:ℝ)^2*((C+8)*n*X) := by gcongr
    _ = (n:ℝ)^5*(4*(C+8))*X := by ring
    _ ≤ (n:ℝ)^5*n*X := by gcongr
    _ = (n:ℝ)^6*X := by ring
    _ ≤ _ := hpoly6

end SuperPolyChar2.Part39u
