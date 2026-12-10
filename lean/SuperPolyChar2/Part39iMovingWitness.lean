import SuperPolyChar2.Part39cWitnessFibre
import SuperPolyChar2.Part35aMovingShiftWalshVdC
import SuperPolyChar2.Part39gWitnessClosure

/-! # Weighted Walsh estimates on a single axis with moving shifts -/

namespace SuperPolyChar2.Part39i

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A Char2Chowla.Part27b1A Char2Chowla.Part27b1
open Char2Chowla.Part27b2A Char2Chowla.Part27b2C Char2Chowla.Part27b2D
open Char2Chowla.Part29c1 Char2Chowla.Part30a
open SuperPolyChar2.Part32a SuperPolyChar2.Part32b SuperPolyChar2.Part32c
open SuperPolyChar2.Part32d SuperPolyChar2.Part35
open SuperPolyChar2.Part39a SuperPolyChar2.Part39b SuperPolyChar2.Part39c
open SuperPolyChar2.Part39f SuperPolyChar2.Part39g
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (degreeLT L n) := fintypeDegreeLTK L n

/-- With no outer differences, the cross-collision density has only two shift indices. -/
theorem empty_collision_mean_le {k n r d m J : ℕ} (hnr : n+r=2*d+1) (hdm : d+m=n)
    (hJ : J ≤ m) (hr : 2*r ≤ J) (h : Fin k → K[X]) (hh : ∀ i, (h i).natDegree < n)
    (π : K[X]) (hm : π.Monic) (hi : Irreducible π) (hdeg : π.natDegree = r)
    (hndvd : ∀ i l : Fin k, i ≠ l → ¬ π ∣ h i + h l) :
    wAvg (fun x : degreeLT K n =>
      if hasCrossCollK (j := 0) π h J [] rfl x then (1 : ℝ) else 0) ≤
      (k : ℝ)^2 * d * (qK K : ℝ)^(-(J : ℤ)) := by
  have he := cross_collision_avg_le_unif (d := 1) (0 : Fin 1) hnr hdm hJ hr h hh
    (fun _ => π) (fun _ => hm) (fun _ => hi) (fun _ => hdeg) hndvd
    (fun a b hab => False.elim (hab (Subsingleton.elim a b)))
  simpa [listProd, wAvg, div_eq_inv_mul] using he

private theorem mean_pointwise_le {G : Type*} [Fintype G] [Nonempty G] (f v₁ v₂ : G → ℝ)
    (M err : ℝ) (hp : ∀ x, |f x| ≤ M*(err + v₁ x + v₂ x)) :
    |wAvg f| ≤ M*(err + wAvg v₁ + wAvg v₂) := by
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  unfold wAvg
  rw [abs_div, abs_of_pos hG]
  calc _ ≤ (∑ x, M*(err + v₁ x + v₂ x)) / Fintype.card G :=
          div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum (fun x _ => hp x))) hG.le
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hG.ne']

/-- Moving shifts and an arbitrary Walsh character cost one extra collision-density
term. The estimate is uniform in the character and in the shifts subject to the
axis coprimality condition. -/
theorem weighted_walsh_witnessCount_le {k n r d m H J D W y a e : ℕ}
    (b : FibreBudget K k n r d m H J D W y a e) (hrJ : 2*r ≤ J)
    (π : K[X]) (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree = r)
    (h : Fin k → K[X]) (hhlt : ∀ i, (h i).natDegree < n)
    (hndvd : ∀ i l : Fin k, i ≠ l → ¬ π ∣ h i + h l) (γ : K[X] →+ ZMod 2)
    (tuples : Finset (Fin k → K[X])) (M : ℝ) (hM : 0 ≤ M)
    (hmark : ∀ P ∈ tuples, ∀ i, (P i).Monic ∧ Irreducible (P i) ∧
      W < (P i).natDegree ∧ (P i).natDegree < y)
    (hw : ∀ F : MonicDegK K n, |witnessCount tuples π h F.1| ≤ M) :
    |wAvg (fun x : degreeLT K n =>
      witnessCount tuples π h ((monicOfDegLT (K := K) n x).1) * walshCorrIntegrandK h n γ x)| ≤
      M * (vdcPowConst (4*k) 1 (2*k) / (m : ℝ)^a +
        k * (12*(qK K : ℝ)^(-(H : ℝ)/2) +
          (qK K : ℝ)^(-(D : ℝ)/(J : ℝ))*Real.exp ((J : ℝ)*(qK K : ℝ))) +
        (k : ℝ)^2 * d * (qK K : ℝ)^(-(J : ℤ))) := by
  classical
  have hdeg : π.natDegree + 2*m ≤ n+1 := by have := b.odd; have := b.split; omega
  let S := axisSubgroupK π hdeg
  let f := walshCorrIntegrandK h n γ
  let w := fun x : degreeLT K n => witnessCount tuples π h (monicOfDegLT (K := K) n x).1
  let U := fun (i : Fin k) (F : K[X]) => H < (sqfullPartK (axisD π (F+h i))).natDegree
  let V := fun (i : Fin k) (F : K[X]) => D < (j0SmoothSqfK J (axisD π (F+h i))).natDegree
  let Bad := fun F => ∃ i, U i F ∨ V i F
  let C := fun x : degreeLT K n => hasCrossCollK (j := 0) π h J [] rfl x
  let v₁ := fun x : degreeLT K n => if Bad (monicOfDegLT (K := K) n x).1 then (1 : ℝ) else 0
  let v₂ := fun x : degreeLT K n => if C x then (1 : ℝ) else 0
  let err := vdcPowConst (4*k) 1 (2*k) / (m : ℝ)^a
  have herr : 0 ≤ err := by unfold err vdcPowConst vdcTailConst vdcWalshConst; positivity
  have htail := tail_union_le (n := n) U V _ _
    (fun i => prob_axisD_sqfull_tail hπm hπi hπd b.odd b.split (hhlt i))
    (fun i => prob_axisD_smooth_tail b.J_pos hπm hπi hπd b.odd b.split (hhlt i))
  have hmean₁ : wAvg v₁ = probMonicDegK K n Bad := by
    rw [probMonicDegK_eq_avg_degLT]; unfold wAvg v₁; congr!
  have hmean₂ := empty_collision_mean_le b.odd b.split (by have := b.quarter; omega)
    hrJ h hhlt π hπm hπi hπd hndvd
  have hpt (x : degreeLT K n) : |w x * fibreMean S f x| ≤ M*(err+v₁ x+v₂ x) := by
    let F := monicOfDegLT (K := K) n x
    have h1 := abs_fibreMean_le_one S f (abs_walshCorrIntegrandK_le_one h n γ) x
    rw [abs_mul]
    by_cases hw0 : w x = 0
    · rw [hw0, abs_zero, zero_mul]
      have hpos₁ : 0 ≤ v₁ x := by dsimp [v₁]; split_ifs <;> norm_num
      have hpos₂ : 0 ≤ v₂ x := by dsimp [v₂]; split_ifs <;> norm_num
      exact mul_nonneg hM (add_nonneg (add_nonneg herr hpos₁) hpos₂)
    refine (mul_le_mul_of_nonneg_right (hw F) (abs_nonneg (fibreMean S f x))).trans
      (mul_le_mul_of_nonneg_left ?_ hM)
    by_cases hbad : Bad F.1
    · have hpos : 0 ≤ v₂ x := by dsimp [v₂]; split_ifs <;> norm_num
      rw [show v₁ x = 1 from ite_eq_left hbad]; linarith
    rw [show v₁ x = 0 from ite_eq_right hbad, add_zero]
    by_cases hcc : C x
    · rw [show v₂ x = 1 from ite_eq_left hcc]; linarith
    rw [show v₂ x = 0 from ite_eq_right hcc, add_zero]
    have hgood : ¬ isAxisBadK π h H J D W y F.1 := by
      rintro ⟨i, hs | hs | hr⟩
      · exact hbad ⟨i, Or.inl hs⟩
      · exact hbad ⟨i, Or.inr hs⟩
      · apply hw0
        unfold w witnessCount
        refine Finset.sum_eq_zero (fun P hP => ite_eq_right (fun hall => ?_))
        obtain ⟨hPm,hPi,hlo,hhi⟩ := hmark P hP i
        obtain ⟨hm,hd⟩ := monic_add_shift_of_lt F.2.1 F.2.2 (hhlt i)
        have hpd : (π*(F.1+h i)).natDegree = 2*d+1 := by
          rw [Polynomial.natDegree_mul hπm.ne_zero hm.ne_zero, hπd, hd]
          have := b.odd; omega
        exact not_rough_of_marker (axisD_monic_and_deg_of_odd_prod hπm hm hpd).1.ne_zero
          hPm hPi (hall i) hlo hhi hr
    have hloc := good_fibre_avg_le_genLam_walsh (j := 0) b.k_pos b.odd b.split b.m_large b.J_pos b.r_le
      b.remainder b.slack b.quarter b.cofactor b.y_le b.y_hi
      (by simpa using b.bad_modulus) (by simpa using b.packing) b.d_le
      (by simpa using b.threshold) (by simpa using b.gap) b.J_err
      (by simpa using b.R_err) b.box_err π hπm hπi hπd h hhlt γ [] rfl x
      (fun _ _ => by simpa [bitShiftSum, F] using hgood) hcc
    simpa [S,f,fibreMean,err,deltaListR] using hloc
  have hinv (x v : degreeLT K n) (hv : v ∈ S) : w (x+v) = w x := by
    obtain ⟨z,rfl⟩ := hv
    unfold w
    rw [monicOfDegLT_add]
    exact witnessCount_axis_invariant tuples π h _ _
  change |(∑ x, w x * f x) / _| ≤ _
  rw [← sum_weighted_fibreMean S f w hinv]
  have hres := mean_pointwise_le _ v₁ v₂ M err hpt
  rw [hmean₁] at hres
  exact hres.trans (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (le_refl err) htail) hmean₂) hM)

/-- Irreducible axes on which distinct shifts remain distinct modulo the axis. -/
noncomputable def admissibleAxes {k : ℕ} (r : ℕ) (h : Fin k → K[X]) : Finset K[X] :=
  (monicIrredFinsetK K r).filter (fun π => ∀ i l : Fin k, i ≠ l → ¬ π ∣ h i + h l)

theorem card_admissibleAxes_ge {k n r : ℕ} (h : Fin k → K[X]) (hinj : Function.Injective h)
    (hhlt : ∀ i, (h i).natDegree < n) :
    Iq K r - k^2*n ≤ (admissibleAxes r h).card := by
  classical
  let Pset := monicIrredFinsetK K r
  let bad (p : Fin k × Fin k) :=
    if p.1 ≠ p.2 then Pset.filter (fun q => q ∣ h p.1 + h p.2) else ∅
  have hb (p : Fin k × Fin k) : (bad p).card ≤ n := by
    dsimp only [bad]
    split_ifs with hne
    · have h0 : h p.1 + h p.2 ≠ 0 := fun hz => hne (hinj (add_eq_zero_iff_eq_polyK.mp hz))
      have hs : Pset.filter (fun q => q ∣ h p.1 + h p.2) ⊆ irredSuppK (h p.1+h p.2) := by
        intro q hq
        obtain ⟨hqm, hd⟩ := Finset.mem_filter.mp hq
        have hp := mem_monicIrredFinsetK_iff.mp hqm
        exact (mem_irredSuppK_iff h0).mpr ⟨hp.1, hp.2.1, hd⟩
      exact ((Finset.card_le_card hs).trans (card_irredSuppK_le_natDegree_35a h0)).trans
        (((Polynomial.natDegree_add_le _ _).trans_lt (max_lt (hhlt _) (hhlt _))).le)
    · simp
  have hbc : (univ.biUnion bad).card ≤ k^2*n := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun p _ => hb p)).trans_eq ?_)
    simp [pow_two]
  have hs : Pset ⊆ (admissibleAxes r h) ∪ univ.biUnion bad := by
    intro π hπ
    by_cases H : ∀ i l, i ≠ l → ¬ π ∣ h i + h l
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hπ, H⟩)
    push Not at H
    obtain ⟨i,l,hil,hd⟩ := H
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i,l), mem_univ _, ?_⟩)
    simpa [bad, hil] using And.intro hπ hd
  have hh := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  change Pset.card - k^2*n ≤ _
  omega

/-- A fixed-degree axis family and fixed-degree witnesses give a uniform quantitative
finite bound for all distinct moving shifts and every Walsh character. -/
theorem fullSpaceWalshCorrK_prime_witness_bound {k n r d m H J D W y a e : ℕ}
    (b : FibreBudget K k n r d m H J D W y a e) (hrJ : 2*r ≤ J)
    (h : Fin k → K[X]) (hinj : Function.Injective h) (hhlt : ∀ i, (h i).natDegree < n)
    (γ : K[X] →+ ZMod 2) (t : Fin k → ℕ) (ht : Function.Injective t)
    (hsep : ∀ i, 2*r < t i) (hrange : ∀ i, W < t i ∧ t i < y) (hsize : ∑ i, t i ≤ m)
    (haxes : 1 < Iq K r - k^2*n) :
    |fullSpaceWalshCorrK K h n γ| ≤ (n : ℝ)^k * (2*n : ℝ)^k *
      (axisError K k m H J D a + (k : ℝ)^2*d*(qK K : ℝ)^(-(J : ℤ)) +
        1 / Real.sqrt ((Iq K r - k^2*n : ℕ) : ℝ)) := by
  classical
  let Ax := ↥(admissibleAxes r h)
  have hcard : Iq K r - k^2*n ≤ Fintype.card Ax := by
    rw [Fintype.card_coe]; exact card_admissibleAxes_ge h hinj hhlt
  let : Nontrivial Ax := Fintype.one_lt_card_iff_nontrivial.mp (haxes.trans_le hcard)
  have hp (j : Ax) := mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp j.2).1
  have hroot (j : Ax) : j.1 ∈ monicIrredFinsetK K r := (Finset.mem_filter.mp j.2).1
  let tuples := primeTuples K t
  let T := ∑ i, t i
  let u : ℝ := (tuples.card : ℝ)/(qK K : ℝ)^T
  let M := (n : ℝ)^k
  let err := axisError K k m H J D a + (k : ℝ)^2*d*(qK K : ℝ)^(-(J : ℤ))
  have hq : 0 < (qK K : ℝ) := qK_cast_pos
  have herr : 0 ≤ err := by dsimp [err,axisError,vdcPowConst,vdcTailConst,vdcWalshConst]; positivity
  have htup := primeTuple_density_lb (K := K) (t := t) (n := n)
    (fun i => by have := hsep i; omega)
    (fun i => by have := (hrange i).2; have := b.y_hi; have := b.split; omega)
  have htpos : 0 < tuples.card := by
    by_contra! hz
    change (primeTuples K t).card ≤ 0 at hz
    rw [Nat.le_zero.mp hz, Nat.mul_zero] at htup
    exact (not_le_of_gt (Nat.pow_pos qK_pos)) htup
  have hu : 0 < u := div_pos (by exact_mod_cast htpos) (pow_pos hq _)
  have hmon (P) (hP : P ∈ tuples) (i) := (primeTuple_spec hP i).1
  have hdeg (j : Ax) : j.1.natDegree + 2*m ≤ n+1 := by
    rw [(hp j).2.2]; have := b.odd; have := b.split; omega
  let Y := fun (j : Ax) (x : degreeLT K n) => witnessCount tuples j.1 h (monicOfDegLT n x).1
  let f := walshCorrIntegrandK h n γ
  have hunit (j l : Ax) (hne : j ≠ l) (P) (hP : P ∈ tuples) (i) :=
    primeTuple_axis_unit hsep hP (hroot j) (hroot l) (fun eq => hne (Subtype.ext eq)) i
  have hmean (j : Ax) : wAvg (Y j) = u := by
    obtain ⟨l,hl⟩ := exists_ne j
    exact witnessCount_mean tuples j.1 l.1 h hmon (fun _ hP => primeTuple_coprime ht hP)
      (hunit j l (Ne.symm hl)) (fun _ hP => primeTuple_degree hP) hsize (hdeg l)
  have hmix (j l : Ax) (hne : j ≠ l) : wAvg (fun x => Y j x * Y l x) = u^2 :=
    witnessCount_mixed_mean tuples j.1 l.1 h hmon (fun _ hP => primeTuple_coprime ht hP)
      (hunit l j hne.symm) (fun _ hP => primeTuple_degree hP) hsize (hdeg j) (hdeg l)
  have hw (j : Ax) (F : MonicDegK K n) : |witnessCount tuples j.1 h F.1| ≤ M := by
    have hD (i : Fin k) : (axisD j.1 (F.1+h i)).Monic ∧ (axisD j.1 (F.1+h i)).natDegree = d := by
      obtain ⟨hm, hd⟩ := monic_add_shift_of_lt F.2.1 F.2.2 (hhlt i)
      have hprod : (j.1*(F.1+h i)).natDegree = 2*d+1 := by
        rw [Polynomial.natDegree_mul (hp j).1.ne_zero hm.ne_zero, hd, (hp j).2.2]
        have := b.odd; omega
      have hz := axisD_monic_and_deg_of_odd_prod (hp j).1 hm hprod
      exact ⟨hz.1,hz.2.1⟩
    exact abs_conductorWeight_le (d := n) (fun i => (hD i).1)
      (fun i => by rw [(hD i).2]; have := b.split; omega)
  have hdiag (j : Ax) : wAvg (fun x => Y j x ^ 2) ≤ M^2 := by
    have hN : (0 : ℝ) < Fintype.card (degreeLT K n) := by exact_mod_cast Fintype.card_pos
    rw [wAvg, div_le_iff₀ hN]
    calc _ ≤ ∑ _x : degreeLT K n, M^2 := Finset.sum_le_sum fun x _ => by
              simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (Y j x)) (hw j (monicOfDegLT n x)) 2
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hweighted (j : Ax) : |wAvg (fun x => Y j x * f x)| ≤ M*err := by
    apply weighted_walsh_witnessCount_le b hrJ j.1 (hp j).1 (hp j).2.1 (hp j).2.2 h hhlt
      (Finset.mem_filter.mp j.2).2 γ tuples M (by dsimp [M]; positivity) _ (hw j)
    intro P hP i
    exact ⟨hmon P hP i, (primeTuple_spec hP i).2.1, (primeTuple_spec hP i).2.2.symm ▸ hrange i⟩
  have hbound := abs_mean_le_of_witness_moments Y f hu hmean hmix hdiag
    (abs_walshCorrIntegrandK_le_one h n γ) hweighted
  rw [fullSpaceWalshCorrK_eq_avg_degLT]
  change |wAvg f| ≤ M*(2*n : ℝ)^k * (err + _)
  rw [Real.sqrt_div (sq_nonneg M), Real.sqrt_sq (show 0 ≤ M by dsimp [M]; positivity),
    Real.sqrt_mul (by exact_mod_cast (Nat.zero_le (Fintype.card Ax))), Real.sqrt_sq hu.le] at hbound
  have hfac : M/u ≤ M*(2*n : ℝ)^k := by
    have hcR : 0 < (tuples.card : ℝ) := by exact_mod_cast htpos
    have htR : (qK K : ℝ)^T ≤ (2*n : ℝ)^k * (tuples.card : ℝ) := by exact_mod_cast htup
    dsimp only [u]
    rw [div_div_eq_mul_div, div_le_iff₀ hcR, mul_assoc]
    exact mul_le_mul_of_nonneg_left htR (by dsimp [M]; positivity)
  have hlo : (0 : ℝ) < Real.sqrt ((Iq K r - k^2*n : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (Nat.zero_lt_of_lt haxes))
  have hcardR : ((Iq K r - k^2*n : ℕ) : ℝ) ≤ (Fintype.card Ax : ℝ) := by exact_mod_cast hcard
  have hrec := one_div_le_one_div_of_le hlo (Real.sqrt_le_sqrt hcardR)
  calc _ ≤ M/u * (err + 1/Real.sqrt (Fintype.card Ax : ℝ)) := hbound.trans_eq (by ring)
    _ ≤ M*(2*n : ℝ)^k * (err + 1/Real.sqrt ((Iq K r - k^2*n : ℕ) : ℝ)) :=
      mul_le_mul hfac (add_le_add (le_refl err) hrec) (by positivity) (by dsimp [M]; positivity)

end SuperPolyChar2.Part39i
