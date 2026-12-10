import SuperPolyChar2.Part39jDilatedWitnessFibre
import SuperPolyChar2.Part39gWitnessClosure
import SuperPolyChar2.Part39lLinearParameters

/-! # Exact mixed moments of witnesses in the dilated Möbius kernel -/
namespace SuperPolyChar2.Part39m

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2D
open SuperPolyChar2.Part32a SuperPolyChar2.Part32d SuperPolyChar2.Part34
open SuperPolyChar2.Part39a SuperPolyChar2.Part39b SuperPolyChar2.Part39f
open SuperPolyChar2.Part39j
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (L : Type*) [Field L] [Fintype L] (n : ℕ) :
    Fintype (degreeLT L n) := fintypeDegreeLTK L n

omit [Fintype K] [CharP K 2] in
private theorem normalize_affine (p c v : K[X]) (hunit : IsCoprime p c) :
    ∃ v' : K[X], ∀ z : K[X], p ∣ v + c*z ↔ p ∣ v' + z := by
  obtain ⟨u, e, hu⟩ := hunit
  refine ⟨e * v, fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨d, hd⟩
    refine ⟨e*d + u*z, ?_⟩
    linear_combination e*hd - z*hu
  · rintro ⟨d, hd⟩
    refine ⟨c*d + u*v, ?_⟩
    linear_combination c*hd - v*hu

/-- A change of the slope in each congruence preserves its CRT mass when the
corresponding marked prime is coprime to that slope. -/
theorem dilated_weight_fibre_sum {k m : ℕ} (t : Fin k → ℕ) (c a : Fin k → K[X])
    (τ π F : K[X]) (hinj : Function.Injective t)
    (hslope : ∀ p ∈ primeTuples K t, ∀ i, IsCoprime (p i) (c i))
    (hunit : ∀ p ∈ primeTuples K t, ∀ i, IsCoprime (p i) (axisDet τ π))
    (hm : ∑ i, t i ≤ m) :
    ∑ w : degreeLT K m, conductorWeight t (rows τ c a (F + π * w.1 ^ 2)) =
      ((primeTuples K t).card : ℝ) * (qK K : ℝ) ^ (m - ∑ i, t i) := by
  classical
  unfold conductorWeight
  rw [Finset.sum_comm]
  calc
    _ = ∑ _p ∈ primeTuples K t, (qK K : ℝ) ^ (m - ∑ i, t i) := by
      apply Finset.sum_congr rfl
      intro p hp
      choose C' hC' using fun i => normalize_affine (p i) (c i) (rows τ c a F i) (hslope p hp i)
      have hrow (w : degreeLT K m) (i : Fin k) :
          p i ∣ rows τ c a (F + π * w.1 ^ 2) i ↔ p i ∣ C' i + axisDet τ π * w.1 := by
        unfold rows
        rw [axisD_dil_other_shift, mul_assoc]
        exact hC' i (axisDet τ π * w.1)
      simp_rw [hrow]
      have hcard := card_affine_system (m := m) p C' (axisDet τ π)
        (fun i => (primeTuple_spec hp i).1) (primeTuple_coprime hinj hp)
        (hunit p hp) ((primeTuple_degree hp).le.trans hm)
      rw [primeTuple_degree hp] at hcard
      rw [← Nat.cast_pow, ← hcard]
      simp only [Finset.sum_boole]
    _ = _ := by simp

private theorem avg_translates {G U : Type*} [Fintype G] [AddCommGroup G]
    [Fintype U] [Nonempty U] (v : U → G) (f : G → ℝ) :
    wAvg f = wAvg (fun x => wAvg (fun w => f (x + v w))) := by
  classical
  have hU : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold wAvg
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [show ∀ w, (∑ x, f (x + v w)) = ∑ x, f x from
    fun w => Fintype.sum_equiv (Equiv.addRight (v w)) _ f (fun _ => rfl)]
  simp [nsmul_eq_mul, hU]

theorem dilated_weight_mean_against_invariant {k n m : ℕ} (t : Fin k → ℕ)
    (τ π : K[X]) (c a : Fin k → K[X]) (hinj : Function.Injective t)
    (hslope : ∀ p ∈ primeTuples K t, ∀ i, IsCoprime (p i) (c i))
    (hunit : ∀ p ∈ primeTuples K t, ∀ i, IsCoprime (p i) (axisDet τ π))
    (hm : ∑ i, t i ≤ m) (hdeg : π.natDegree+2*m ≤ n+1)
    (g : degreeLT K n → ℝ) (hinv : ∀ x w, g (x + axisShiftEl π hdeg w) = g x) :
    wAvg (fun x => g x * conductorWeight t (rows τ c a (monicOfDegLT n x).1)) =
      wAvg g * ((primeTuples K t).card / (qK K : ℝ) ^ (∑ i, t i)) := by
  classical
  rw [avg_translates (axisShiftEl π hdeg)]
  have hq : (qK K : ℝ) ≠ 0 := (qK_cast_pos (K := K)).ne'
  have hnorm : ((primeTuples K t).card : ℝ) * (qK K : ℝ) ^ (m-∑ i, t i) /
      (Fintype.card (degreeLT K m) : ℝ) = (primeTuples K t).card / (qK K : ℝ)^(∑ i, t i) := by
    rw [card_degreeLTK, Nat.cast_pow]
    apply (div_eq_div_iff (pow_ne_zero _ hq) (pow_ne_zero _ hq)).mpr
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
  have hpt (x : degreeLT K n) :
      wAvg (fun w : degreeLT K m => g (x + axisShiftEl π hdeg w) *
        conductorWeight t (rows τ c a (monicOfDegLT n (x + axisShiftEl π hdeg w)).1)) =
        g x * ((primeTuples K t).card / (qK K : ℝ)^(∑ i, t i)) := by
    simp_rw [hinv, monicOfDegLT_add]
    unfold wAvg
    change (∑ w : degreeLT K m, g x * conductorWeight t (rows τ c a
      ((monicOfDegLT n x).1 + π * w.1 ^ 2))) / _ = _
    rw [← Finset.mul_sum, dilated_weight_fibre_sum t c a τ π _ hinj hslope hunit hm, mul_div_assoc, hnorm]
  simp_rw [hpt]
  unfold wAvg
  rw [← Finset.sum_mul]
  ring

theorem dilated_weight_mean {k n m : ℕ} (t : Fin k → ℕ)
    (τ π : K[X]) (c a : Fin k → K[X]) (hinj : Function.Injective t)
    (hslope : ∀ p ∈ primeTuples K t, ∀ i, IsCoprime (p i) (c i))
    (hunit : ∀ p ∈ primeTuples K t, ∀ i, IsCoprime (p i) (axisDet τ π))
    (hm : ∑ i, t i ≤ m) (hdeg : π.natDegree+2*m ≤ n+1) :
    wAvg (fun x => conductorWeight t (rows τ c a (monicOfDegLT n x).1)) =
      (primeTuples K t).card / (qK K : ℝ) ^ (∑ i, t i) := by
  have hp : (Fintype.card (degreeLT K n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa [wAvg, hp] using dilated_weight_mean_against_invariant t τ π c a hinj hslope hunit
    hm hdeg (fun _ => 1) (fun _ _ => rfl)

theorem dilated_weight_mixed_mean {k n m : ℕ} (t : Fin k → ℕ)
    (π τ : K[X]) (c a : Fin k → K[X]) (hinj : Function.Injective t)
    (hslope : ∀ p ∈ primeTuples K t, ∀ i, IsCoprime (p i) (c i))
    (hunit : ∀ p ∈ primeTuples K t, ∀ i, IsCoprime (p i) (axisDet τ π))
    (hm : ∑ i, t i ≤ m) (hp : π.natDegree+2*m ≤ n+1) (ht : τ.natDegree+2*m ≤ n+1) :
    wAvg (fun x => conductorWeight t (rows π c a (monicOfDegLT n x).1) *
      conductorWeight t (rows τ c a (monicOfDegLT n x).1)) =
      ((primeTuples K t).card / (qK K : ℝ) ^ (∑ i, t i))^2 := by
  have hinv (x : degreeLT K n) (w : degreeLT K m) :
      conductorWeight t (rows π c a (monicOfDegLT n (x + axisShiftEl π hp w)).1) =
        conductorWeight t (rows π c a (monicOfDegLT n x).1) := by
    apply congrArg (conductorWeight t)
    funext i
    simp only [rows, monicOfDegLT_add]
    exact axisD_dil_shift π (c i) _ (a i) w.1
  rw [dilated_weight_mean_against_invariant t τ π c a hinj hslope hunit hm hp _ hinv,
    dilated_weight_mean t π τ c a hinj hslope (fun p hp i => by
      rw [axisDet_symm π τ]; exact hunit p hp i) hm ht, sq]

/-- The true Möbius correlation on the full space at fixed slopes, after
averaging over transverse axes. Includes all CRT moments and the local
fibre estimate. Only the common-prime density remains as a separate input. -/
theorem dilated_full_mean_le {ι : Type*} [Fintype ι] [Nontrivial ι]
    {k n r d m δ H J D W y a e : ℕ} (budget : DilatedBudget K k n r d m δ H J D W y a e)
    (π : ι → K[X]) (hπ : ∀ j, π j ∈ monicIrredFinsetK K r) (hπinj : Function.Injective π)
    (c a₀ : Fin k → K[X]) (hcm : ∀ i, (c i).Monic) (hδ : ∀ i, (c i).natDegree ≤ δ)
    (ha : ∀ i, (a₀ i).natDegree < n) (hs : ∀ j i, (axisD (π j) (a₀ i)).natDegree < d)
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
    have hd (i : Fin k) := dil_axisD_monic_and_deg (hp j).1 (hp j).2.2 budget.odd
      (hcm i) F.2.1 F.2.2 (ha i)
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
    apply (weighted_dilated_axis_le budget (π j) (hp j).1 (hp j).2.1 (hp j).2.2
      c a₀ hcm hδ ha (hs j) (hlocal j) (conductorWeight t) M hM (hw j) ?_).trans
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


/-- Pass from a dilated correlation to the unweighted fixed-shift-one correlation. -/
theorem shift_one_mean_le_dilated {k n : ℕ} (b S R : Fin k → K[X])
    (hfac : ∀ i, b i = S i * R i ^ 2) (hS : ∀ i, Squarefree (S i)) :
    |wAvg (fun x : degreeLT K n => ((∏ i, muK (b i * (monicOfDegLT n x).1 + 1) : ℤ) : ℝ))| ≤
      |wAvg (dilCorrIntegrandK (S*R) S n)| := by
  simpa only [one_mul, wAvg] using
    weighted_product_le_of_class_factors (X := degreeLT K n) (fun _ => 1)
      (fun i x => muK (b i * (monicOfDegLT n x).1 + 1))
      (fun i x => muK (((S*R) i)^2 * (monicOfDegLT n x).1 + S i)) (fun i => muK (S i))
      |wAvg (dilCorrIntegrandK (S*R) S n)| (fun i => abs_muK_le_one (S i))
      (fun i x => by simpa only [mul_one, Pi.mul_apply] using
        (Part36a.mobius_frob_freeze_identity_Fq (hfac i) (hS i) isCoprime_one_right (monicOfDegLT n x).1).1)
      (by simp only [one_mul, wAvg, dilCorrIntegrandK]; exact le_rfl)

/-- The original squarefree-core specialization. -/
theorem shift_one_full_mean_le {ι : Type*} [Fintype ι] [Nontrivial ι]
    {k n r d m δ H J D W y a e : ℕ} (budget : DilatedBudget K k n r d m δ H J D W y a e)
    (π : ι → K[X]) (hπ : ∀ j, π j ∈ monicIrredFinsetK K r) (hπinj : Function.Injective π)
    (b S R : Fin k → K[X]) (hfac : ∀ i, b i = S i * R i ^ 2)
    (hS : ∀ i, Squarefree (S i)) (hSm : ∀ i, (S i).Monic) (hRm : ∀ i, (R i).Monic)
    (hR : ∀ i, (R i).natDegree ≤ J) (hδ : ∀ i, (S i * R i).natDegree ≤ δ)
    (ha : ∀ i, (S i).natDegree < n) (hs : ∀ j i, (axisD (π j) (S i)).natDegree < d)
    (t : Fin k → ℕ) (ht : Function.Injective t) (hsep : ∀ i, 2*r < t i)
    (hmark : ∀ i, W < t i ∧ t i < y) (htot : ∑ i, t i ≤ m)
    (E : ℝ) (hE : 0 ≤ E)
    (hcollision : ∀ j, probMonicDegK K n (commonPrime (π j) (S*R) S J) ≤ E) :
    |wAvg (fun x : degreeLT K n => ((∏ i, muK (b i * (monicOfDegLT n x).1 + 1) : ℤ) : ℝ))| ≤
      ((d + δ : ℕ) : ℝ)^k * (2*n : ℝ)^k *
      (dilAxisError K k d m δ H J D a + E + 1 / Real.sqrt (Fintype.card ι : ℝ)) := by
  apply (shift_one_mean_le_dilated b S R hfac hS).trans
  exact dilated_full_mean_le budget π hπ hπinj (S*R) S (fun i => (hSm i).mul (hRm i)) hδ ha hs
    (fun j F i P _ hPi hPdeg hPD => Part37b.not_dvd_slope_of_large_dil_conductor
      (mem_monicIrredFinsetK_iff.mp (hπ j)).1.ne_zero (hS i) (hRm i).ne_zero
      ((mem_monicIrredFinsetK_iff.mp (hπ j)).2.2 ▸ budget.r_le) (hR i) hPi hPdeg F.1 hPD)
    t ht hsep hmark htot E hE hcollision

open Filter Part39d Part39l Part37b
open scoped Topology

/-- Uniform exponential saving for every distinct retained pair of slopes,
through the positive linear bandwidth. -/
theorem dilated_pair_sqrt_F2 :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, B ≤ n/1000 →
      ∀ c₀ a₀ : Fin 2 → (ZMod 2)[X], (∀ i, (c₀ i).Monic) → (∀ i, (c₀ i).natDegree ≤ B) →
      (∀ i, (a₀ i).natDegree ≤ 2*B) →
      c₀ 1 ^ 2 * a₀ 0 + c₀ 0 ^ 2 * a₀ 1 ≠ 0 →
      (∀ (π : (ZMod 2)[X]), π ∈ monicIrredFinsetK (ZMod 2) (witnessRadius 2 n) →
        ∀ (F : MonicDegK (ZMod 2) n) (i : Fin 2) (P : (ZMod 2)[X]), Irreducible P →
          4*witnessRadius 2 n < P.natDegree → P ∣ rows π c₀ a₀ F.1 i → ¬ P ∣ c₀ i) →
      |wAvg (dilCorrIntegrandK c₀ a₀ n)| ≤ Real.exp (-c*Real.sqrt n) := by
  classical
  obtain ⟨c,hc,C,hC,hcert⟩ := linear_certificate_eventually
  let v := min c (Real.log 2 / 6000)
  have hv : 0 < v := lt_min hc (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (4*(C+3))
  refine ⟨v/2,by positivity,?_⟩
  filter_upwards [hcert, witnessRadius_eventually 2 3000, eventually_ge_atTop 10,
    eventually_ge_atTop N, absorb_polynomial (P := 2) hv, absorb_polynomial (P := 6) hv] with n hn hradius hn10 hnN hpoly2 hpoly6
  intro B hB c₀ a₀ hcm hcdeg hadeg hV hlocal
  let r := witnessRadius 2 n
  let d := (n+r)/2
  let m := n-d
  let X := Real.exp (-v * Real.sqrt n)
  have hX : 0 < X := Real.exp_pos _
  obtain ⟨hr,hroot,hIq,hIqerr,a,ha⟩ := hn
  change 1 < Iq (ZMod 2) r at hIq
  obtain ⟨ht,hmark,htot,budget,herr⟩ := ha B hB
  have hodd : n+r=2*d+1 := budget.odd
  have hsplit : d+m=n := budget.split
  have hrad : 30000 * r ^ 2 ≤ n := by simpa [r] using hradius.2.1
  have hlin : r+4*B < d := by
    have hrr : r ≤ r^2 := by nlinarith [Nat.zero_le ((r-1)^2)]
    omega
  have hsmall : d+B ≤ n := by have := budget.dilSize; omega
  have hq : qK (ZMod 2) = 2 := by decide
  have herrX : Real.exp (-c*Real.sqrt n) ≤ X :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (Real.sqrt_nonneg _))
  have hIqX := hIqerr.trans herrX
  have hden : 0 < Real.sqrt (Iq (ZMod 2) r : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < Iq (ZMod 2) r by omega))
  have hsq : (n:ℝ)^2 * (1 / Real.sqrt (Iq (ZMod 2) r : ℝ)) ≤ 1 :=
    ((mul_le_mul_of_nonneg_left hIqX (sq_nonneg _)).trans hpoly2).trans
      (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hv.le (Real.sqrt_nonneg n)]))
  have hbig : 4 ≤ Iq (ZMod 2) r := by
    have h := mul_le_mul_of_nonneg_right hsq hden.le
    rw [mul_assoc,one_div_mul_cancel hden.ne',mul_one,one_mul] at h
    have hnR : (10:ℝ) ≤ n := by exact_mod_cast hn10
    have hs : (2:ℝ) ≤ Real.sqrt (Iq (ZMod 2) r : ℝ) := by nlinarith
    have hs2 := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2) hs
    rw [← sq (Real.sqrt (Iq (ZMod 2) r : ℝ)),Real.sq_sqrt (by positivity)] at hs2
    exact_mod_cast (by linarith : (4:ℝ) ≤ Iq (ZMod 2) r)
  let V := c₀ 1^2 * a₀ 0 + c₀ 0^2 * a₀ 1
  have hVdeg : V.natDegree ≤ 4*B := by
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le <;> apply Polynomial.natDegree_mul_le.trans <;> rw [Polynomial.natDegree_pow] <;>
      have := hcdeg 0 <;> have := hcdeg 1 <;> have := hadeg 0 <;> have := hadeg 1 <;> omega
  let Ax := ↥(admissibleAxes r V)
  have hcard : Iq (ZMod 2) r ≤ Fintype.card Ax + 1 := by
    rw [show Fintype.card Ax = (admissibleAxes r V).card from Fintype.card_coe _]
    exact admissibleAxes_card hV
  let _ : Nontrivial Ax := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hp (j : Ax) := admissibleAxes_spec j.2
  have hπ (j : Ax) : j.1 ∈ monicIrredFinsetK (ZMod 2) r :=
    mem_monicIrredFinsetK_iff.mpr ⟨(hp j).1, (hp j).2.1, (hp j).2.2.1⟩
  have hDelta (j : Ax) : (axisD j.1 V).natDegree ≤ d :=
    (Part32c.axisD_natDegree_le (hp j).2.2.1.le hVdeg).trans (by omega)
  have hcol (j : Ax) : probMonicDegK (ZMod 2) n (commonPrime j.1 c₀ a₀ (4*r)) ≤
        (d : ℝ) * ((qK (ZMod 2) : ℝ)^(4*r))⁻¹ := by
    apply (commonPrime_pair_le (hp j).1 (hp j).2.1 (hp j).2.2.1 hodd hsplit (by omega)
      c₀ a₀ (by simp only [V,axisD_add,axisD_mul_sq]) (hp j).2.2.2 (hDelta j) ?_).trans
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hDelta j) (by positivity)
    · intro F p _ hpi hpd hdiv
      exact hlocal j.1 (hπ j) F 0 p hpi hpd hdiv
  have hraw := dilated_full_mean_le (ι := Ax) budget (fun j : Ax => j.1) hπ Subtype.val_injective
    c₀ a₀ hcm hcdeg (fun i => (hadeg i).trans_lt (by omega))
    (fun j i => (Part32c.axisD_natDegree_le (hp j).2.2.1.le (hadeg i)).trans_lt (by omega))
    (fun j F i p _ hpirr hpdeg hdiv => hlocal j.1 (hπ j) F i p hpirr hpdeg hdiv)
    _ ht (fun i => (hmark i).1) (fun i => (hmark i).2) htot _ (by positivity) hcol
  have haxpos : 0 < Real.sqrt (Fintype.card Ax : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hrec : 1 / Real.sqrt (Fintype.card Ax : ℝ) ≤ 2 * (1 / Real.sqrt (Iq (ZMod 2) r : ℝ)) := by
    have hh : (Iq (ZMod 2) r : ℝ) ≤ 4 * (Fintype.card Ax : ℝ) := by
      exact_mod_cast (show Iq (ZMod 2) r ≤ 4*Fintype.card Ax by omega)
    have hhh := Real.sqrt_le_sqrt hh
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)] at hhh
    norm_num at hhh
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ haxpos hden, one_mul]
    exact hhh
  have hdec : ((qK (ZMod 2) : ℝ)^(4*r))⁻¹ ≤ X := by
    rw [hq]; change ((2:ℝ)^(4*r))⁻¹ ≤ X
    rw [← zpow_natCast, ← zpow_neg, ← Real.rpow_intCast,
      Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    push_cast
    have hlo := mul_le_mul_of_nonneg_left hroot (by positivity : (0:ℝ) ≤ Real.log 2/6000)
    have hmin := mul_le_mul_of_nonneg_right (show v ≤ Real.log 2/6000 from min_le_right ..) (Real.sqrt_nonneg n)
    nlinarith [mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) (Nat.cast_nonneg r)]
  have hcolX : (d:ℝ)*((qK (ZMod 2) : ℝ)^(4*r))⁻¹ ≤ (n:ℝ)*X :=
    mul_le_mul (by exact_mod_cast (show d ≤ n by omega)) hdec (by positivity) (by positivity)
  have heX := herr.trans (mul_le_mul_of_nonneg_left herrX hC.le)
  have hrecX := hrec.trans (mul_le_mul_of_nonneg_left hIqX (by norm_num : (0:ℝ) ≤ 2))
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have hcombined : dilAxisError (ZMod 2) 2 d m B (16*r) (4*r) (128*r^2) a +
      (d:ℝ)*((qK (ZMod 2) : ℝ)^(4*r))⁻¹ + 1/Real.sqrt (Fintype.card Ax : ℝ) ≤ (C+3)*n*X := by
    refine (add_le_add (add_le_add heX hcolX) hrecX).trans ?_
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn1 (show 0≤C+2 by linarith)) hX.le
    linarith only [hh]
  have hnr : ((d+B : ℕ) : ℝ) ≤ n := by exact_mod_cast hsmall
  have hC' : 4*(C+3) ≤ (n:ℝ) := hN.le.trans (by exact_mod_cast hnN)
  calc _ ≤ _ := hraw
       _ ≤ ((d+B : ℕ) : ℝ)^2*(2*n:ℝ)^2*((C+3)*n*X) :=
         mul_le_mul_of_nonneg_left hcombined (by positivity)
       _ ≤ (n:ℝ)^2*(2*n:ℝ)^2*((C+3)*n*X) := by gcongr
       _ = (n:ℝ)^5 * (4*(C+3)) * X := by ring
       _ ≤ (n:ℝ)^5 * n * X := by gcongr
       _ = (n:ℝ)^6 * X := by ring
       _ ≤ _ := hpoly6

/-- Positive linear bandwidth for a retained pair at shift one. -/
theorem retained_pair_sqrt_F2 :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, B ≤ n/1000 →
      ∀ b : Fin 2 → (ZMod 2)[X], (∀ i, (b i).Monic) → (∀ i, (b i).natDegree ≤ B) →
      b 0 ≠ b 1 →
      (∀ i, ¬ ∃ s : (ZMod 2)[X], s.Monic ∧ 4*witnessRadius 2 n+1 ≤ s.natDegree ∧ s^2 ∣ b i) →
      |wAvg (fun x : degreeLT (ZMod 2) n =>
        ((∏ i, muK (b i * (monicOfDegLT n x).1 + 1) : ℤ) : ℝ))| ≤
        Real.exp (-c*Real.sqrt n) := by
  classical
  obtain ⟨c,hc,h⟩ := dilated_pair_sqrt_F2
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  intro B hB b hbM hbdeg hbne hkeep
  choose S R hSm hS hRm hfac hR hlocal using
    fun i => exists_retained_slope_of_no_large_square (hbM i) (hkeep i)
  have hdeg (i : Fin 2) : (S i).natDegree + 2*(R i).natDegree ≤ B := by
    have h₁ := hbdeg i
    rwa [hfac i,Polynomial.natDegree_mul (hSm i).ne_zero (pow_ne_zero _ (hRm i).ne_zero),
      Polynomial.natDegree_pow] at h₁
  refine (shift_one_mean_le_dilated b S R hfac hS).trans
    (hn B hB (S*R) S (fun i => (hSm i).mul (hRm i)) ?_ ?_ ?_ ?_)
  · intro i
    change (S i * R i).natDegree ≤ B
    rw [Polynomial.natDegree_mul (hSm i).ne_zero (hRm i).ne_zero]
    have := hdeg i; omega
  · intro i; have := hdeg i; omega
  · have he : ((S*R) 1)^2 * S 0 + ((S*R) 0)^2 * S 1 = pairInput b S := by
      simp only [Pi.mul_apply,pairInput,hfac]; ring
    rw [he]; exact pairInput_ne_zero hbne hSm
  · intro π hp F i P hPi hPdeg hPD
    have hp' := mem_monicIrredFinsetK_iff.mp hp
    exact hlocal i π F.1 P hp'.1.ne_zero (by rw [hp'.2.2]; omega) hPi hPdeg hPD

end SuperPolyChar2.Part39m
