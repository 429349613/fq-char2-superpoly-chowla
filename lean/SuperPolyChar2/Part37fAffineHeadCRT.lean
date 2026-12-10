import SuperPolyChar2.Part37eLiouvilleTransfer

/-! # The compatible residue class of a tuple of primitive affine forms -/

namespace SuperPolyChar2.Part37

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b1 Char2Chowla.Part27b2A Char2Chowla.Part27b2C
open SuperPolyChar2.Part32a SuperPolyChar2.Part34 SuperPolyChar2.Part36b2b SuperPolyChar2.Part36b1b
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance fintypePart37fAffineHeadCRT1 (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

omit [Fintype K] [CharP K 2] in
/-- One simultaneous solution determines every solution, including when the
square-divisor moduli have common primes and the slopes are all different. -/
theorem compatible_affine_class {L : ℕ} (b h d : Fin L → K[X]) (hd : ∀ i, (d i).Monic)
    (hcop : ∀ i, IsCoprime (b i) (h i)) {r : K[X]}
    (hr : ∀ i, (d i)^2 ∣ b i*r+h i) (F : K[X]) :
    (∀ i, (d i)^2 ∣ b i*F+h i) ↔ (tupleLcmK d)^2 ∣ F-r := by
  rw [tupleLcmK_sq_dvd_iff hd]
  refine forall_congr' (fun i => ?_)
  obtain ⟨u,v,huv⟩ := hcop i
  obtain ⟨t,ht⟩ := hr i
  have hunit : IsCoprime (b i) (d i) :=
    ⟨u-v*r,v*(d i*t),by linear_combination huv - v*ht⟩
  constructor
  · intro hF
    apply hunit.pow_right.symm.dvd_of_dvd_mul_left
    simpa only [show b i*F+h i-(b i*r+h i) = b i*(F-r) by ring] using dvd_sub hF (hr i)
  · intro hc
    rw [show b i*F+h i = b i*(F-r)+(b i*r+h i) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hc _) (hr i)

/-- Exact product-to-tuple expansion; degrees and slopes may differ by slot. -/
theorem affine_head_tuple_expansion {L J : ℕ} (b h : Fin L → K[X]) (F : K[X]) :
    (∏ i, lambdaHeadK K J (b i*F+h i)) =
      ∑ d ∈ Fintype.piFinset (fun _ : Fin L => monicDegLeFinsetK K J),
        if ∀ i, (d i)^2 ∣ b i*F+h i then
          ∏ i, muK ((b i*F+h i) /ₘ (d i)^2) else 0 := by
  simp only [lambdaHeadK, Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hall : ∀ i, (d i)^2 ∣ b i*F+h i
  · simp [hall]
  · simp only [hall, ↓reduceIte]
    push Not at hall
    obtain ⟨i,hi⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end SuperPolyChar2.Part37

namespace SuperPolyChar2.Part37
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b1 Char2Chowla.Part27b2A Char2Chowla.Part27b2C
open SuperPolyChar2.Part32a SuperPolyChar2.Part34 SuperPolyChar2.Part36b2b
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance fintypePart37fAffineHeadCRT2 (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

/-- Normalized Möbius correlation of affine forms with arbitrary polynomial slopes. -/
noncomputable def affineMuCorrK {L : ℕ} (b h : Fin L → K[X]) (n : ℕ) : ℝ :=
  (1/(qK K : ℝ)^n) * ((∑ F : MonicDegK K n, ∏ i, muK (b i * F.1 + h i) : ℤ) : ℝ)

omit [CharP K 2] in
/-- Reparameterize the entire compatible common residue class at once. -/
theorem affine_head_term_eq {L n : ℕ} (b h : Fin L → K[X]) (d : Fin L → K[X])
    (hd : ∀ i, (d i).Monic) (hcop : ∀ i, IsCoprime (b i) (h i)) {r : K[X]} (hr : ∀ i, (d i) ^ 2 ∣ b i*r + h i)
    (hDle : 2 * (tupleLcmK d).natDegree ≤ n) :
    let D := tupleLcmK d
    let δ := D.natDegree
    let r₀ := r %ₘ D ^ 2
    let c : Fin L → K[X] := fun i => D /ₘ d i
    let a : Fin L → K[X] := fun i => (b i*r₀ + h i) /ₘ (d i) ^ 2
    (1 / (qK K : ℝ) ^ n) *
      ((∑ F : MonicDegK K n,
          if ∀ i : Fin L, (d i) ^ 2 ∣ b i*F.1 + h i
          then ∏ i : Fin L, muK ((b i*F.1 + h i) /ₘ (d i) ^ 2) else 0 : ℤ) : ℝ) =
      (1 / (qK K : ℝ) ^ (2 * δ)) * affineMuCorrK (fun i => b i*(c i)^2) a (n - 2 * δ) := by
  intro D δ r₀ c a
  have hDm : D.Monic := lcmModK_monic d
  have hD2m : (D ^ 2).Monic := hDm.pow 2
  have hD2deg : (D ^ 2).natDegree = 2 * δ := hDm.natDegree_pow 2
  have hr₀_diff : D ^ 2 ∣ r - r₀ :=
    ⟨r /ₘ D ^ 2, by dsimp only [r₀]; linear_combination (Polynomial.modByMonic_add_div r (D ^ 2)).symm⟩
  have hr₀ : ∀ i, (d i) ^ 2 ∣ b i*r₀ + h i := fun i => by
    have hdiD : (d i) ^ 2 ∣ D ^ 2 := pow_dvd_pow_of_dvd (dvd_lcmModK (hd i)) 2
    rw [show b i*r₀ + h i = (b i*r + h i) - b i*(r - r₀) by ring]
    exact dvd_sub (hr i) (dvd_mul_of_dvd_right (dvd_trans hdiD hr₀_diff) _)
  have hdc : ∀ i, d i * c i = D := fun i => by
    have hdiv := Polynomial.modByMonic_add_div D (d i)
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd (hd i)).mpr (dvd_lcmModK (hd i)), zero_add] at hdiv
  have hda : ∀ i, (d i) ^ 2 * a i = b i*r₀ + h i := fun i => by
    have hdiv := Polynomial.modByMonic_add_div (b i*r₀ + h i) ((d i) ^ 2)
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd ((hd i).pow 2)).mpr (hr₀ i), zero_add] at hdiv
  have hpow : (1 / (qK K : ℝ) ^ n) = (1 / (qK K : ℝ) ^ (2 * δ)) * (1 / (qK K : ℝ) ^ (n - 2 * δ)) := by
    rw [one_div_mul_one_div, ← pow_add, Nat.add_sub_of_le hDle]
  unfold affineMuCorrK
  rw [hpow, mul_assoc]; congr 1; congr 1; congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hfilt : (Finset.univ : Finset (MonicDegK K n)).filter (fun F => ∀ i : Fin L, (d i) ^ 2 ∣ b i*F.1 + h i) =
      (Finset.univ : Finset (MonicDegK K n)).filter (fun F => D ^ 2 ∣ F.1 - r₀) := by
    ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact compatible_affine_class b h d hd hcop hr₀ F.1
  rw [hfilt]
  have hk_le : 2 * δ ≤ n := hDle
  have hr₀_lt : ∀ G : MonicDegK K (n - 2 * δ), r₀.degree < (D ^ 2 * G.1).degree := fun G => by
    have h0 : D ^ 2 * G.1 ≠ 0 := mul_ne_zero hD2m.ne_zero G.2.1.ne_zero
    have hdeg : (D ^ 2 * G.1).natDegree = n := by
      rw [Polynomial.natDegree_mul hD2m.ne_zero G.2.1.ne_zero, hD2deg, G.2.2]; omega
    rw [Polynomial.degree_eq_natDegree h0, hdeg]
    exact lt_of_lt_of_le (Polynomial.degree_modByMonic_lt r hD2m)
      (by rw [Polynomial.degree_eq_natDegree hD2m.ne_zero, hD2deg]; exact_mod_cast hk_le)
  symm
  refine Finset.sum_bij (fun G _ => ⟨D ^ 2 * G.1 + r₀, (hD2m.mul G.2.1).add_of_left (hr₀_lt G), by
    rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt (hr₀_lt G)),
      Polynomial.natDegree_mul hD2m.ne_zero G.2.1.ne_zero, hD2deg, G.2.2]; omega⟩) ?_ ?_ ?_ ?_
  · intro G _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change D ^ 2 ∣ D ^ 2 * G.1 + r₀ - r₀; rw [add_sub_cancel_right]; exact dvd_mul_right _ _
  · intro G₁ _ G₂ _ heq
    exact Subtype.ext (mul_left_cancel₀ hD2m.ne_zero (add_right_cancel (congrArg Subtype.val heq)))
  · intro F hF
    set G := (F.1 - r₀) /ₘ D ^ 2
    have hDG : D ^ 2 * G = F.1 - r₀ := by
      have hdiv := Polynomial.modByMonic_add_div (F.1 - r₀) (D ^ 2)
      rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hD2m).mpr (Finset.mem_filter.mp hF).2, zero_add] at hdiv
    have hr₀_ltF : r₀.degree < F.1.degree := by
      rw [Polynomial.degree_eq_natDegree F.2.1.ne_zero, F.2.2]
      exact lt_of_lt_of_le (Polynomial.degree_modByMonic_lt r hD2m)
        (by rw [Polynomial.degree_eq_natDegree hD2m.ne_zero, hD2deg]; exact_mod_cast hDle)
    have hFr_mon : (F.1 - r₀).Monic := by
      rw [sub_eq_add_neg]; exact F.2.1.add_of_left (by rwa [Polynomial.degree_neg])
    have hFr_deg : (F.1 - r₀).natDegree = n := by
      rw [sub_eq_add_neg, Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_neg])), F.2.2]
    have hG0 : G ≠ 0 := fun h0 => hFr_mon.ne_zero (by rw [← hDG, h0, mul_zero])
    have hGm : G.Monic := by
      have hl := congrArg Polynomial.leadingCoeff hDG
      rw [Polynomial.leadingCoeff_mul, hD2m.leadingCoeff, one_mul, hFr_mon.leadingCoeff] at hl; exact hl
    have hGd : G.natDegree = n - 2 * δ := by
      have hd' := congrArg Polynomial.natDegree hDG
      rw [Polynomial.natDegree_mul hD2m.ne_zero hG0, hD2deg, hFr_deg] at hd'; omega
    refine ⟨⟨G, hGm, hGd⟩, Finset.mem_univ _, Subtype.ext ?_⟩
    change D ^ 2 * G + r₀ = F.1; rw [hDG, sub_add_cancel]
  · intro G _
    refine Finset.prod_congr rfl (fun i _ => ?_); congr 1
    have heq : b i*(D ^ 2 * G.1 + r₀) + h i = (d i)^2 * (b i*(c i)^2 * G.1 + a i) := by
      calc _ = b i*((d i*c i)^2)*G.1 + (d i)^2*a i := by rw [hdc i,hda i]; ring
           _ = _ := by ring
    rw [heq, Polynomial.mul_divByMonic_cancel_left _ ((hd i).pow 2)]

end SuperPolyChar2.Part37

namespace SuperPolyChar2.Part37

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open Char2Chowla.Part27b1 Char2Chowla.Part27b2A Char2Chowla.Part27b2C
open SuperPolyChar2.Part32a SuperPolyChar2.Part34 SuperPolyChar2.Part36b2b SuperPolyChar2.Part36b1b
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance fintypePart37fAffineHeadCRT3 (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

/-- Every primitive compatible tuple contributes one normalized correlation.
For an incompatible tuple this coefficient is exactly zero. -/
noncomputable def affineHeadClass {L : ℕ} (b h d : Fin L → K[X]) (n : ℕ) : ℝ :=
  if hc : ∃ r : K[X], ∀ i, (d i)^2 ∣ b i*r+h i then
    let D := tupleLcmK d
    let r₀ := hc.choose %ₘ D^2
    affineMuCorrK (fun i => b i*(D /ₘ d i)^2)
      (fun i => (b i*r₀ + h i) /ₘ (d i)^2) (n - 2*D.natDegree)
  else 0

/-- Exact simultaneous head mean over unequal affine slopes, weighted by the
square of their common least common multiple. -/
theorem affine_head_mean_eq {L n J : ℕ} (b h : Fin L → K[X])
    (hc : ∀ i, IsCoprime (b i) (h i)) (hsize : 2*(L*J) ≤ n) :
    (1/(qK K:ℝ)^n) * ((∑ F : MonicDegK K n,
      ∏ i, lambdaHeadK K J (b i*F.1+h i) : ℤ) : ℝ) =
    ∑ d ∈ Fintype.piFinset (fun _ : Fin L => monicDegLeFinsetK K J),
      affineHeadClass b h d n / (qK K:ℝ)^(2*(tupleLcmK d).natDegree) := by
  classical
  simp_rw [affine_head_tuple_expansion b h]
  rw [Finset.sum_comm, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hm i := mem_monicDegLeFinsetK.mp (Fintype.mem_piFinset.mp hd i)
  have hdeg : (tupleLcmK d).natDegree ≤ L*J :=
    (natDegree_lcmModK_le_sum (fun i => (hm i).1)).trans
      ((Finset.sum_le_sum (fun i _ => (hm i).2)).trans_eq (by simp))
  unfold affineHeadClass
  split_ifs with hsol
  · simpa only [one_div_mul_eq_div] using
      affine_head_term_eq (n:=n) b h d (fun i => (hm i).1) hc hsol.choose_spec (by omega)
  · have hz (F : MonicDegK K n) : ¬ ∀ i, (d i)^2 ∣ b i*F.1+h i := fun he => hsol ⟨_,he⟩
    simp [hz]

/-- A bound uniform in the compatible primitive Möbius classes transfers
with a constant independent of the cutoff and of every original slope. -/
theorem affine_head_mass_transfer (L p : ℕ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n J : ℕ} (b h : Fin L → K[X]) (E : ℝ),
      0 ≤ E → (∀ i, IsCoprime (b i) (h i)) → 2*(L*J) ≤ n →
      (∀ d ∈ Fintype.piFinset (fun _ : Fin L => monicDegLeFinsetK K J),
        |affineHeadClass b h d n| ≤ E*((monicDivisorsK (tupleLcmK d)).card:ℝ)^p) →
      |(1/(qK K:ℝ)^n) * ((∑ F : MonicDegK K n, ∏ i, lambdaHeadK K J (b i*F.1+h i) : ℤ):ℝ)| ≤
        E*C := by
  obtain ⟨C,hC,hmass⟩ := weighted_lcm_tuple_mass_le (K:=K) L p hL
  refine ⟨C,hC,?_⟩
  intro n J b h E hE hc hs herr
  let S := Fintype.piFinset (fun _ : Fin L => monicDegLeFinsetK K J)
  let w := fun d : Fin L → K[X] => ((monicDivisorsK (tupleLcmK d)).card:ℝ)^p
  have hweight := hmass S (fun _ hd i => (mem_monicDegLeFinsetK.mp (Fintype.mem_piFinset.mp hd i)).1)
    w (fun _ _ => le_rfl)
  rw [affine_head_mean_eq b h hc hs]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ d ∈ S, E*(w d/(qK K:ℝ)^(2*(tupleLcmK d).natDegree)) := by
           apply Finset.sum_le_sum
           intro d hd
           rw [abs_div, abs_of_nonneg (pow_nonneg (qK_cast_pos (K:=K)).le _), ← mul_div_assoc]
           exact div_le_div_of_nonneg_right (herr d hd) (by positivity [qK_cast_pos (K:=K)])
       _ = E*∑ d ∈ S, w d/(qK K:ℝ)^(2*(tupleLcmK d).natDegree) := (Finset.mul_sum ..).symm
       _ ≤ _ := mul_le_mul_of_nonneg_left hweight hE

/-- A bound on each square-class Möbius correlation transfers to the full
Liouville correlation, with the explicit probability of the omitted tails. -/
theorem affine_liouville_mass_transfer (L p : ℕ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n B J : ℕ} (b h : Fin L → K[X]) (E : ℝ),
      0 ≤ E → 4 ≤ n → 2*B+2 ≤ n → (∀ i, (b i).Monic) →
      (∀ i, (b i).natDegree ≤ B) → (∀ i, IsCoprime (b i) (h i)) →
      (∀ i, (h i).natDegree ≤ n+B+1) → 2*(L*J) ≤ n →
      (∀ d ∈ Fintype.piFinset (fun _ : Fin L => monicDegLeFinsetK K J),
        |affineHeadClass b h d n| ≤ E*((monicDivisorsK (tupleLcmK d)).card:ℝ)^p) →
      |(∑ F : MonicDegK K n, ((∏ i, lambdaK (b i*F.1+h i):ℤ):ℝ)) / (qK K:ℝ)^n| ≤
        E*C + 2*L*(2*((qK K:ℝ)^J)⁻¹ +
          2*(qK K:ℝ)^(((n+B+1)/2:ℕ):ℝ)/(qK K:ℝ)^n) := by
  obtain ⟨C,hC,happly⟩ := affine_head_mass_transfer (K := K) L p hL
  refine ⟨C,hC,?_⟩
  intro n B J b h E hE hn hB hbm hbB hc hdeg hfit hoff
  let X := ∑ F : MonicDegK K n, ((∏ i, lambdaK (b i*F.1+h i):ℤ):ℝ)
  let Y := ∑ F : MonicDegK K n, ((∏ i, lambdaHeadK K J (b i*F.1+h i):ℤ):ℝ)
  let Q := (qK K:ℝ)^n
  have hq := qK_cast_pos (K:=K)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hhd := happly b h E hE hc hfit hoff
  have hhd' : |Y|/Q ≤ E*C := by
    simpa only [Y,Q,Int.cast_sum,one_div_mul_eq_div,abs_div,abs_of_pos hQ] using hhd
  have htl := lambda_product_mean_truncation_le (J := J) hn hB b h hbm hbB hc hdeg
  change |X/Q| ≤ _
  rw [abs_div, abs_of_pos hQ]
  have hsub : |X| ≤ |Y|+|X-Y| := by simpa using abs_add_le Y (X-Y)
  calc _ ≤ (|Y|+|X-Y|)/Q := div_le_div_of_nonneg_right hsub hQ.le
       _ = |Y|/Q + |X-Y|/Q := add_div .. 
       _ ≤ _ := add_le_add hhd' htl

end SuperPolyChar2.Part37
