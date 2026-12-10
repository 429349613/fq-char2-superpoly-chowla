import SuperPolyChar2.Part34b2aDilatedGoodFibre
import SuperPolyChar2.Part39jDilatedWitnessFibre

/-! # Even-parity axis distributions and moving-conductor arithmetic progressions -/

namespace SuperPolyChar2.Part39q

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A Char2Chowla.Part27b1A Char2Chowla.Part27b1
open Char2Chowla.Part27b2A Char2Chowla.Part27b2C Char2Chowla.Part27b2D
open SuperPolyChar2.Part32a SuperPolyChar2.Part32c SuperPolyChar2.Part32d SuperPolyChar2.Part34
open SuperPolyChar2.Part39j
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance part39qEvenAxisInst1 (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (degreeLT F n) := fintypeDegreeLTK F n

noncomputable local instance part39qEvenAxisInst2 (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n

/-- For an even total degree, every fibre of an axis projection has at most
the number of square translations. An injective relabeling of the rows is allowed. -/
theorem even_projection_le {n r₀ dD mW : ℕ} {π : K[X]}
    (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree = r₀)
    (heven : n + r₀ = 2*dD) (hmW : dD + mW = n)
    (φ : MonicDegK K n → MonicDegK K dD)
    (hkernel : ∀ F G, φ F = φ G → axisD π (F.1 + G.1) = 0) (P : K[X] → Prop) :
    probMonicDegK K n (fun F => ∃ hF : F.Monic ∧ F.natDegree = n, P (φ ⟨F,hF⟩).1) ≤
      probMonicDegK K dD P := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos
  have hW_deg_lt : ∀ (F₀ : MonicDegK K n) (W : degreeLT K mW), (π * W.1 ^ 2).degree < F₀.1.degree := by
    intro F₀ W
    rw [Polynomial.degree_eq_natDegree F₀.2.1.ne_zero, F₀.2.2]
    by_cases h0 : π * W.1 ^ 2 = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hW0 : W.1 ≠ 0 := fun h => h0 (by simp [h])
      have hWlt : W.1.natDegree < mW := natDegree_lt_of_mem_degreeLTK W.2 hW0
      have hd : (π * W.1 ^ 2).natDegree ≤ π.natDegree + 2 * W.1.natDegree :=
        Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left Polynomial.natDegree_pow_le _)
      have hlt_n : (π * W.1 ^ 2).natDegree < n := by omega
      rw [Polynomial.degree_eq_natDegree h0]; exact_mod_cast hlt_n
  have hfib_le : ∀ D : MonicDegK K dD,
      ((univ : Finset (MonicDegK K n)).filter (fun F => φ F = D)).card ≤ qK K ^ mW := by
    intro D
    set S := (univ : Finset (MonicDegK K n)).filter (fun F => φ F = D)
    by_cases hne : S.Nonempty
    · obtain ⟨F₀, hF0⟩ := hne
      have hsub : S ⊆ (univ : Finset (degreeLT K mW)).image (fun W =>
          ⟨F₀.1 + π * W.1 ^ 2, F₀.2.1.add_of_left (hW_deg_lt F₀ W),
            by rw [Polynomial.natDegree_add_eq_left_of_degree_lt (hW_deg_lt F₀ W), F₀.2.2]⟩) := by
        intro F hF
        have hD0 := hkernel F F₀ ((Finset.mem_filter.mp hF).2.trans (Finset.mem_filter.mp hF0).2.symm)
        have hsq : π * (F.1 + F₀.1) = (axisE π (F.1 + F₀.1)) ^ 2 := by
          have hid := axis_frob_identity π (F.1 + F₀.1)
          rw [hD0] at hid; simpa using hid
        have hPr : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπi
        obtain ⟨W, hW⟩ := hPr.dvd_of_dvd_pow ⟨F.1 + F₀.1, hsq.symm⟩
        have hFdiff : F.1 + F₀.1 = π * W ^ 2 := by
          apply mul_left_cancel₀ hπm.ne_zero
          rw [hsq, hW]; ring
        have hWmem : W ∈ degreeLT K mW := by
          rw [Polynomial.mem_degreeLT]
          by_cases hW0 : W = 0
          · rw [hW0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hdiff_lt : (F.1 + F₀.1).degree < (n : WithBot ℕ) := by
              rw [Polynomial.degree_lt_iff_coeff_zero]
              intro m hm
              rw [Polynomial.coeff_add]
              by_cases hmn : m = n
              · have hc1 : F.1.coeff F.1.natDegree = 1 := F.2.1.leadingCoeff
                have hc2 : F₀.1.coeff F₀.1.natDegree = 1 := F₀.2.1.leadingCoeff
                rw [F.2.2] at hc1; rw [F₀.2.2] at hc2
                rw [hmn, hc1, hc2]; exact CharTwo.add_self_eq_zero (1 : K)
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega),
                  Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F₀.2.2]; omega), add_zero]
            have hne : π * W ^ 2 ≠ 0 := mul_ne_zero hπm.ne_zero (pow_ne_zero 2 hW0)
            rw [hFdiff, Polynomial.degree_eq_natDegree hne] at hdiff_lt
            have hlt_n : (π * W ^ 2).natDegree < n := WithBot.coe_lt_coe.mp hdiff_lt
            rw [Polynomial.natDegree_mul hπm.ne_zero (pow_ne_zero 2 hW0), hπd,
              Polynomial.natDegree_pow] at hlt_n
            have hWlt : W.natDegree < mW := by omega
            rw [Polynomial.degree_eq_natDegree hW0]
            exact_mod_cast hWlt
        refine Finset.mem_image.mpr ⟨⟨W, hWmem⟩, Finset.mem_univ _, Subtype.ext ?_⟩
        change F₀.1 + π * W ^ 2 = F.1
        rw [← hFdiff]
        calc F₀.1 + (F.1 + F₀.1) = F.1 + (F₀.1 + F₀.1) := by ring
          _ = F.1 := by rw [add_self_polyK, add_zero]
      calc S.card ≤ _ := Finset.card_le_card hsub
        _ ≤ (univ : Finset (degreeLT K mW)).card := Finset.card_image_le
        _ = qK K ^ mW := by rw [Finset.card_univ, card_degreeLTK]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  rw [probMonicDegK_eq_div, probMonicDegK_eq_div]
  have horig : (univ : Finset (MonicDegK K n)).filter (fun F => ∃ hF : F.1.Monic ∧ F.1.natDegree = n, P (φ ⟨F.1,hF⟩).1) =
      (univ : Finset (MonicDegK K n)).filter (fun F => P (φ F).1) := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, he⟩ => he, fun he => ⟨F.2, he⟩⟩
  rw [horig]
  have hcov : (univ : Finset (MonicDegK K n)).filter (fun F => P (φ F).1) ⊆
      ((univ : Finset (MonicDegK K dD)).filter (fun D => P D.1)).biUnion
        (fun D => (univ : Finset (MonicDegK K n)).filter (fun F => φ F = D)) := by
    intro F hF
    refine Finset.mem_biUnion.mpr ⟨φ F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ F, rfl⟩⟩
  have hcard_le : ((univ : Finset (MonicDegK K n)).filter (fun F => P (φ F).1)).card ≤
      ((univ : Finset (MonicDegK K dD)).filter (fun D => P D.1)).card * qK K ^ mW := by
    calc _ ≤ ∑ D ∈ (univ : Finset (MonicDegK K dD)).filter (fun D => P D.1),
            ((univ : Finset (MonicDegK K n)).filter (fun F => φ F = D)).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ ≤ ∑ _D ∈ (univ : Finset (MonicDegK K dD)).filter (fun D => P D.1), qK K ^ mW :=
          Finset.sum_le_sum (fun D _ => hfib_le D)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have hpow_eq : (qK K : ℝ) ^ n = (qK K : ℝ) ^ dD * (qK K : ℝ) ^ mW := by
    rw [← pow_add, hmW]
  rw [hpow_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (((univ : Finset (MonicDegK K n)).filter (fun F => P (φ F).1)).card : ℝ) *
        (qK K : ℝ) ^ dD
      ≤ (((univ : Finset (MonicDegK K dD)).filter (fun D => P D.1)).card * qK K ^ mW : ℕ) *
        (qK K : ℝ) ^ dD :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
    _ = (((univ : Finset (MonicDegK K dD)).filter (fun D => P D.1)).card : ℝ) *
        ((qK K : ℝ) ^ dD * (qK K : ℝ) ^ mW) := by push_cast; ring

/-- Add a monic head to the even-parity axis image. This gives the uniform monic
box at degree \(d\) with no density cost in the upper bound. -/
theorem prob_even_axis_lift_le {n r d m : ℕ} {π : K[X]}
    (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree = r)
    (heven : n+r = 2*d) (hs : d+m=n) (P : K[X] → Prop) :
    probMonicDegK K n (fun F => P (X^d + axisD π F)) ≤ probMonicDegK K d P := by
  have hbox (F : MonicDegK K n) : axisD π F.1 ∈ degreeLT K d := by
    have hprod : (π*F.1).natDegree = 2*d := by
      rw [Polynomial.natDegree_mul hπm.ne_zero F.2.1.ne_zero,hπd,F.2.2]; omega
    let p : MonicDegK K (2*d) := ⟨π*F.1,hπm.mul F.2.1,hprod⟩
    exact (frobSplitEquivEvenK d p).2.2
  let φ := fun F : MonicDegK K n => monicOfDegLT (K := K) d ⟨axisD π F.1,hbox F⟩
  have hker (F G : MonicDegK K n) (h : φ F = φ G) : axisD π (F.1+G.1) = 0 := by
    have he : axisD π F.1 = axisD π G.1 := congrArg Subtype.val ((monicOfDegLT d).injective h)
    rw [axisD_add, he, add_self_polyK]
  have hh := even_projection_le hπm hπi hπd heven hs φ hker P
  refine le_trans (le_of_eq ?_) hh
  rw [probMonicDegK_eq_div,probMonicDegK_eq_div]
  congr 2
  apply congrArg Finset.card
  ext F
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨F.2,h⟩,fun ⟨_,h⟩ => h⟩

set_option maxHeartbeats 800000 in
/-- Translate an arbitrary tilted conductor onto a full monic AP. In characteristic
two the monic lift contributes the same correction to the intercept. -/
theorem prob_even_dilated_axis_le {n r d m : ℕ} {π : K[X]}
    (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree = r)
    (heven : n+r=2*d) (hs : d+m=n) (c a : K[X]) (P : K[X] → Prop) :
    probMonicDegK K n (fun F => P (axisD π (c^2*F+a))) ≤
      probMonicDegK K d (fun U => P (c*U + (axisD π a + c*X^d))) := by
  have he (F : K[X]) : c*(X^d+axisD π F) + (axisD π a + c*X^d) =
      axisD π (c^2*F+a) := by
    rw [axisD_dil π c F a,mul_add c (X^d) (axisD π F)]
    rw [show c*X^d+c*axisD π F+(axisD π a+c*X^d) =
        c*axisD π F+axisD π a+(c*X^d+c*X^d) by ring,add_self_polyK,add_zero]
  calc _ = probMonicDegK K n (fun F => P (c*(X^d+axisD π F) + (axisD π a+c*X^d))) := by
          apply congrArg (probMonicDegK K n)
          funext F
          rw [he F]
    _ ≤ _ := prob_even_axis_lift_le hπm hπi hπd heven hs
      (fun U => P (c*U + (axisD π a+c*X^d)))

omit [Fintype K] in
private theorem add_monic_heads_lt {v u : K[X]} {N : ℕ} (hv : v.Monic) (hu : u.Monic)
    (hdv : v.natDegree=N) (hdu : u.natDegree=N) (hn : 0<N) :
    (v+u).natDegree < N := by
  by_cases hz : v+u=0
  · simpa [hz] using hn
  have hlt : (v+u).degree < (N : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro t ht
    rw [Polynomial.coeff_add]
    by_cases h : t=N
    · subst t
      have hcv := hv.coeff_natDegree
      have hcu := hu.coeff_natDegree
      rw [hdv] at hcv
      rw [hdu] at hcu
      rw [hcv,hcu,CharTwo.add_self_eq_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : v.natDegree < t),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < t),add_zero]
  rw [Polynomial.degree_eq_natDegree hz] at hlt
  exact WithBot.coe_lt_coe.mp hlt

/-- The lifted AP intercept has strictly lower degree than its monic head. -/
theorem moving_intercept_lt {n r d : ℕ} {π c a : K[X]}
    (hπm : π.Monic) (hπd : π.natDegree=r) (heven : n+r=2*d) (hd : 0<d)
    (hcm : c.Monic) (ham : a.Monic) (had : a.natDegree=n+2*c.natDegree+1) :
    (axisD π a+c*X^d).natDegree < c.natDegree+d := by
  have hp : (π*a).natDegree = 2*(c.natDegree+d)+1 := by
    rw [Polynomial.natDegree_mul hπm.ne_zero ham.ne_zero, hπd, had]; omega
  have hdeg := axisD_monic_and_deg_of_odd_prod hπm ham hp
  apply add_monic_heads_lt hdeg.1 (hcm.mul (Polynomial.monic_X_pow _)) hdeg.2.1 _ (by omega)
  rw [Polynomial.natDegree_mul hcm.ne_zero (pow_ne_zero _ Polynomial.X_ne_zero),Polynomial.natDegree_X_pow]

/-- Squarefull tail for any monic dilation, with a shift one degree above its product. -/
theorem moving_axis_sqfull_tail {n r d m δ H : ℕ} {π c a : K[X]}
    (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree=r)
    (heven : n+r=2*d) (hs : d+m=n) (hd : 0<d) (hcm : c.Monic)
    (hc : c.natDegree ≤ δ) (hδ : δ ≤ d)
    (ham : a.Monic) (had : a.natDegree=n+2*c.natDegree+1) :
    probMonicDegK K n (fun F => H+2*δ < (sqfullPartK (axisD π (c^2*F+a))).natDegree) ≤
      12*(qK K : ℝ)^(-(H : ℝ)/2) + 12*(δ : ℝ)*(qK K : ℝ)^(-((d-δ : ℕ) : ℝ)/2) :=
  (prob_even_dilated_axis_le hπm hπi hπd heven hs c a (fun G => H+2*δ < (sqfullPartK G).natDegree)).trans
    (monicAP_sqfull_tail hcm hc hδ hd (moving_intercept_lt hπm hπd heven hd hcm ham had))

/-- The squarefree smooth tail for the same even-ambient moving axis. -/
theorem moving_axis_smooth_tail {n r d m δ J D : ℕ} {π c a : K[X]}
    (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree=r)
    (heven : n+r=2*d) (hs : d+m=n) (hcm : c.Monic)
    (hc : c.natDegree ≤ δ) (hJ : 1 ≤ J) (hD : D+J ≤ d)
    (ham : a.Monic) (had : a.natDegree=n+2*c.natDegree+1) :
    probMonicDegK K n (fun F => D+δ < (j0SmoothSqfK J (axisD π (c^2*F+a))).natDegree) ≤
      (qK K : ℝ)^(-(D : ℝ)/(J : ℝ))*Real.exp ((J : ℝ)*(qK K : ℝ)) :=
  (prob_even_dilated_axis_le hπm hπi hπd heven hs c a
    (fun G => D+δ < (j0SmoothSqfK J G).natDegree)).trans
    (monicAP_smooth_tail hJ hcm hc hD (moving_intercept_lt hπm hπd heven (by omega) hcm ham had))

/-- With a monic moving shift one degree above the product, an even-parity axis
costs the same three error terms as the lower-degree, odd-parity specialization.
The budget uses the next odd-parity index solely in its numerical inequalities. -/
theorem weighted_moving_dilated_axis_le {k n r d m δ H J D W y pow e : ℕ}
    (b : DilatedBudget K k n (r+1) d m δ H J D W y pow e)
    (π : K[X]) (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree=r)
    (c a : Fin k → K[X]) (hcm : ∀ i, (c i).Monic) (hcδ : ∀ i, (c i).natDegree ≤ δ)
    (ham : ∀ i, (a i).Monic) (had : ∀ i, (a i).natDegree=n+2*(c i).natDegree+1)
    (hlarge : ∀ (G : MonicDegK K n) i (P : K[X]), P.Monic → Irreducible P →
      J < P.natDegree → P ∣ rows π c a G.1 i → ¬ P ∣ c i)
    (weight : (Fin k → K[X]) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ G : MonicDegK K n, |weight (rows π c a G.1)| ≤ M)
    (hmark : ∀ G : MonicDegK K n, weight (rows π c a G.1) ≠ 0 →
      ∀ i, ∃ P : K[X], P.Monic ∧ Irreducible P ∧ P ∣ rows π c a G.1 i ∧
        W < P.natDegree ∧ P.natDegree < y) :
    |(∑ x : degreeLT K n, weight (rows π c a ((monicOfDegLT (K := K) n x).1)) *
      dilCorrIntegrandK c a n x) / (Fintype.card (degreeLT K n) : ℝ)| ≤
      M * (dilAxisError K k d m δ H J D pow + probMonicDegK K n (commonPrime π c a J)) := by
  have heven : n+r=2*d := by have := b.odd; omega
  have hd : 0<d := by have := b.J_pos; have := b.smoothSize; omega
  apply weighted_dilated_axis_le_of_row_inputs b (Nat.le_succ r) (Or.inr heven) π hπm hπi hπd
    c a hcδ _ _ _ hlarge weight M hM hw hmark
  · intro G i
    exact dil_axisD_monic_and_deg_moving hπm hπd heven (hcm i) G.2.1 G.2.2 (ham i) (had i)
  · intro i
    exact moving_axis_sqfull_tail hπm hπi hπd heven b.split hd (hcm i) (hcδ i) b.slopeSize
      (ham i) (had i)
  · intro i
    exact moving_axis_smooth_tail hπm hπi hπd heven b.split (hcm i) (hcδ i) b.J_pos b.smoothSize
      (ham i) (had i)

/-- A common prime larger than the residue box has at most one solution there.
This removes the upper degree restriction on the moving determinant. -/
theorem moving_commonPrime_pair_le {n r d m J : ℕ} {π : K[X]} (hπm : π.Monic)
    (hπi : Irreducible π) (hπd : π.natDegree=r) (heven : n+r=2*d) (hs : d+m=n)
    (hJd : J ≤ d) (c a : Fin 2 → K[X]) {Δ : K[X]}
    (hΔ : Δ = c 1*axisD π (a 0) + c 0*axisD π (a 1)) (hne : Δ ≠ 0)
    (hunit : ∀ F : MonicDegK K n, ∀ P : K[X], P.Monic → Irreducible P →
      J < P.natDegree → P ∣ rows π c a F.1 0 → ¬ P ∣ c 0) :
    probMonicDegK K n (commonPrime π c a J) ≤
      (Δ.natDegree : ℝ)*((qK K : ℝ)^J)⁻¹ := by
  apply commonPrime_pair_le_of_row_density c a hΔ hne hunit
  intro P hPm hPi _ hPj hPc
  have hb := prob_even_dilated_axis_le hπm hπi hπd heven hs (c 0) (a 0) (P ∣ ·)
  refine hb.trans ?_
  have hq : (0 : ℝ) < qK K := qK_cast_pos
  have hq1 : (1 : ℝ) ≤ qK K := by linarith [qK_cast_ge_two (K := K)]
  have hcop := (hPi.coprime_iff_not_dvd.mpr hPc).symm
  rw [probMonicDegK_eq_div]
  by_cases hd : P.natDegree ≤ d
  · rw [Part33a.card_monicDegK_ap_dvd hPm hcop hd]
    push_cast
    calc _ = ((qK K : ℝ)^P.natDegree)⁻¹ := by
            rw [show (qK K:ℝ)^d = (qK K:ℝ)^(d-P.natDegree)*(qK K:ℝ)^P.natDegree by
              rw [← pow_add, Nat.sub_add_cancel hd]]
            field_simp
      _ ≤ _ := inv_anti₀ (pow_pos hq _) (pow_le_pow_right₀ hq1 hPj.le)
  · have hc := Part33a.card_monicDegK_ap_dvd_le_one (C := axisD π (a 0)+c 0*X^d)
        hPm hcop (le_of_not_ge hd)
    calc _ ≤ (1:ℝ)/(qK K:ℝ)^d := div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ ≤ _ := by rw [one_div]; exact inv_anti₀ (pow_pos hq _) (pow_le_pow_right₀ hq1 hJd)

end SuperPolyChar2.Part39q
