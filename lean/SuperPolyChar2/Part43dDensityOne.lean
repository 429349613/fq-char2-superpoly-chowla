import SuperPolyChar2.Part43dFullHeightBox
import SuperPolyChar2.Part32d2SuperPolyChowlaClosure

/-! # Full-height estimates and the exceptional fraction -/
namespace SuperPolyChar2.Part43d
open Filter Finset Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27b2D
open SuperPolyChar2.Part32d SuperPolyChar2.Part39a
open scoped Classical Topology

noncomputable local instance (n : ℕ) : Fintype (degreeLT F n) := fintypeDegreeLTK F n

private theorem rev_geom (D : ℕ) :
    (∑ j : Fin D, (3/4:ℝ)^(j.rev:ℕ)) ≤ 4 := by
  calc
    _ = ∑ j : Fin D, (3/4:ℝ)^(j:ℕ) :=
      Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)
    _ = ∑ j ∈ range D, (3/4:ℝ)^j := Fin.sum_univ_eq_sum_range _ _
    _ ≤ 4 := by
      rw [geom_sum_eq (by norm_num : (3/4:ℝ) ≠ 1)]
      have h := pow_nonneg (by norm_num : (0:ℝ) ≤ 3/4) D
      rw [div_le_iff_of_neg (by norm_num)]
      linarith

/-- Bounds at successively lower monic degrees can deteriorate by a factor
`9/8` per layer while preserving the full-height mean-square rate. -/
theorem primeShift_full_box_le {n D : ℕ} (hn : n<D) {B : ℝ} (hB : 0≤B)
    (hc : ∀ j : Fin D, ∀ h : Fin 2 → F[X], Function.Injective h →
      (∀ i, (h i).natDegree < j) → |fullSpaceCorrK F h j| ≤ B*(9/8:ℝ)^(j.rev:ℕ)) :
    wAvg (fun x : degreeLT F D => (primeShift n x.1)^2) ≤ 8*((Iq F n:ℝ)⁻¹+B) := by
  let a (j : Fin D) := Real.sqrt ((3/4:ℝ)^(j.rev:ℕ))
  let E (j : ℕ) := B*(9/8:ℝ)^(D-(j+1))
  have ha (j : Fin D) : (a j)^2=(3/4:ℝ)^(j.rev:ℕ) := Real.sq_sqrt (by positivity)
  have h := primeShift_full_box_weighted hn a (fun _ => (Real.sqrt_pos.mpr (by positivity)).ne')
    E (fun _ => mul_nonneg hB (by positivity)) hc
  simp_rw [ha] at h
  have hi : 0≤(Iq F n:ℝ)⁻¹ := by positivity
  have hl (j : Fin D) :
      (2:ℝ)^(j:ℕ)/2^D * ((Iq F n:ℝ)⁻¹+E j) / (3/4:ℝ)^(j.rev:ℕ) ≤
        ((Iq F n:ℝ)⁻¹+B)/2 * (3/4:ℝ)^(j.rev:ℕ) := by
    let k : ℕ := j.rev
    have hj : D=(j:ℕ)+(k+1) := by dsimp [k]; omega
    have hpow : (2:ℝ)^(j:ℕ)/2^D = (1/2:ℝ)^k/2 := by
      rw [congrArg (fun t : ℕ => (2:ℝ)^t) hj,pow_add,pow_succ,one_div_pow]
      field_simp
    have he : E j=B*(9/8:ℝ)^k := rfl
    have hk : 1≤(9/8:ℝ)^k := one_le_pow₀ (by norm_num)
    rw [hpow,he]
    change _ / (3/4:ℝ)^k ≤ _ * (3/4:ℝ)^k
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show (Iq F n:ℝ)⁻¹+B*(9/8:ℝ)^k ≤ ((Iq F n:ℝ)⁻¹+B)*(9/8:ℝ)^k by
        nlinarith [mul_le_mul_of_nonneg_left hk hi]) (by positivity)) (by positivity)).trans_eq
    calc _ = ((Iq F n:ℝ)⁻¹+B)/2 * (((1/2:ℝ)^k * (9/8:ℝ)^k)/(3/4:ℝ)^k) := by ring
         _ = _ := by rw [← mul_pow,← div_pow]; norm_num
  have hs : (∑ j : Fin D, (2:ℝ)^(j:ℕ)/2^D * ((Iq F n:ℝ)⁻¹+E j)/(3/4:ℝ)^(j.rev:ℕ)) ≤
      ((Iq F n:ℝ)⁻¹+B)/2 * 4 := by
    apply (Finset.sum_le_sum (fun j _ => hl j)).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (rev_geom D) (by positivity)
  have hpos : 0≤(∑ j : Fin D, (2:ℝ)^(j:ℕ)/2^D * ((Iq F n:ℝ)⁻¹+E j)/(3/4:ℝ)^(j.rev:ℕ)) :=
    Finset.sum_nonneg (fun j _ => div_nonneg (mul_nonneg (by positivity)
      (add_nonneg hi (mul_nonneg hB (by positivity)))) (by positivity))
  exact h.trans ((mul_le_mul (rev_geom D) hs hpos (by norm_num)).trans_eq (by ring))

private theorem step_iter (R : ℕ → ℝ) (hs : ∀ j, R j ≤ R (j+1)*(9/8))
    (j k : ℕ) : R j ≤ R (j+k)*(9/8:ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    calc
      _ ≤ R (j+k)*(9/8:ℝ)^k := ih
      _ ≤ (R (j+k+1)*(9/8:ℝ))*(9/8:ℝ)^k :=
        mul_le_mul_of_nonneg_right (hs (j+k)) (by positivity)
      _ = _ := by ring

private theorem prime_diag_eventually {R : ℕ → ℝ} (hR : ∀ j,0<R j)
    (hs : ∀ j, R j ≤ R (j+1)*(9/8)) :
    ∀ᶠ n : ℕ in atTop, (Iq F n:ℝ)⁻¹ ≤ R n/R 0 := by
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
    (by norm_num : |(9/16:ℝ)|<1)
  have ht' := ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  filter_upwards [ht',eventually_ge_atTop 1] with n hn hn1
  simp only [pow_one] at hn
  have hlow : (2:ℝ)^n ≤ 2*(n*(Iq F n:ℝ)) := by
    exact_mod_cast (show 2^n ≤ 2*(n*Iq F n) by simpa [show qK F=2 by decide] using Iq_lower_bound (K:=F) hn1)
  have hI : 0 < (Iq F n:ℝ) := by
    by_contra! h
    have hh : (Iq F n:ℝ)=0 := le_antisymm h (by positivity)
    rw [hh,mul_zero,mul_zero] at hlow
    exact (not_le_of_gt (by positivity : 0 < (2:ℝ)^n)) hlow
  have hhalf : (2:ℝ) * n/2^n * (9/8:ℝ)^n ≤ 1 := by
    have he : (2:ℝ)*n/2^n*(9/8:ℝ)^n=2*(n*(9/16:ℝ)^n) := by
      calc _ = 2*(n*((9/8:ℝ)^n/2^n)) := by ring
           _ = _ := by rw [← div_pow,show (9/8:ℝ)/2=9/16 by norm_num]
    rw [he]
    linarith
  have h0 := step_iter R hs 0 n
  simp only [zero_add] at h0
  have hdiv : (2:ℝ)*n/2^n ≤ ((9/8:ℝ)^n)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity)]
    exact hhalf
  calc
    _ ≤ (2:ℝ)*n/2^n := by
      rw [← one_div,div_le_div_iff₀ hI (by positivity)]
      linarith only [hlow]
    _ ≤ _ := hdiv.trans (by
      rw [← one_div,div_le_div_iff₀ (by positivity) (hR 0),one_mul]
      exact h0)

/-- An eventual two-point rate with bounded single-step deterioration transfers
to every binary shift of height at most `n+1` in mean square. -/
theorem primeShift_full_height_transfer {R : ℕ → ℝ} (hR : ∀ j,0<R j) (hdec : Antitone R)
    (hs : ∀ j, R j ≤ R (j+1)*(9/8))
    (H : ∀ᶠ m : ℕ in atTop, ∀ h : Fin 2 → F[X], Function.Injective h →
      (∀ i, (h i).natDegree < m) → |fullSpaceCorrK F h m| ≤ R m) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      wAvg (fun x : degreeLT F (n+2) => (primeShift n x.1)^2) ≤ (Iq F n:ℝ)⁻¹+C*R n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  let C := max 1 (R N)⁻¹
  have hC : 1≤C := le_max_left ..
  have hg (j : ℕ) (h : Fin 2 → F[X]) (hi : Function.Injective h)
      (hd : ∀ i,(h i).natDegree < j) : |fullSpaceCorrK F h j| ≤ C*R j := by
    by_cases hj : N≤j
    · exact (hN j hj h hi hd).trans (le_mul_of_one_le_left (hR j).le hC)
    · apply (abs_fullSpaceCorrK_le_one h j).trans
      calc
        (1:ℝ) = (R N)⁻¹*R N := (inv_mul_cancel₀ (hR N).ne').symm
        _ ≤ C*R j := mul_le_mul (le_max_right ..) (hdec (by omega)) (hR N).le (by linarith)
  have hC0 : 0<C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨8*C+7/R 0,add_pos (mul_pos (by norm_num) hC0) (div_pos (by norm_num) (hR 0)),?_⟩
  filter_upwards [prime_diag_eventually hR hs] with n hdiag
  have he := primeShift_full_box_le (n:=n) (D:=n+2) (by omega) (B:=C*R n)
    (mul_nonneg (by linarith) (hR n).le) (by
      intro j h hi hd
      have ht := step_iter R hs j j.rev
      rw [Fin.add_rev_cast] at ht
      exact (hg j h hi hd).trans (by
        calc _ ≤ C*(R (n+1)*(9/8:ℝ)^(j.rev:ℕ)) :=
                mul_le_mul_of_nonneg_left ht (by linarith)
             _ ≤ C*R n*(9/8:ℝ)^(j.rev:ℕ) := by
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (hdec (Nat.le_succ _)) (by linarith)) (by positivity)))
  exact he.trans (by
    have eq : (7/R 0)*R n = 7*(R n/R 0) := by ring
    rw [add_mul,eq]
    linarith)

/-- True base-two exponential decay transfers with the same exponent. The
off-diagonal exponential hypothesis is explicit. -/
theorem primeShift_full_height_exponential {A δ : ℝ} (hA : 0<A) (hδ : 0<δ)
    (hsmall : δ*Real.log 2 ≤ Real.log (9/8))
    (H : ∀ᶠ m : ℕ in atTop, ∀ h : Fin 2 → F[X], Function.Injective h →
      (∀ i, (h i).natDegree < m) → |fullSpaceCorrK F h m| ≤ A*(2:ℝ)^(-δ*(m:ℝ))) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      wAvg (fun x : degreeLT F (n+2) => (primeShift n x.1)^2) ≤
        (Iq F n:ℝ)⁻¹ + C*(2:ℝ)^(-δ*(n:ℝ)) := by
  let R (j : ℕ) := A*(2:ℝ)^(-δ*(j:ℝ))
  have hr (j : ℕ) : R j = A*Real.exp (-(δ*Real.log 2)*(j:ℝ)) := by
    dsimp [R]
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 2
    ring
  have hc : 0<δ*Real.log 2 := mul_pos hδ (by positivity)
  have ha : Antitone R := by
    intro j k hjk
    rw [hr,hr]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA.le
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast hjk) (neg_nonpos.mpr hc.le)
  have hs (j : ℕ) : R j ≤ R (j+1)*(9/8) := by
    rw [hr,hr]
    calc
      _ = A*Real.exp (-(δ*Real.log 2)*((j+1:ℕ):ℝ))*Real.exp (δ*Real.log 2) := by
        rw [mul_assoc,← Real.exp_add,Nat.cast_add_one]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        simpa only [Real.exp_log (by norm_num : (0:ℝ)<9/8)] using
          Real.exp_le_exp.mpr hsmall) (by positivity)
  obtain ⟨C,hC,hh⟩ := primeShift_full_height_transfer (R:=R)
    (fun j => by rw [hr]; positivity) ha hs H
  exact ⟨C*A,mul_pos hC hA,hh.mono (fun _ h => by simpa [R,mul_assoc] using h)⟩

/-- Unconditional mean-square decay for uniform shifts across the entire
height-`n+1` box, including the degree-`n` cancellation layer. -/
theorem primeShift_full_height_sqrt :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop,
      wAvg (fun x : degreeLT F (n+2) => (primeShift n x.1)^2) ≤
        (Iq F n:ℝ)⁻¹+C*Real.exp (-c*Real.sqrt n) := by
  obtain ⟨v,hv,hw⟩ := Part39n.moving_walsh_sqrt_F2 (k:=2) (by decide)
  let c := min v (Real.log (9/8))
  have hc : 0<c := lt_min hv (Real.log_pos (by norm_num))
  let R (j : ℕ) := Real.exp (-c*Real.sqrt j)
  have hR (j : ℕ) : 0<R j := Real.exp_pos _
  have ha : Antitone R := by
    intro j k hjk
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Real.sqrt_le_sqrt (by exact_mod_cast hjk)) (neg_nonpos.mpr hc.le))
  have hs (j : ℕ) : R j ≤ R (j+1)*(9/8) := by
    have hj : Real.sqrt ((j+1:ℕ):ℝ) ≤ Real.sqrt j + 1 := by
      rw [Nat.cast_add_one]
      apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      nlinarith [Real.sq_sqrt (by positivity : 0≤(j:ℝ)),Real.sqrt_nonneg (j:ℝ)]
    calc
      _ ≤ R (j+1)*Real.exp c := by
        dsimp [R]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left hj hc.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        simpa only [Real.exp_log (by norm_num : (0:ℝ)<9/8)] using
          Real.exp_le_exp.mpr (min_le_right v (Real.log (9/8)))) (hR _).le
  have hh : ∀ᶠ m : ℕ in atTop, ∀ h : Fin 2 → F[X], Function.Injective h →
      (∀ i, (h i).natDegree < m) → |fullSpaceCorrK F h m| ≤ R m := by
    filter_upwards [hw] with m hm
    intro h hi hd
    have hz : |fullSpaceCorrK F h m| ≤ Real.exp (-v*Real.sqrt m) := by
      simpa [Char2Chowla.Part30a.fullSpaceWalshCorrK,Char2Chowla.Part30a.fullSpacePhaseCorrK,
        fullSpaceCorrK,Char2Chowla.Part1.signZ2] using hm h hi hd 0
    exact hz.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left ..)) (Real.sqrt_nonneg _)))
  obtain ⟨C,hC,h⟩ := primeShift_full_height_transfer hR ha hs hh
  exact ⟨c,C,hc,hC,h⟩

/-- The proportion of shifts of natural height having prime average at least
any fixed positive threshold tends to zero. -/
theorem primeShift_full_height_density_one {t : ℝ} (ht : 0<t) :
    Tendsto (fun n => wAvg (fun x : degreeLT F (n+2) =>
      if t ≤ |primeShift n x.1| then (1:ℝ) else 0)) atTop (𝓝 0) := by
  obtain ⟨c,C,hc,_,h⟩ := primeShift_full_height_sqrt
  let R (j : ℕ) := (8/9:ℝ)^j
  have hpos (j : ℕ) : 0<R j := by dsimp [R]; positivity
  have hr (j : ℕ) : R j ≤ R (j+1)*(9/8) := by
    dsimp [R]
    rw [pow_succ,mul_assoc]
    norm_num
  have hd := prime_diag_eventually hpos hr
  have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤8/9)
    (by norm_num : (8/9:ℝ)<1)
  have hexp : Tendsto (fun n : ℕ => Real.exp (-c*Real.sqrt n)) atTop (𝓝 0) := by
    have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hs.const_mul_atTop hc)
  have hlim : Tendsto (fun n : ℕ => ((8/9:ℝ)^n+C*Real.exp (-c*Real.sqrt n))/t^2)
      atTop (𝓝 0) := by simpa using (hgeom.add (hexp.const_mul C)).div_const (t^2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · apply Filter.Eventually.of_forall
    intro n
    unfold wAvg
    exact div_nonneg (Finset.sum_nonneg (fun x _ => by split_ifs <;> norm_num)) (by positivity)
  · filter_upwards [hd,h] with n hn hh
    have hi : (Iq F n:ℝ)⁻¹ ≤ (8/9:ℝ)^n := by simpa [R] using hn
    exact exceptional_fraction_le (fun x : degreeLT F (n+2) => primeShift n x.1) ht
      (hh.trans (add_le_add hi le_rfl))

end SuperPolyChar2.Part43d
