import SuperPolyChar2.Part53GeneralMixedModes
import SuperPolyChar2.Part53U3FullVariance
/-! # Full binary off-box variance at every fixed strict real cutoff -/
namespace SuperPolyChar2.Part53GeneralFullVariance
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part53HayesBinary Part53ArithmeticBoxes Part53BoxParseval Part53MixedActualAssembly
open Part53GeneralRoughRay Part53GeneralRoughWindow Part53GeneralMixedModes
open Part53FixedRoughBinPrime Part53ActualCellBudget Part53ActualExceptionBudget
open Part53U3BandVariance Part53MinorVarianceAsymptotic Part53LogSchedule Part53RaySeries
open Part53ActualFrequencyBridge
open Part53GeneralPooledLimit (strictCut)
open Part53GeneralBoxNormalization (strictProfile)
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1300000
abbrev F := ZMod 2


theorem mixed_band_variance_vanish_at {u : ℝ} (hu : 1<u) (D : ℕ → ℕ) (B : ℕ)
    (S : ∀ n : ℕ, Finset (Digits n)) (A G p e : ∀ n : ℕ, Digits n → ℝ)
    (C : ℝ) (C0 : 0≤ C)
    (dpos : ∀ᶠ n : ℕ in atTop, 1≤ D n)
    (dsmall : ∀ᶠ n : ℕ in atTop, (D n:ℝ)≤ Real.sqrt (n:ℝ))
    (logcap : ∀ᶠ n : ℕ in atTop, (2:ℝ)^(D n)≤(n:ℝ)^B)
    (card : ∀ᶠ n : ℕ in atTop, ((S n).card:ℝ)≤((D n:ℝ)+1)^2*((2:ℝ)^(D n))^2)
    (p0 : Tendsto (fun n => ∑ i ∈ S n,(p n i)^4) atTop (𝓝 0))
    (e0 : Tendsto (fun n => ∑ i ∈ S n,(e n i)^4) atTop (𝓝 0))
    (approx : ∀ᶠ n : ℕ in atTop, ∀ i∈S n,
      0≤ p n i ∧ 0≤ e n i ∧
      |transform (A n) i|≤(C/(n:ℝ))*p n i+(C/(n:ℝ))*e n i+strictWindowError u (D n) n ∧
      |transform (G n) i|≤(C/(n:ℝ))*p n i+(C/(n:ℝ))*e n i+strictWindowError u (D n) n) :
    Tendsto (fun n : ℕ => (n:ℝ)^4*mixedVariance (S n) (A n) (G n)) atTop (𝓝 0) := by
  have tails := p0.add e0
  have E := general_window_residual_vanish hu D B dpos dsmall logcap
  have J : Tendsto (fun n : ℕ => 27*(C^4*((∑ i∈S n,(p n i)^4)+(∑ i∈S n,(e n i)^4))+
      (n:ℝ)^4*(((D n:ℝ)+1)^2*((2:ℝ)^(D n))^2)*(strictWindowError u (D n) n)^4))
      atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using (tendsto_const_nhds (x := (27:ℝ))).mul
      (((tendsto_const_nhds (x:=C^4)).mul tails).add E)
  apply squeeze_zero' (Eventually.of_forall fun n => by unfold mixedVariance; positivity) _ J
  filter_upwards [card,approx,eventually_ge_atTop (1:ℕ)] with n hcard ha hn
  let er := strictWindowError u (D n) n
  have h0 := strictWindowError_nonneg u (D n) n
  have Q := Part53ProductEnergy.sum_bound (S n) (p n) (e n) (fun _=>er)
    (transform (A n)) (transform (G n)) (div_nonneg C0 (by positivity))
    (fun i hi => ⟨(ha i hi).1,(ha i hi).2.1,h0⟩) (fun i hi => (ha i hi).2.2)
  rw [mixedVariance_eq]
  simp only [sum_const,nsmul_eq_mul] at Q
  have nr : (n:ℝ)≠ 0 := by exact_mod_cast (show n≠ 0 by omega)
  calc
    _ ≤ (n:ℝ)^4*(27*((C/(n:ℝ))^4*((∑ i∈S n,(p n i)^4)+(∑ i∈S n,(e n i)^4))+
        ((S n).card:ℝ)*er^4)) := mul_le_mul_of_nonneg_left Q (by positivity)
    _ = 27*(C^4*((∑ i∈S n,(p n i)^4)+(∑ i∈S n,(e n i)^4))+
        (n:ℝ)^4*((S n).card:ℝ)*er^4) := by field_simp
    _ ≤ _ := by gcongr

/-- Finite fourth budgets from the principal window and common
    exceptional core suffice; no separate analytic limit for these
    two sums is required. -/
theorem mixed_band_from_actual_budgets_at {u : ℝ} (hu : 1<u) (D w : ℕ → ℕ) (B : ℕ)
    (S : ∀ n : ℕ, Finset (Digits n)) (A G p e : ∀ n : ℕ, Digits n → ℝ)
    (C : ℝ) (C0 : 0≤ C) (wl : Tendsto w atTop atTop)
    (dpos : ∀ᶠ n : ℕ in atTop, 1≤ D n)
    (dsmall : ∀ᶠ n : ℕ in atTop, (D n:ℝ)≤ Real.sqrt (n:ℝ))
    (logcap : ∀ᶠ n : ℕ in atTop, (2:ℝ)^(D n)≤(n:ℝ)^B)
    (card : ∀ᶠ n : ℕ in atTop, ((S n).card:ℝ)≤((D n:ℝ)+1)^2*((2:ℝ)^(D n))^2)
    (pCap : ∀ᶠ n : ℕ in atTop, (∑ i ∈ S n,(p n i)^4)≤
      Part53PrincipalBand.principalWindow (w n) (D n))
    (eCap : ∀ᶠ n : ℕ in atTop, (∑ i ∈ S n,(e n i)^4)≤
      (4*144*144/(1-63/128):ℝ)*(63/64:ℝ)^(w n))
    (approx : ∀ᶠ n : ℕ in atTop, ∀ i∈S n,
      0≤ p n i ∧ 0≤ e n i ∧
      |transform (A n) i|≤(C/(n:ℝ))*p n i+(C/(n:ℝ))*e n i+strictWindowError u (D n) n ∧
      |transform (G n) i|≤(C/(n:ℝ))*p n i+(C/(n:ℝ))*e n i+strictWindowError u (D n) n) :
    Tendsto (fun n : ℕ => (n:ℝ)^4*mixedVariance (S n) (A n) (G n)) atTop (𝓝 0) := by
  have pGeom := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (r:=(63/128:ℝ)) (by norm_num) (by norm_num)).comp wl
  have eGeom := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (r:=(63/64:ℝ)) (by norm_num) (by norm_num)).comp wl
  have pMajor : Tendsto (fun n : ℕ => 144*(63/128:ℝ)^(w n+1)/(1-63/128)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x:=(144:ℝ))).mul
      (pGeom.mul (tendsto_const_nhds (x:=(63/128:ℝ))))
    have h' := h.div_const (1-63/128:ℝ)
    simpa only [mul_zero,zero_mul,zero_div,pow_succ,Function.comp_apply] using h'
  have eMajor : Tendsto (fun n : ℕ => (4*144*144/(1-63/128):ℝ)*(63/64:ℝ)^(w n))
      atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using
      (tendsto_const_nhds (x:=(4*144*144/(1-63/128):ℝ))).mul eGeom
  have p0 := squeeze_zero' (Eventually.of_forall (fun n => show
      0≤∑ i ∈ S n,(p n i)^4 by positivity))
    (pCap.mono fun n hn => hn.trans (Part53PrincipalBand.principalWindow_bound (w n) (D n))) pMajor
  have e0 := squeeze_zero' (Eventually.of_forall (fun n => show
      0≤∑ i ∈ S n,(e n i)^4 by positivity)) eCap eMajor
  exact mixed_band_variance_vanish_at hu D B S A G p e C C0 dpos dsmall logcap card p0 e0 approx


theorem actual_mixed_variance_from_budgets_at {u : ℝ} (hu : 1<u) (D w : ℕ → ℕ) (B : ℕ)
    (S : ∀ n : ℕ, Finset (Digits n)) (m : ∀ n (gamma : Digits n), Mode n gamma)
    (s : Population) (wl : Filter.Tendsto w Filter.atTop Filter.atTop)
    (dpos : ∀ᶠ n : ℕ in Filter.atTop, 1≤D n)
    (dsmall : ∀ᶠ n : ℕ in Filter.atTop, (D n:ℝ)≤Real.sqrt (n:ℝ))
    (logcap : ∀ᶠ n : ℕ in Filter.atTop, (2:ℝ)^(D n)≤(n:ℝ)^B)
    (dcut : ∀ᶠ n : ℕ in Filter.atTop, D n<strictCut u n)
    (card : ∀ᶠ n : ℕ in Filter.atTop, ((S n).card:ℝ)≤((D n:ℝ)+1)^2*((2:ℝ)^(D n))^2)
    (size : ∀ᶠ n : ℕ in Filter.atTop, ∀ gamma∈S n,
      (m n gamma).M.natDegree+(m n gamma).k≤D n)
    (pCap : ∀ᶠ n : ℕ in Filter.atTop, (∑ i ∈ S n,((m n i).principal)^4)≤
      Part53PrincipalBand.principalWindow (w n) (D n))
    (eCap : ∀ᶠ n : ℕ in Filter.atTop, (∑ i ∈ S n,((m n i).exceptional (D n))^4)≤
      (4*144*144/(1-63/128):ℝ)*(63/64:ℝ)^(w n)) :
    Filter.Tendsto (fun n : ℕ => (n:ℝ)^4*mixedVariance (S n) (primeProfile n) (strictProfile u s n))
      Filter.atTop (nhds 0) := by
  obtain ⟨C,C0,hC⟩ := strict_real_amplitude hu
  let A : ℝ := max 2 C
  have A2 : 2≤A := le_max_left _ _
  have A0 : 0≤A := (by norm_num : (0:ℝ)≤2).trans A2
  apply mixed_band_from_actual_budgets_at hu D w B S primeProfile (strictProfile u s)
    (fun n i => (m n i).principal) (fun n i => (m n i).exceptional (D n))
    A A0 wl dpos dsmall logcap card pCap eCap
  filter_upwards [dpos,dcut,size,Filter.eventually_gt_atTop (0:ℕ),hC] with n pos dc sz n1 amp
  intro gamma h
  let j := m n gamma
  have ls : j.M.natDegree+j.k≤D n := sz gamma h
  have zcap := strictCut_le_degree hu n1
  have kn : j.k≤n := by omega
  let := Part46l4.residueFintype j.monic
  let : Fintype (Part53HayesActualMass.U j.k) :=
    Fintype.ofEquiv (Digits j.k) (Part53HayesCoordinates.fullBinaryDigits j.k).symm
  let : Fintype (MulChar (Ray j.M j.k) ℂ) := Fintype.ofFinite _
  refine ⟨j.principal_nonneg,j.exceptional_nonneg _,?_⟩
  apply selected_general_mode_bound hu j pos n1 kn ls (by omega) s A2
  intro chi
  exact (amp j.M j.monic j.k chi s).trans
    (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))


theorem actual_mixed_offbox_variance_at {u : ℝ} (hu : 1<u) (D w : ℕ → ℕ) (B : ℕ)
    (S : ∀ n : ℕ, Finset (Digits n)) (s : Part53FixedRoughBinPrime.Population)
    (W : ℕ → F[X]) (wn : ∀ n, w n ≤ n)
    (wl : Tendsto w atTop atTop)
    (dpos : ∀ᶠ n : ℕ in atTop, 1 ≤ D n)
    (dsmall : ∀ᶠ n : ℕ in atTop, (D n:ℝ) ≤ Real.sqrt (n:ℝ))
    (logcap : ∀ᶠ n : ℕ in atTop, (2:ℝ)^(D n) ≤ (n:ℝ)^B)
    (dcut : ∀ᶠ n : ℕ in atTop, D n < strictCut u n)
    (divides : ∀ᶠ n : ℕ in atTop, ∀ M : F[X], M.Monic → M.natDegree ≤ w n → M∣W n)
    (off : ∀ᶠ n : ℕ in atTop, ∀ i∈S n, i∉Part53BoxParseval.retained (boxMap (W n) (wn n)).ker)
    (bounded : ∀ᶠ n : ℕ in atTop, ∀ i∈S n, ∃ m : Mode n i, m.k ≤ n ∧ m.M.natDegree+m.k ≤ D n) :
    Tendsto (fun n : ℕ => (n:ℝ)^4*mixedVariance (S n) (primeProfile n) (strictProfile u s n))
      atTop (nhds 0) := by
  have H : ∀ᶠ n : ℕ in atTop, ∃ m : ∀ i : Digits n, Mode n i,
      ∀ i∈S n, (w n < (m i).M.natDegree+(m i).k ∧ (m i).M.natDegree+(m i).k ≤ D n) ∧
        Exact (m i) := by
    filter_upwards [divides,off,bounded] with n hd ho hb
    exact choose_offbox_modes (wn n) (S n) hd ho hb
  have fallback (n : ℕ) (i : Digits n) : Nonempty (Mode n i) := by
    obtain ⟨b,h⟩ := upperBit_surj_onto_tail (le_refl n) i (by intro a h; omega)
    exact ⟨⟨n,1,monic_one,0,b,by intro j; rw [h]; simp [ratBit]⟩⟩
  let m (n : ℕ) : ∀ i : Digits n, Mode n i :=
    if h : ∃ m : ∀ i : Digits n, Mode n i,
      ∀ i∈S n, (w n < (m i).M.natDegree+(m i).k ∧ (m i).M.natDegree+(m i).k ≤ D n) ∧
          Exact (m i) then Classical.choose h else fun i => Classical.choice (fallback n i)
  have valid : ∀ᶠ n : ℕ in atTop, ∀ i∈S n,
      (w n < (m n i).M.natDegree+(m n i).k ∧ (m n i).M.natDegree+(m n i).k ≤ D n) ∧
        Exact (m n i) := H.mono (fun n h => by simpa only [m,dite_eq_left h] using Classical.choose_spec h)
  have pbounds (n : ℕ) (h : ∀ i∈S n,
        (w n < (m n i).M.natDegree+(m n i).k ∧ (m n i).M.natDegree+(m n i).k ≤ D n) ∧
          Exact (m n i)) :=
    actual_window_budgets (S n) (m n) (fun i hi => (h i hi).1) (fun i hi => (h i hi).2.1)
      (fun i hi => exact_height_nonzero (h i hi).2)
  apply actual_mixed_variance_from_budgets_at hu D w B S m s wl dpos dsmall logcap dcut
  · apply valid.mono
    intro n h
    have q := (pbounds n h).1
    rw [mul_comm (2:ℕ) (D n),pow_mul] at q
    exact_mod_cast q
  · exact valid.mono (fun n h i hi => (h i hi).1.2)
  · exact valid.mono (fun n h => (pbounds n h).2)
  · filter_upwards [dpos,valid] with n d h
    exact actual_exception_budget d (S n) (m n) (fun i hi => (h i hi).1) (fun i hi => (h i hi).2)



private theorem strictProfile_abs_le_one (u : ℝ) (s : Population) (n : ℕ) (x : Digits n) :
    |strictProfile u s n x|≤1 := by
  unfold strictProfile
  split
  · rw [←profileSign_cast,Complex.ofReal_re]
    cases s
    · norm_num [profileSign]
    · change |(muK (monicOf x).val:ℝ)|≤1
      exact_mod_cast abs_muK_le_one (monicOf x).val
    · change |(lambdaK (monicOf x).val:ℝ)|≤1
      exact_mod_cast Part34.abs_lamK_le_one (monicOf x).val
  · norm_num

private theorem window_strict_cut {u : ℝ} (hu : 1<u) :
    ∀ᶠ n : ℕ in atTop, window n<strictCut u n := by
  have t : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [window_sqrt,t.eventually_ge_atTop (u+1)] with n hn hd
  have hp : 0<u := by linarith
  have hs : u*Real.sqrt (n:ℝ)≤n := by
    have H := mul_le_mul_of_nonneg_right (show u≤Real.sqrt (n:ℝ) by linarith)
      (Real.sqrt_nonneg (n:ℝ))
    nlinarith only [H,Real.sq_sqrt (show 0≤(n:ℝ) by positivity)]
  have nn : ((window n:ℕ):ℝ) ≤ (n:ℝ)/u := by
    apply (le_div_iff₀ hp).mpr
    calc
      _ = u*(window n:ℝ) := mul_comm _ _
      _ ≤ u*Real.sqrt (n:ℝ) := mul_le_mul_of_nonneg_left hn hp.le
      _ ≤ _ := hs
  unfold strictCut
  exact Nat.lt_succ_of_le (Nat.le_floor nn)


theorem actual_binary_offbox_variance_at {u : ℝ} (hu : 1<u) (w : ℕ → ℕ) (wn : ∀ n, w n≤n)
    (wl : Tendsto w atTop atTop) (s : Population) :
    let H (n : ℕ) := (boxMap (Part53UniversalScreen.W F (w n)) (wn n)).ker
    Tendsto (fun n : ℕ => (n:ℝ)^4*((∑ h,
      (correlation (primeProfile n) (strictProfile u s n) h -
        average (H n) (correlation (primeProfile n) (strictProfile u s n)) h)^2) /
        (Fintype.card (Digits n):ℝ))) atTop (𝓝 0) := by
  dsimp only
  let W (n : ℕ) := Part53UniversalScreen.W F (w n)
  let H (n : ℕ) := (boxMap (W n) (wn n)).ker
  let S (n : ℕ) := rayPart (rankCut n) ((univ : Finset (Digits n)) \ retained (H n))
  have dc : ∀ᶠ (n : ℕ) in atTop, window n<strictCut u n := window_strict_cut hu
  have cut : ∀ᶠ (n : ℕ) in atTop, ∀ M : F[X], M.Monic → M.natDegree≤w n → M∣W n :=
    Eventually.of_forall (fun _ _ hm d => Part53UniversalScreen.dvd_W F hm d)
  have off : ∀ᶠ (n : ℕ) in atTop, ∀ i∈S n,i∉retained (H n) :=
    Eventually.of_forall (fun n i hi => (mem_sdiff.mp (mem_rayPart.mp hi).1).2)
  have bounded : ∀ᶠ (n : ℕ) in atTop, ∀ i∈S n,
      ∃ m : Mode n i, m.k≤n ∧ m.M.natDegree+m.k≤window n := by
    apply Eventually.of_forall
    intro n i hi
    obtain ⟨N,a,k,kn,Nm,ua,bound,b,expansion⟩ := (mem_rayPart.mp hi).2
    exact ⟨⟨k,N,Nm,a,b,expansion⟩,kn,bound⟩
  have q := actual_mixed_offbox_variance_at hu window w 48 S s W wn
    wl (Eventually.of_forall window_pos) window_sqrt window_poly dc cut off bounded
  have ray := q.congr (fun n => by rw [mixedVariance_eq])
  exact scaled_variance_of_ray H (strictProfile u s) (strictProfile_abs_le_one u s) ray


end

end SuperPolyChar2.Part53GeneralFullVariance

#print axioms SuperPolyChar2.Part53GeneralFullVariance.actual_binary_offbox_variance_at
