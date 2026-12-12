import SuperPolyChar2.Part51Quadratic
import SuperPolyChar2.Part51EndToEnd

/-!
# Linearized values with an arbitrary common coefficient

Normalize the square class once, retaining every value and controlling the
height before composition with a modulus. Both conditional means share one
constant valid for every degree from two on, even on empty layers.
-/

namespace SuperPolyChar2.ExtensionLinearized

open Polynomial Filter Char2Chowla.Part27a1
open Part51 Part51TypeITransfer Part51RoughTransfer Part51Schedule
open scoped Classical Topology
attribute [local instance] fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] in
/-- Bound the binary degree directly in terms of the even degree and the
number of fixed leading coefficients, independently of the odd degree. -/
theorem infinity_degree {V : Type*} [AddCommGroup V] (E D : K[X]) (L : V →+ K[X])
    (v : ℕ) (hv : 0 < v) (hD : D ≠ 0) (hlt : D.natDegree < E.natDegree)
    (hgap : ∀ x, (L x).natDegree + v ≤ E.natDegree) :
    Part50.DiffDegree (fun x => Part50SwanBridge.infinityTrace (E + L x) D)
      (4 + Nat.log2 (E.natDegree / v)) := by
  let e := E.natDegree - D.natDegree - 1
  apply (Part51InfinityDegree.infinityTrace_degree_of_top_gap E D L e v hv hD
    (by dsimp [e]; omega) hgap).mono
  let k := Nat.log2 (E.natDegree / v)
  have hl : E.natDegree < 2^(k+1) * v :=
    (Nat.div_lt_iff_lt_mul hv).mp Nat.lt_log2_self
  have hlt' : (2*e-1)/v < 2^(k+1+1) := by
    rw [Nat.div_lt_iff_lt_mul hv, pow_succ _ (k+1), mul_right_comm, mul_comm _ 2]
    dsimp [e]
    omega
  by_cases hz : (2*e-1)/v = 0
  · rw [hz]
    simp
    omega
  · have h := (Nat.log2_lt hz).mpr hlt'
    dsimp [k] at h
    omega

/-- Direct evaluation in the Frobenius-power convention, starting with the
quadratic term at index zero. -/
noncomputable def value {s : ℕ} (Q A B : K[X]) (c : Fin s → K[X]) (F : K[X]) : K[X] :=
  Q * (∑ j, c j * F^(2^(j : ℕ)))^2 + A*F + B

omit [Fintype K] in
theorem value_eq_linearized {s : ℕ} (Q A B : K[X]) (c : Fin s → K[X]) (F : K[X]) :
    value Q A B c F = linearized Q A B c F := by
  have h (t : Finset (Fin s)) : (∑ j ∈ t, c j * F^(2^(j : ℕ)))^2 =
      ∑ j ∈ t, (c j * F^(2^(j : ℕ)))^2 := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, CharTwo.add_sq, ih]
  simp only [value, linearized, frobIter_eq_pow, h]

/-- Exact change of coefficients, simultaneously for all inputs. -/
theorem normalize_value {s : ℕ} {Q : K[X]} (hQ : Q ≠ 0) (A B : K[X]) (c : Fin s → K[X]) :
    ∃ R U : K[X], R.Monic ∧ Squarefree R ∧ U ≠ 0 ∧ Q = R*U^2 ∧
      (∀ h, HeightLE Q A B c h → HeightLE R A B (fun j => U*c j) (2*h)) ∧
      (∀ F, value Q A B c F = linearized R A B (fun j => U*c j) F) := by
  obtain ⟨R,U,hR,hRs,hU,he,hRd,hUd⟩ :=
    Part51Quadratic.quadratic_coefficient_factorization hQ
  refine ⟨R,U,hR,hRs,hU,he,?_,?_⟩
  · rintro h ⟨hq,ha,hb,hc⟩
    exact ⟨by omega,by omega,by omega,fun j =>
      natDegree_mul_le.trans (by have := hc j; omega)⟩
  · intro F
    rw [← value_eq_linearized, value, value, he]
    simp only [mul_assoc, ← Finset.mul_sum, mul_pow]

/-- Uniform in the full input data, with no monicity restriction on Q. -/
theorem height_uniform (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q A B : K[X]) (c : Fin (d+1) → K[X]) (h n : ℕ),
      HeightLE Q A B c h → Q ≠ 0 → A ≠ 0 → c (Fin.last d) ≠ 0 → 0 < n →
      |monicAvg n (fun F => (muK (value Q A B c F) : ℝ))| ≤
        C * ((h : ℝ) + 1 + decayScale n) / (n : ℝ) := by
  obtain ⟨C,hC,hmain⟩ := Part51Main.height_uniform_mu (K := K) d
  refine ⟨2*C,by positivity,?_⟩
  intro Q A B c h n hh hQ hA hc hn
  obtain ⟨R,U,hR,hRs,hU,_,hh',hval⟩ := normalize_value hQ A B c
  simp only [hval]
  have h₁ := hmain R A B (fun j => U*c j) (2*h) n (hh' h hh) hR hRs hA
    (mul_ne_zero hU hc) hn
  refine h₁.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  push_cast
  rw [mul_comm 2 C, mul_assoc]
  have hs : 0 ≤ decayScale n := by
    unfold decayScale; positivity
  exact mul_le_mul_of_nonneg_left (by linarith) hC

omit [CharP K 2] in
private theorem abs_multiple_le_one (M : K[X]) (n : ℕ) (w : K[X] → ℝ)
    (hw : ∀ F, |w F| ≤ 1) : |multipleAvg M n w| ≤ 1 := by
  rw [multipleAvg, abs_div, abs_of_nonneg (show (0:ℝ) ≤ Fintype.card {F : MonicDegK K n // M ∣ F.1} by positivity)]
  by_cases h : (Fintype.card {F : MonicDegK K n // M ∣ F.1} : ℝ) = 0
  · rw [h,div_zero]
    norm_num
  · rw [div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum (fun F _ => hw F.1.1)).trans (by simp)

/-- The conductor contributes additively to the height, also when the
coefficients and the modulus vary simultaneously. -/
theorem height_uniform_multiples (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q A B : K[X]) (c : Fin (d+1) → K[X]) (h n : ℕ) (M : K[X]),
      HeightLE Q A B c h → Q ≠ 0 → A ≠ 0 → c (Fin.last d) ≠ 0 → 0 < n → M.Monic →
      |multipleAvg M n (fun F => (muK (value Q A B c F) : ℝ))| ≤
        C * ((h : ℝ) + 1 + 2^(d+1)*(M.natDegree : ℝ) + decayScale n) / (n : ℝ) := by
  obtain ⟨C,hC,hmain⟩ := height_uniform (K := K) d
  refine ⟨max 2 (2*C),by positivity,?_⟩
  intro Q A B c h n M hh hQ hA hc hn hM
  let x := (h : ℝ) + 1 + 2^(d+1)*(M.natDegree : ℝ) + decayScale n
  have hs : 0 ≤ decayScale n := by unfold decayScale; positivity
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hn' : 0 < (n : ℝ) := by positivity
  by_cases hm : 2*M.natDegree ≤ n
  · let k := n-M.natDegree
    have hk : 0 < k := by dsimp [k]; omega
    have hk' : 0 < (k : ℝ) := by positivity
    have hnk : (n : ℝ) ≤ 2*k := by exact_mod_cast (show n ≤ 2*k by dsimp [k]; omega)
    rw [multipleAvg_eq_monicAvg hM (by omega)]
    simp only [value_eq_linearized, linearized_multiply]
    have h₁ := hmain Q (A*M) B (multipleCoeffs M c) _ k (hh.multiply M) hQ
      (mul_ne_zero hA hM.ne_zero) (multipleCoeffs_ne_zero hM.ne_zero hc) hk
    simp only [value_eq_linearized] at h₁
    refine h₁.trans ?_
    have hh' : ((h+2^(d+1)*M.natDegree : ℕ) : ℝ) + 1 + decayScale k ≤ x := by
      dsimp [x]
      push_cast
      linarith [decayScale_mono hk (show k ≤ n by dsimp [k]; omega)]
    calc
      _ ≤ C*x/k := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh' hC) hk'.le
      _ ≤ 2*C*x/n := by
        apply (div_le_div_iff₀ hk' hn').mpr
        nlinarith only [mul_le_mul_of_nonneg_left hnk (mul_nonneg hC hx)]
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hx) hn'.le
  · refine (abs_multiple_le_one M n _ (fun _ => abs_muK_real_le_one _)).trans ?_
    have hnm : (n : ℝ) ≤ 2*M.natDegree :=
      by exact_mod_cast (show n ≤ 2*M.natDegree by omega)
    have hm' : (M.natDegree : ℝ) ≤ x := by
      have hp : (1 : ℝ) ≤ 2^(d+1) := one_le_pow₀ (by norm_num)
      dsimp [x]
      linarith [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) M.natDegree),
        Nat.cast_nonneg (α := ℝ) h]
    rw [le_div_iff₀ hn', one_mul]
    exact (hnm.trans (by linarith : (2:ℝ)*M.natDegree ≤ 2*x)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)



/-- One constant works for both weights and every degree n ≥ 2. No lower
bound depending on the modulus is needed for the Liouville estimate. -/
theorem uniform_typeI {d : ℕ} (Q A B : K[X]) (c : Fin (d+1) → K[X])
    (hQ : Q ≠ 0) (hA : A ≠ 0) (hc : c (Fin.last d) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ M : K[X], M.Monic →
      max |multipleAvg M n (fun F => (muK (value Q A B c F) : ℝ))|
        |multipleAvg M n (fun F => (lambdaK (value Q A B c F) : ℝ))| ≤
        C * targetRate M.natDegree n := by
  obtain ⟨R,U,hR,hRs,hU,_,_,hval⟩ := normalize_value hQ A B c
  obtain ⟨C₁,h₁,hm⟩ := Part51EndToEnd.uniform_typeI_mobius R A B (fun j => U*c j)
    hR hRs hA (mul_ne_zero hU hc)
  obtain ⟨C₂,_,hl⟩ := Part51EndToEnd.uniform_typeI_liouville R A B (fun j => U*c j)
    hR hA (mul_ne_zero hU hc)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hl
  refine ⟨max C₁ (max C₂ N), h₁.trans (le_max_left ..), ?_⟩
  intro n hn M hM
  simp only [hval]
  have ht := targetRate_nonneg M.natDegree n
  apply max_le
  · exact (hm n hn M hM).trans (mul_le_mul_of_nonneg_right (le_max_left ..) ht)
  · by_cases h : N ≤ n
    · exact (hN n h M hM).trans
        (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) ht)
    · refine (abs_multiple_le_one M n _ (fun _ => abs_lambdaK_real_le_one _)).trans ?_
      have hle : (n : ℝ) ≤ max C₁ (max C₂ N) :=
        (show (n : ℝ) ≤ N by exact_mod_cast (le_of_not_ge h)).trans
          ((le_max_right ..).trans (le_max_right ..))
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hle ht)
      have hn' : (n : ℝ) ≠ 0 := by positivity
      unfold targetRate
      rw [mul_div_cancel₀ _ hn']
      exact (one_le_decayScale hn).trans (le_add_of_nonneg_left (by positivity))

/-- Specializing to the unit modulus also gives the finite-degree,
simultaneous square-root logarithmic rate over the full monic layer. -/
theorem uniform_mean {d : ℕ} (Q A B : K[X]) (c : Fin (d+1) → K[X])
    (hQ : Q ≠ 0) (hA : A ≠ 0) (hc : c (Fin.last d) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      max |monicAvg n (fun F => (muK (value Q A B c F) : ℝ))|
        |monicAvg n (fun F => (lambdaK (value Q A B c F) : ℝ))| ≤
        C * Real.sqrt (Real.log (n : ℝ) / n) := by
  obtain ⟨C,hC,h⟩ := uniform_typeI Q A B c hQ hA hc
  refine ⟨C,hC,?_⟩
  intro n hn
  have h₁ := h n hn 1 monic_one
  have hN : (1 : K[X]).natDegree ≤ n := by simp
  simpa only [multipleAvg_eq_monicAvg monic_one hN, natDegree_one, Nat.sub_zero, one_mul,
    Part51LambdaAsymptotic.targetRate_zero_eq_sqrt_log_div (show 0 < n by omega)] using h₁

/-- The same arbitrary-coefficient normalization preserves the strict
minimum-prime-degree cutoff on the input itself. -/
theorem rough_means {d : ℕ} (Q A B : K[X]) (c : Fin (d+1) → K[X])
    (hQ : Q ≠ 0) (hA : A ≠ 0) (hc : c (Fin.last d) ≠ 0) :
    Tendsto (fun n => roughAverage K (cutoff n) n
      (fun F => (muK (value Q A B c F) : ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun n => roughAverage K (cutoff n) n
      (fun F => (lambdaK (value Q A B c F) : ℝ))) atTop (𝓝 0) := by
  obtain ⟨R,U,hR,hRs,hU,_,_,hval⟩ := normalize_value hQ A B c
  simp only [hval]
  exact ⟨Part51EndToEnd.tendsto_rough_mobius R A B (fun j => U*c j)
    hR hRs hA (mul_ne_zero hU hc),
    Part51EndToEnd.tendsto_rough_liouville R A B (fun j => U*c j)
      hR hA (mul_ne_zero hU hc)⟩

section PrimeBand

open Finset Char2Chowla.Part27b2A
attribute [local instance] fintypeDegreeLTK

private noncomputable def bandMass (s : Finset ℕ) (F : K[X]) : ℕ :=
  ∑ j ∈ s, ∑ P ∈ monicIrredFinsetK K j, if P ∣ F then P.natDegree else 0

omit [CharP K 2] in
private theorem bandMass_add_large {s : Finset ℕ} {b : ℕ} (hs : ∀ j ∈ s, j ≤ b)
    {F : K[X]} (hf : F ≠ 0) :
    bandMass s F + (if F ≠ 0 ∧ ∃ P ∈ irredSuppK F, b < P.natDegree then b else 0)
      ≤ F.natDegree := by
  let U := (s.biUnion (monicIrredFinsetK K)).filter (fun P => P ∣ F)
  have dis : (s : Set ℕ).PairwiseDisjoint (monicIrredFinsetK K) := by
    intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro P hi hj
    exact hij ((mem_monicIrredFinsetK.mp hi).2.1.symm.trans
      (mem_monicIrredFinsetK.mp hj).2.1)
  have he : bandMass s F = ∑ P ∈ U, P.natDegree := by
    dsimp [U, bandMass]
    rw [sum_filter, sum_biUnion dis]
  have hu (P : K[X]) (hp : P ∈ U) : P ∈ irredSuppK F ∧ P.natDegree ≤ b := by
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp h
    obtain ⟨hm,hd,hi⟩ := mem_monicIrredFinsetK.mp h
    exact ⟨(mem_irredSuppK_iff hf).mpr ⟨hm,hi,hp⟩,hd.le.trans (hs j hj)⟩
  have hall : ∑ P ∈ irredSuppK F, P.natDegree ≤ F.natDegree := by
    have hprod : (∏ P ∈ irredSuppK F, P) ∣ F :=
      (prod_monic_primes_dvd_iff_K (fun _ hP => monic_of_mem_irredSuppK hP)
        (fun _ hP => prime_of_mem_irredSuppK hP) F).mpr
        (fun _ hP => ((mem_irredSuppK_iff hf).mp hP).2.2)
    rw [← natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)]
    exact natDegree_le_of_dvd hprod hf
  rw [he]
  split_ifs with h
  · obtain ⟨_,P,hP,hb⟩ := h
    have sub : U ⊆ (irredSuppK F).erase P := by
      intro Q hQ
      exact mem_erase.mpr ⟨fun e => (not_le_of_gt hb) (e ▸ (hu Q hQ).2), (hu Q hQ).1⟩
    refine (Nat.add_le_add (sum_le_sum_of_subset sub) hb.le).trans ?_
    rwa [sum_erase_add _ _ hP]
  · rw [add_zero]
    exact (sum_le_sum_of_subset (show U ⊆ irredSuppK F from fun P hP => (hu P hP).1)).trans hall

private theorem bandMass_zero {s : Finset ℕ} {b : ℕ} (hs : ∀ j ∈ s, 1 ≤ j ∧ j ≤ b) :
    bandMass s (0 : K[X]) ≤ s.card * (qK K)^b := by
  rw [← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro j hj
  have h := hs j hj
  calc
    _ = ∑ _P ∈ monicIrredFinsetK K j, j := by
      apply sum_congr rfl
      intro P hp
      simp [(mem_monicIrredFinsetK.mp hp).2.1]
    _ = j * Iq K j := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
    _ ≤ (qK K)^j := Iq_upper_bound h.1
    _ ≤ _ := Nat.pow_le_pow_right (qK_pos (K:=K)) h.2

omit [CharP K 2] in
private theorem bandMass_total {N : ℕ} {H C : K[X]} (hH : H ≠ 0)
    {s : Finset ℕ} (hs : ∀ j ∈ s, H.natDegree < j ∧ j ≤ N) :
    ∑ y : degreeLT K N, bandMass s (H*y.1+C) =
      ∑ j ∈ s, j * Iq K j * (qK K)^(N-j) := by
  unfold bandMass
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hj₁,hj₂⟩ := hs j hj
  rw [sum_comm]
  calc
    _ = ∑ _P ∈ monicIrredFinsetK K j, ((qK K)^(N-j) * j) := by
      apply sum_congr rfl
      intro P hp
      obtain ⟨hm,hd,hi⟩ := mem_monicIrredFinsetK.mp hp
      have hcop : IsCoprime H P := (hi.coprime_iff_not_dvd.mpr
        (fun h => hj₁.not_ge (hd ▸ natDegree_le_of_dvd h hH))).symm
      rw [← sum_filter, sum_const, smul_eq_mul,
        Part33a.card_degreeLTK_ap_dvd hm hcop (hd.le.trans hj₂), hd]
    _ = _ := by rw [sum_const, smul_eq_mul]; unfold Iq; ring

private theorem bandMass_lower {N L : ℕ} {H C : K[X]} (hH : H ≠ 0)
    {s : Finset ℕ} (hs : ∀ j ∈ s, H.natDegree < j ∧ 2*L+2 ≤ j ∧ j ≤ N) :
    s.card * (qK K)^N ≤
      (∑ y : degreeLT K N, bandMass s (H*y.1+C)) + s.card * (qK K)^(N-L) := by
  rw [bandMass_total hH (fun j hj => ⟨(hs j hj).1,(hs j hj).2.2⟩)]
  rw [← smul_eq_mul, ← sum_const, ← smul_eq_mul s.card, ← sum_const, ← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  obtain ⟨_,hmin,hmax⟩ := hs j hj
  have hp := Nat.mul_le_mul_right ((qK K)^(N-j))
    (Part32c.Iq_exact_lower_bound (K:=K) (show 1 ≤ j by omega))
  rw [add_mul, ← pow_add, ← pow_add, Nat.add_sub_of_le hmax] at hp
  exact hp.trans (Nat.add_le_add_left (Nat.pow_le_pow_right (qK_pos (K:=K))
    (show j/2+1+(N-j) ≤ N-L by omega)) _)

/-- A complementary first moment detects prime factors longer than the
parameter box. The interval [2L+2,b] loses at most two units in mean:
one from the irreducible count and one from a possible zero value. -/
theorem large_prime_first_moment {H C : K[X]} (hH : H ≠ 0)
    {N L b D : ℕ} (hsmall : H.natDegree < 2*L+2) (hsize : N ≤ (qK K)^L)
    (hb : b+L ≤ N) (hdeg : ∀ y : degreeLT K N, (H*y.1+C).natDegree ≤ D) :
    b * ((univ : Finset (degreeLT K N)).filter (fun y =>
      H*y.1+C ≠ 0 ∧ ∃ P ∈ irredSuppK (H*y.1+C), b < P.natDegree)).card +
      (Icc (2*L+2) b).card * (qK K)^N ≤ (D+2)*(qK K)^N := by
  let s := Icc (2*L+2) b
  let F := fun y : degreeLT K N => H*y.1+C
  let B := fun y : degreeLT K N =>
    F y ≠ 0 ∧ ∃ P ∈ irredSuppK (F y), b < P.natDegree
  have hs (j : ℕ) (hj : j ∈ s) : 2*L+2 ≤ j ∧ j ≤ b := mem_Icc.mp hj
  have hmass := bandMass_lower (C:=C) (N:=N) (L:=L) (s:=s) hH
    (fun j hj => by have := hs j hj; omega)
  have hcount : s.card ≤ N := by
    dsimp [s]
    rw [Nat.card_Icc]
    omega
  have hcost : s.card * (qK K)^(N-L) ≤ (qK K)^N := by
    refine (Nat.mul_le_mul_right _ (hcount.trans hsize)).trans ?_
    rw [← pow_add, Nat.add_sub_of_le (show L ≤ N by omega)]
  have hz : ((univ : Finset (degreeLT K N)).filter (fun y => F y = 0)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    exact Subtype.ext (mul_left_cancel₀ hH (add_right_cancel he))
  have hpt (y : degreeLT K N) :
      bandMass s (F y) + (if B y then b else 0) ≤
        D + (if F y = 0 then s.card * (qK K)^b else 0) := by
    by_cases hy : F y = 0
    · have hno : ¬ B y := fun h => h.1 hy
      rw [ite_eq_right hno, add_zero, ite_eq_left hy, hy]
      exact (bandMass_zero (fun j hj => by have := hs j hj; omega)).trans
        (Nat.le_add_left _ _)
    · rw [ite_eq_right hy,add_zero]
      exact (bandMass_add_large (fun j hj => (hs j hj).2) hy).trans (hdeg y)
  have hup := sum_le_sum (s := univ) (fun y _ => hpt y)
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const,
    sum_const, sum_const, card_univ, card_degreeLTK, smul_eq_mul, smul_eq_mul,
    smul_eq_mul] at hup
  have hz' := Nat.mul_le_mul_right (s.card * (qK K)^b) hz
  rw [one_mul] at hz'
  have hzp := hz'.trans ((Nat.mul_le_mul_left s.card
    (Nat.pow_le_pow_right (qK_pos (K:=K)) (show b ≤ N-L by omega))).trans hcost)
  change b * ((univ : Finset (degreeLT K N)).filter B).card +
    s.card * (qK K)^N ≤ (D+2)*(qK K)^N
  change s.card * (qK K)^N ≤ (∑ y : degreeLT K N, bandMass s (F y)) +
    s.card * (qK K)^(N-L) at hmass
  rw [mul_comm b,add_mul,mul_comm D]
  dsimp only [B] at hup ⊢
  omega

end PrimeBand

end SuperPolyChar2.ExtensionLinearized
