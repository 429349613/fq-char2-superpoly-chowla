import SuperPolyChar2.Part53HarmonicLimit
import SuperPolyChar2.Part53RoughU3Constants

/-! # From harmonic simplexes to actual fixed-r rough polynomial masses -/
namespace SuperPolyChar2.Part53GeneralPooledLimit
open Finset Filter Polynomial Char2Chowla.Part27a1
open Char2Chowla.Part27b2A Part53RoughRayProducts Part53GeneralRoughPopulation Part53FixedRoughBinPrime Part53HarmonicSimplex Part53HarmonicLimit
open scoped Classical Topology
noncomputable section

variable (K : Type*) [Field K] [Fintype K] [CharP K 2]

def primeRatio (m : ℕ) : ℝ := (m:ℝ)*(Iq K m:ℝ)/(qK K:ℝ)^m

theorem primeRatio_prod_uniform (r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z : ℕ in atTop, ∀ d : Fin r → ℕ, (∀ i, z ≤ d i) →
      |(∏ i, primeRatio K (d i))-1| < ε := by
  let p (d : Fin r → ℝ) : ℝ := ∏ i, d i
  have cp : Continuous p := continuous_finsetProd _ (fun i _ => continuous_apply i)
  have I : p (fun _ => 1) = 1 := by simp [p]
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp cp.continuousAt ε he
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (show Tendsto (primeRatio K) atTop (𝓝 1) from
      Part46m2.prime_ratio_one K) δ hδ)
  filter_upwards [eventually_ge_atTop Z] with z hz d h
  have hh : dist (fun i => primeRatio K (d i)) (fun _ : Fin r => (1:ℝ)) < δ :=
    (dist_pi_lt_iff hδ).mpr (fun i => hZ _ (hz.trans (h i)))
  have H := hc hh
  rw [I,Real.dist_eq] at H
  exact H

def primeSimplex (n z r : ℕ) : ℝ :=
  (n:ℝ)/(r.factorial:ℝ) *
    (∑ d ∈ degreeSimplex n z r, ∏ i, (Iq K (d i) : ℝ)) / (qK K:ℝ)^n

omit [CharP K 2] in
private theorem primeSimplex_factor (n z r : ℕ) (hz : 0 < z) :
    primeSimplex K n z r =
      (n:ℝ)/(r.factorial:ℝ) *
        ∑ d ∈ degreeSimplex n z r, harmonicProduct d * ∏ i, primeRatio K (d i) := by
  have q0 : (qK K:ℝ) ≠ 0 := by
    exact_mod_cast (show qK K ≠ 0 from Nat.ne_of_gt Fintype.card_pos)
  unfold primeSimplex
  rw [mul_div_assoc,sum_div]
  congr 1
  apply sum_congr rfl
  intro d hd
  have H := mem_degreeSimplex.mp hd
  rw [←H.2,←prod_pow_eq_pow_sum,←Finset.prod_div_distrib, harmonicProduct, ←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have hDi : (d i:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hz.trans_le (H.1 i))
  unfold primeRatio
  field_simp [q0,hDi]

omit [CharP K 2] in
/-- Uniform replacement of every actual prime degree row by its harmonic
density, with the whole error controlled by the nonnegative harmonic layer. -/
theorem primeSimplex_diff_bound (n z r : ℕ) (hz : 0 < z)
    {ε : ℝ} (H : ∀ d : Fin r → ℕ, (∀ i, z ≤ d i) →
      |(∏ i, primeRatio K (d i))-1| ≤ ε) :
    |primeSimplex K n z r-harmonicLayer n z r| ≤ ε*harmonicLayer n z r := by
  rw [primeSimplex_factor K n z r hz]
  unfold harmonicLayer harmonicSum
  rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)/(r.factorial:ℝ)),
    ←sum_sub_distrib]
  calc
    _ ≤ (n:ℝ)/(r.factorial:ℝ) * ∑ d ∈ degreeSimplex n z r,
          |harmonicProduct d * (∏ i, primeRatio K (d i))-harmonicProduct d| := by
      exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (n:ℝ)/(r.factorial:ℝ) * ∑ d ∈ degreeSimplex n z r, harmonicProduct d * ε := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro d hd
      have hp : 0 ≤ harmonicProduct d := by unfold harmonicProduct; positivity
      rw [←mul_sub_one,abs_mul,abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (H d (mem_degreeSimplex.mp hd).1) hp
    _ = _ := by rw [←sum_mul]; ring

theorem primeSimplex_tendsto (k : ℕ) (n z : ℕ → ℕ) {u : ℝ}
    (hu : 1 < u) (hz : Tendsto z atTop atTop)
    (hr : Tendsto (fun j => (n j:ℝ)/(z j:ℝ)) atTop (𝓝 u)) :
    Tendsto (fun j => primeSimplex K (n j) (z j) (k+1)) atTop (𝓝 (kernel k u)) := by
  have lim := harmonic_layer_tendsto k n z hu hz hr
  let B := |kernel k u|+1
  have B0 : 0 < B := by dsimp [B]; positivity
  have hB : ∀ᶠ j in atTop, harmonicLayer (n j) (z j) (k+1) ≤ B :=
    lim.eventually (eventually_le_nhds (show kernel k u < B by
      dsimp [B]; linarith [le_abs_self (kernel k u)]))
  have err : Tendsto (fun j => primeSimplex K (n j) (z j) (k+1) -
    harmonicLayer (n j) (z j) (k+1)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro a a0
    let ε := a/(2*B)
    have e0 : 0 < ε := by dsimp [ε]; positivity
    have E := hz.eventually (primeRatio_prod_uniform K (k+1) e0)
    filter_upwards [E,hB,tendsto_atTop.mp hz 1] with j hm hb hzp
    rw [Real.dist_eq,sub_zero]
    refine (primeSimplex_diff_bound K (n j) (z j) (k+1) hzp
      (fun d h => (hm d h).le)).trans_lt ?_
    calc
      _ ≤ ε*B := mul_le_mul_of_nonneg_left hb e0.le
      _ = a/2 := by dsimp [ε]; field_simp [B0.ne']
      _ < a := by linarith
  have H := err.add lim
  simpa only [zero_add,sub_add_cancel] using H

omit [CharP K 2] in
private theorem ordered_count (n z r : ℕ) :
    ((ordered (K:=K) n z r).card:ℝ) =
      ∑ d ∈ degreeSimplex n z r, ∏ i, (Iq K (d i):ℝ) := by
  have H := congrArg Complex.re (ordered_simplex_sum n z r (fun _ : K[X] => 1))
  have P (d : ℕ) : degreePrime (fun _ : K[X] => (1:ℂ)) d = (Iq K d:ℂ) := by
    simp [degreePrime,Iq]
  simp_rw [P] at H
  simpa [Complex.re_sum,←Complex.ofReal_natCast,←Complex.ofReal_prod] using H

omit [CharP K 2] in
private theorem ordered_card_decompose (n z r : ℕ) :
    ((ordered (K:=K) n z r).card:ℝ) =
      (r.factorial:ℝ)*((squarefreeLayer (K:=K) n z r).card:ℝ) +
      ((orderedRepeated (K:=K) n z r).card:ℝ) := by
  have H := congrArg Complex.re
    (factorial_weighted_layer (n:=n) (z:=z) (r:=r) (fun _ : K[X] => (1:ℂ)))
  have card : ((distinct (K:=K) n z r).card:ℝ) =
      (r.factorial:ℝ)*((squarefreeLayer (K:=K) n z r).card:ℝ) := by
    simpa [Complex.mul_re] using H
  have S := sum_filter_add_sum_filter_not (ordered (K:=K) n z r) Function.Injective
    (fun _ => (1:ℝ))
  change (∑ _ ∈ distinct (K:=K) n z r, (1:ℝ)) +
    (∑ _ ∈ orderedRepeated (K:=K) n z r,(1:ℝ)) = _ at S
  simp only [sum_const,nsmul_eq_mul,mul_one] at S
  rw [←S,card]

omit [CharP K 2] in
private theorem base_ge : 1 < (qK K:ℝ) := by
  have H : 1 < qK K := Fintype.one_lt_card
  exact_mod_cast H

omit [CharP K 2] in
theorem repeatedScale_tendsto (n z : ℕ → ℕ) {u : ℝ}
    (hu : 1 < u) (hz : Tendsto z atTop atTop)
    (hr : Tendsto (fun j => (n j:ℝ)/(z j:ℝ)) atTop (𝓝 u)) :
    Tendsto (fun j => (n j:ℝ)*((n j:ℝ)+1)*(qK K:ℝ)^(n j-z j)/(qK K:ℝ)^(n j)) atTop (𝓝 0) := by
  let q : ℝ := qK K
  let b := q⁻¹
  have q1 : 1 < q := base_ge K
  have q0 : 0 < q := by linarith
  have b0 : 0 ≤ b := by positivity
  have b1 : b < 1 := inv_lt_one_of_one_lt₀ q1
  have ed := (tendsto_pow_const_mul_const_pow_of_lt_one 2 b0 b1).comp hz
  have hbound : ∀ᶠ j in atTop, (n j:ℝ)*((n j:ℝ)+1)*q^(n j-z j)/q^(n j) ≤
      ((u+1)*(u+2))*((z j:ℝ)^2*b^(z j)) := by
    filter_upwards [hr.eventually (eventually_ge_nhds hu),
      hr.eventually (eventually_le_nhds (show u<u+1 by linarith)),tendsto_atTop.mp hz 1] with j hj hJ hZ
    have p : (0:ℝ)<z j := by exact_mod_cast hZ
    have enz : (z j:ℝ) ≤ n j := by simpa using (le_div_iff₀ p).mp hj
    have lezn : z j ≤ n j := by exact_mod_cast enz
    have En : (n j:ℝ) ≤ (u+1)*(z j:ℝ) := (div_le_iff₀ p).mp hJ
    have Ez : (1:ℝ) ≤ z j := by exact_mod_cast hZ
    have E : q^(n j-z j)/q^(n j)=b^(z j) := by
      conv_lhs => rhs; rw [show n j=n j-z j+z j by omega,pow_add]
      rw [div_mul_eq_div_div, div_self (pow_ne_zero _ q0.ne'), one_div, inv_pow]
    rw [mul_div_assoc,E]
    have Hb : (n j:ℝ)+1 ≤ (u+2)*(z j:ℝ) := by nlinarith only [En,Ez]
    calc
      _ ≤ (((u+1)*(z j:ℝ))*((u+2)*(z j:ℝ)))*b^(z j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul En Hb (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring
  have major := ed.const_mul ((u+1)*(u+2))
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) hbound
  simpa only [Function.comp_def,mul_zero] using major

theorem squarefree_layer_tendsto (k : ℕ) (n z : ℕ → ℕ) {u : ℝ}
    (hu : 1 < u) (hz : Tendsto z atTop atTop)
    (hr : Tendsto (fun j => (n j:ℝ)/(z j:ℝ)) atTop (𝓝 u)) :
    Tendsto (fun j => (n j:ℝ)*((squarefreeLayer (K:=K) (n j) (z j) (k+1)).card:ℝ) /
      (qK K:ℝ)^(n j)) atTop (𝓝 (kernel k u)) := by
  let E (j : ℕ) : ℝ := ((n j:ℝ)/((k+1).factorial:ℝ)) *
    ((orderedRepeated (K:=K) (n j) (z j) (k+1)).card:ℝ)/(qK K:ℝ)^(n j)
  have fn : (0:ℝ)<((k+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (k+1)
  have H : Tendsto E atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => by dsimp [E]; positivity) ?_
      (repeatedScale_tendsto K n z hu hz hr)
    apply Eventually.of_forall
    intro j
    have C : ((orderedRepeated (K:=K) (n j) (z j) (k+1)).card:ℝ) ≤
        ((k+1).factorial:ℝ)*(((n j:ℝ)+1)*(qK K:ℝ)^(n j-z j)) := by
      exact_mod_cast ordered_repeated_count_le (K:=K) (n j) (z j) (k+1)
    dsimp [E]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (mul_le_mul_of_nonneg_left C (by positivity)).trans_eq ?_
    field_simp [fn.ne']
  have T := (primeSimplex_tendsto K k n z hu hz hr).sub H
  rw [sub_zero] at T
  apply T.congr
  intro j
  have equ := ordered_card_decompose K (n j) (z j) (k+1)
  rw [ordered_count K] at equ
  unfold primeSimplex E
  rw [equ]
  field_simp [fn.ne',show (qK K:ℝ) ≠ 0 from (lt_trans zero_lt_one (base_ge K)).ne']; ring


omit [Fintype K] [CharP K 2] in
theorem sign_abs_le_one (s : Population) (F : K[X]) : |(signWeight s F).re| ≤ 1 := by
  have P (r : ℕ) : ((-1:ℂ)^r).re = (-1:ℝ)^r := by
    rw [←Complex.ofReal_one,←Complex.ofReal_neg,←Complex.ofReal_pow,Complex.ofReal_re]
  cases s
  · simp [signWeight]
  · by_cases hF : Squarefree F
    · simp [signWeight,muK,hF,P,abs_pow]
    · simp [signWeight,muK_of_not_squarefree hF]
  · by_cases h : F=0
    · simp [signWeight,lambdaK,h]
    · simp [signWeight,lambdaK,h,P,abs_pow]

def total (s : Population) (n z : ℕ) : ℝ :=
  ∑ F ∈ roughMonics (K:=K) n z, (signWeight s F).re

def repeatTotal (s : Population) (n z : ℕ) : ℝ :=
  ∑ F ∈ roughRepeated (K:=K) n z, (signWeight s F).re

omit [CharP K 2] in
private theorem repetition_majorant (s : Population) (n z : ℕ) :
    |repeatTotal K s n z| ≤ ((n:ℝ)+1)*(qK K:ℝ)^(n-z) := by
  unfold repeatTotal
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun F _ => sign_abs_le_one K s F)).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast repeated_count_le (K:=K) n z

omit [CharP K 2] in
private theorem empty_layer {n z r : ℕ} (hz : 0 < z)
    (hr : n/z < r) :
    squarefreeLayer (K:=K) n z r = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro F h
  have hn : F.natDegree=n := by
    have hh := (mem_filter.mp (mem_filter.mp h).1).1
    let := fintypeMonicDegK K n
    simp [monics,MonicDegK] at hh
    exact hh.2
  have H := Part53RoughRayProducts.normalized_factor_count F (mem_filter.mp (mem_filter.mp h).1).2
  rw [hn,(mem_filter.mp h).2.2] at H
  exact (not_le_of_gt hr) ((Nat.le_div_iff_mul_le hz).mpr H)

omit [CharP K 2] in
private theorem zero_layer {n z : ℕ} (hn : 0 < n) :
    squarefreeLayer (K:=K) n z 0 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro F hf
  have H := (mem_filter.mp (mem_filter.mp hf).1).1
  let := fintypeMonicDegK K n
  simp [monics,MonicDegK] at H
  have E := prod_normalizedFactors_monic H.1
  rw [Multiset.card_eq_zero.mp (mem_filter.mp hf).2.2,Multiset.prod_zero] at E
  have N : F.natDegree = 0 := by simp [←E]
  omega

omit [CharP K 2] in
theorem pooled_identity_bounded {n z R : ℕ} (hn : 0 < n) (hz : 0 < z)
    (hR : n/z ≤ R) (s : Population) :
    total K s n z =
      (∑ k ∈ range R, (rowSign s (k+1)).re *
        ((squarefreeLayer (K:=K) n z (k+1)).card:ℝ)) + repeatTotal K s n z := by
  have E := congrArg Complex.re (pooled_factor_partition (K:=K) (n:=n) hz s (fun _ => 1))
  simp only [Complex.add_re,Complex.re_sum,mul_one,one_mul,sum_const,nsmul_eq_mul,
    Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero] at E
  change total K s n z =
    (∑ r ∈ range (n/z+1), (rowSign s r).re *((squarefreeLayer (K:=K) n z r).card:ℝ)) +
      repeatTotal K s n z at E
  rw [E]
  congr 1
  rw [sum_subset (range_mono (Nat.succ_le_succ hR)),sum_range_succ',
    zero_layer K hn,card_empty,Nat.cast_zero,mul_zero,add_zero]
  intro r _ rh
  have hr : n/z < r := by simp only [mem_range,not_lt] at rh; omega
  rw [empty_layer K hz hr,card_empty,Nat.cast_zero,mul_zero]

/-- Genuine normalized rough, Möbius, and Liouville pooled limits, as
finite signed sums of the continuous Volterra kernels. -/
theorem actual_pooled_tendsto (R : ℕ) (s : Population) (n z : ℕ → ℕ) {u : ℝ}
    (hu : 1 < u) (hz : Tendsto z atTop atTop)
    (hr : Tendsto (fun j => (n j:ℝ)/(z j:ℝ)) atTop (𝓝 u))
    (hR : ∀ᶠ j in atTop, n j/z j ≤ R) :
    Tendsto (fun j => (n j:ℝ)*total K s (n j) (z j)/(qK K:ℝ)^(n j))
      atTop (𝓝 (∑ k ∈ range R, (rowSign s (k+1)).re * kernel k u)) := by
  let E (j : ℕ) : ℝ := (n j:ℝ)*repeatTotal K s (n j) (z j)/(qK K:ℝ)^(n j)
  have E0 : Tendsto E atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro a ha
    have H := Metric.tendsto_nhds.mp (repeatedScale_tendsto K n z hu hz hr) a ha
    filter_upwards [H] with j hj
    rw [Real.dist_eq,sub_zero] at hj ⊢
    dsimp [E]
    rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg (n j)),
      abs_of_nonneg (show (0:ℝ) ≤ (qK K:ℝ)^(n j) by positivity)]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (repetition_majorant K s (n j) (z j)) (by positivity))
      (by positivity)).trans_lt ((le_abs_self _).trans_lt ?_)
    convert hj using 2; ring
  have sums := tendsto_finsetSum (range R) (fun k _ =>
     (squarefree_layer_tendsto K k n z hu hz hr).const_mul (rowSign s (k+1)).re)
  have H := sums.add E0
  rw [add_zero] at H
  apply H.congr'
  filter_upwards [hR,tendsto_atTop.mp hz 1,hr.eventually (eventually_ge_nhds hu)] with j hJ hjz hjr
  have J : (0:ℝ)<z j := by exact_mod_cast hjz
  have N : 0 < n j := by
    have q := (le_div_iff₀ J).mp hjr
    exact_mod_cast (show (0:ℝ)<n j by linarith)
  rw [pooled_identity_bounded K N hjz hJ s,mul_add,add_div]
  congr 1
  rw [mul_sum,sum_div]
  apply sum_congr rfl
  intro k _
  ring


/-- Strict roughness P⁻ > n/u means the prime factor degree is at least
this integral cutoff, including when n/u happens to be an integer. -/
def strictCut (u : ℝ) (n : ℕ) : ℕ := ⌊(n:ℝ)/u⌋₊+1

theorem strictCut_tendsto {u : ℝ} (hu : 0 < u) :
    Tendsto (strictCut u) atTop atTop := by
  refine tendsto_atTop.mpr fun m => ?_
  have H := (tendsto_atTop.mp ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_div_const hu) (m:ℝ))
  filter_upwards [H] with n hn
  apply Nat.le_succ_of_le
  exact Nat.le_floor hn

theorem strictCut_ratio_tendsto {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ => (n:ℝ)/(strictCut u n:ℝ)) atTop (𝓝 u) := by
  have q (n : ℕ) : (0:ℝ)<strictCut u n := by
    exact_mod_cast (Nat.succ_pos ⌊(n:ℝ)/u⌋₊)
  have err (n : ℕ) : |(n:ℝ)/(strictCut u n:ℝ)-u| ≤ u/(strictCut u n:ℝ) := by
    have hp := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one ((n:ℝ)/u))
    have hm := (le_div_iff₀ hu).mp (Nat.floor_le (show 0≤(n:ℝ)/u by positivity))
    have hlt : (n:ℝ)/(strictCut u n:ℝ)<u := by
      apply (div_lt_iff₀ (q n)).mpr
      simpa [strictCut,mul_comm] using hp
    rw [abs_of_neg (sub_neg.mpr hlt),neg_sub,
      show u-(n:ℝ)/(strictCut u n:ℝ) = (u*(strictCut u n:ℝ)-n)/(strictCut u n:ℝ) by
        field_simp [(q n).ne'] ]
    apply div_le_div_of_nonneg_right _ (q n).le
    simp only [strictCut,Nat.cast_add,Nat.cast_one]
    linarith only [hm]
  have H : Tendsto (fun n : ℕ => u/(strictCut u n:ℝ)) atTop (𝓝 0) := by
    have Z := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (strictCut_tendsto hu)
    simpa only [div_eq_mul_inv,Function.comp_def,mul_zero] using
      (tendsto_inv_atTop_zero.comp Z).const_mul u
  apply Metric.tendsto_nhds.mpr
  intro a ha
  filter_upwards [Metric.tendsto_nhds.mp H a ha] with n hn
  rw [Real.dist_eq,sub_zero] at hn
  rw [Real.dist_eq]
  exact (err n).trans_lt ((le_abs_self _).trans_lt hn)

theorem strictCut_factor_cap {u : ℝ} (hu : 0 < u) (n : ℕ) :
    n/strictCut u n ≤ ⌈u⌉₊ := by
  have hpos : 0 < strictCut u n := Nat.succ_pos _
  have H : (n:ℝ) < (⌈u⌉₊:ℝ)*(strictCut u n:ℝ) := calc
    _ < u*(strictCut u n:ℝ) := by
      have h := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one ((n:ℝ)/u))
      simpa [strictCut,mul_comm] using h
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil u) (by positivity)
  have h : n ≤ ⌈u⌉₊*strictCut u n := by exact_mod_cast H.le
  exact Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self n (strictCut u n)).trans h) hpos

theorem strict_pooled_limit (s : Population) {u : ℝ} (hu : 1 < u) :
    Tendsto (fun n : ℕ => (n:ℝ)*total K s n (strictCut u n)/(qK K:ℝ)^n)
      atTop (𝓝 (∑ k ∈ range ⌈u⌉₊, (rowSign s (k+1)).re * kernel k u)) := by
  exact actual_pooled_tendsto K _ s id (strictCut u) hu
    (strictCut_tendsto (lt_trans zero_lt_one hu))
    (strictCut_ratio_tendsto (lt_trans zero_lt_one hu))
    (Eventually.of_forall (strictCut_factor_cap (lt_trans zero_lt_one hu)))


end
end SuperPolyChar2.Part53GeneralPooledLimit

#print axioms SuperPolyChar2.Part53GeneralPooledLimit.primeSimplex_tendsto

#print axioms SuperPolyChar2.Part53GeneralPooledLimit.squarefree_layer_tendsto

#print axioms SuperPolyChar2.Part53GeneralPooledLimit.actual_pooled_tendsto

#print axioms SuperPolyChar2.Part53GeneralPooledLimit.strict_pooled_limit

