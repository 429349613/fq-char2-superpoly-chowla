import SuperPolyChar2.Part41k3MovingExponential
import SuperPolyChar2.Part41p4LiouvilleCubes
import SuperPolyChar2.Part44a4LiouvilleWalsh
import SuperPolyChar2.Part41m2ConcreteWalsh
import SuperPolyChar2.Part47eArithmeticInputs

/-! # Uniform degree thresholds over all finite fields of characteristic two -/

namespace SuperPolyChar2.ExtensionThreshold

open Polynomial Filter Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2D Char2Chowla.Part30a
open SuperPolyChar2.Part41i SuperPolyChar2.Part41k SuperPolyChar2.Part41j
open scoped Classical Topology

universe u

/-- It suffices to absorb the prefactor at the smallest base. -/
theorem absorb_uniform {a δ C : ℝ} (ha : δ < a) (hC : 0 < C) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℝ, 2 ≤ q →
    C*(n:ℝ)^p*q^(-a*(n:ℝ)) ≤ q^(-δ*(n:ℝ)) := by
  filter_upwards [absorb_q_polynomial (q:=2) (by norm_num) ha hC p] with n hn q hq
  have bound : C*(n:ℝ)^p ≤ (2:ℝ)^(-δ*n - -a*n) := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2)]
    exact (le_div_iff₀ (by positivity)).mpr hn
  rw [← le_div_iff₀ (Real.rpow_pos_of_pos (by linarith only [hq]) _),
      ← Real.rpow_sub (by linarith only [hq] : 0 < q)]
  exact bound.trans (Real.rpow_le_rpow (by norm_num) hq
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr ha.le) (Nat.cast_nonneg (α:=ℝ) n)]))

private theorem supply (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Type u) [Field K] [Fintype K] [CharP K 2],
      2*k.choose 2+2 ≤ Iq K (radius k n) ∧ 2*k ≤ Iq K (marker k n) := by
  let A := 1000*(k+1)^2
  let G := 4*(k.choose 2+k+2)
  have hA : 0 < A := by unfold A; positivity
  filter_upwards [eventually_ge_atTop (G*A)] with n hn K _ _ _
  have hgw : G ≤ unitWidth k n := (Nat.le_div_iff_mul_le hA).mpr hn
  have hr : unitWidth k n ≤ radius k n := by unfold radius; omega
  have ht : unitWidth k n ≤ marker k n :=
    Nat.le_mul_of_pos_left _ (by positivity)
  unfold G at hgw
  exact ⟨Iq_le_from_degree _ _ (by omega) (by omega),
    Iq_le_from_degree _ _ (by omega) (by omega)⟩

/-- The field is quantified after the cutoff, including for moving tuples. -/
theorem uniform_mobius_walsh (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Type u) [Field K] [Fintype K] [CharP K 2],
      WalshEstimate K k n ((qK K:ℝ)^(-(interior k/2)*n)) := by
  have hp := absorb_uniform (show interior k/2 < interior k by linarith [interior_pos k])
    (show 0 < (4:ℝ)^k*((2+(2:ℝ)^(3*bins k))+15*k+2) by positivity) (2*k+1)
  filter_upwards [general_schedule (K:=ZMod 2) k, supply.{u} k, hp, eventually_ge_atTop 1]
    with n g hs H hn K _ _ _ h hi hd γ
  obtain ⟨ha,hm⟩ := hs K
  have G : Schedule K k n (radius k n) (marker k n) (unitWidth k n)
      ((n+radius k n)/2) (n-(n+radius k n)/2) (unitWidth k n) (interior k) :=
    ⟨g.odd,g.split,g.radius_pos,g.radius_short,g.radius_degree,g.squarefull_short,
      g.conductor,g.crt,g.target,g.rank,g.rank_target,ha,hm,g.variance_rate,
      g.squarefull_rate,g.cubic_rate,g.rank_rate⟩
  exact (finite_schedule_bound G hn hk (interior_pos k) h hi hd γ).trans
    (H _ (by exact_mod_cast two_le_qK (K:=K)))

/-- A common cutoff for the untwisted Möbius correlations. -/
theorem uniform_mobius_chowla (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Type u) [Field K] [Fintype K] [CharP K 2],
      ∀ h : Fin k → K[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
      |fullSpaceCorrK K h n| ≤ (qK K:ℝ)^(-(interior k/2)*n) := by
  filter_upwards [uniform_mobius_walsh.{u} k hk] with n H K _ _ _ h hi hd
  simpa only [walsh_zero_eq_corr] using H K h hi hd 0

open SuperPolyChar2.Part41n SuperPolyChar2.Part41n6

section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

-- We need the polynomial majorant before the fixed-field absorption in Part41n6.
private theorem inv_axis_sqrt {k r : ℕ} (hr : 1 ≤ r) (ha : 2*k.choose 2+2 ≤ Iq K r) :
    1/Real.sqrt ((Iq K r-k.choose 2:ℕ):ℝ) ≤ (2*r)/Real.sqrt ((qK K:ℝ)^r) := by
  let N := Iq K r-k.choose 2
  have hc : Iq K r ≤ 2*N := by dsimp [N];omega
  have hq : (qK K:ℝ)^r ≤ 4*(r:ℝ)*(N:ℝ) := by
    exact_mod_cast (calc qK K^r ≤ 2*(r*Iq K r) := Iq_lower_bound hr
      _ ≤ 2*(r*(2*N)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left r hc)
      _ = _ := by ring)
  have hN : 0<(N:ℝ) := by exact_mod_cast (show 0<N by dsimp [N];omega)
  have hq₀ : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  change 1/Real.sqrt (N:ℝ) ≤ _
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hN) (Real.sqrt_pos.mpr (pow_pos hq₀ r)), one_mul]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow, Real.sq_sqrt hN.le]
  nlinarith only [hq, mul_le_mul_of_nonneg_right (show 4*(r:ℝ) ≤ (2*(r:ℝ))^2 by
    nlinarith only [hr',mul_nonneg (sub_nonneg.mpr hr') (Nat.cast_nonneg (α:=ℝ) r)]) hN.le]

private theorem error_polynomial {k n r d B w T : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hrn : r ≤ n) (hdn : d ≤ n) (hBn : B ≤ n) (hw : w ≤ r) (hDB : w ≤ d-B) (hT : w ≤ T)
    (hax : 2*k.choose 2+2 ≤ Iq K r)
    (hs : 2*rate k*(n:ℝ)*((8^(k+1):ℕ):ℝ) ≤ w) :
    finiteError K k n r d B w w T ≤
      (4^k*((2+(2:ℝ)^(3*(k+1)))+25*k+6*k^2+2)) *(n:ℝ)^(2*k+1)*(qK K:ℝ)^(-rate k*n) := by
  let q := (qK K:ℝ)
  let W := q^(-rate k*n)
  let C := 2+(2:ℝ)^(3*(k+1))
  have hq : 1<q := by dsimp [q];exact_mod_cast two_le_qK (K:=K)
  have hq' : 0<q := zero_lt_one.trans hq
  have hW : 0 ≤ W := (Real.rpow_pos_of_pos hq' _).le
  have hV : 1 ≤ ((8^(k+1):ℕ):ℝ) := by exact_mod_cast Nat.one_le_pow (k+1) 8 (by decide)
  have hρ : 0 ≤ rate k*(n:ℝ) := mul_nonneg (rate_pos k).le (Nat.cast_nonneg _)
  have hs' : 2*rate k*(n:ℝ) ≤ w :=
    (le_mul_of_one_le_right (by linarith only [hρ] : 0 ≤ 2*rate k*(n:ℝ)) hV).trans hs
  have hsT : 2*rate k*(n:ℝ)*((8^(k+1):ℕ):ℝ) ≤ T := hs.trans (by exact_mod_cast hT)
  have hsJ : rate k*(n:ℝ)*((8^(k+1):ℕ):ℝ) ≤ w := by
    nlinarith only [hs,mul_nonneg hρ (zero_le_one.trans hV)]
  have hloc : dilatedRate K k T w ≤ C*W := by
    simpa only [dilatedRate,C,W,q,one_div] using
      SuperPolyChar2.Part41m.local_rate hq (k+1) n T w hsT hsJ
  have hw' : q^(-(w:ℝ)/2) ≤ W :=
    Real.rpow_le_rpow_of_exponent_le hq.le (by linarith only [hs'])
  have hd' : q^(-((d-B:ℕ):ℝ)/2) ≤ W :=
    Real.rpow_le_rpow_of_exponent_le hq.le (by linarith only [hs',show (w:ℝ) ≤ ((d-B:ℕ):ℝ) by exact_mod_cast hDB])
  have hJ : (q^w)⁻¹ ≤ W := by
    rw [←one_div,inv_nat_pow q hq']
    exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith only [hs',hρ])
  have hr' : 1 / Real.sqrt (q^r) ≤ W := by
    rw [inv_sqrt_nat_pow q hq']
    exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith only [hs',show (w:ℝ) ≤ r by exact_mod_cast hw])
  have hdiag : 1 / Real.sqrt ((Iq K r-k.choose 2:ℕ):ℝ) ≤ 2*n*W := by
    refine (inv_axis_sqrt hr hax).trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul (by exact_mod_cast Nat.mul_le_mul_left 2 hrn) hr' (by positivity) (by positivity)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hB' : (B:ℝ) ≤ n := by exact_mod_cast hBn
  have htr : ((r+n+4*B:ℕ):ℝ) ≤ 6*n := by exact_mod_cast (by omega : r+n+4*B ≤ 6*n)
  have hdB : ((d+B:ℕ):ℝ) ≤ 2*n := by exact_mod_cast (by omega : d+B ≤ 2*n)
  have hsq : 12*q^(-(w:ℝ)/2)+12*(B:ℝ)*q^(-((d-B:ℕ):ℝ)/2)+(q^w)⁻¹ ≤ 25*n*W := by
    have h₁ := mul_le_mul (by nlinarith only [hn'] : (12:ℝ) ≤ 12*n) hw' (by positivity) (by positivity)
    have h₂ := mul_le_mul (by linarith only [hB'] : 12*(B:ℝ) ≤ 12*n) hd' (by positivity) (by positivity)
    nlinarith only [h₁,h₂,hJ,mul_le_mul_of_nonneg_right hn' hW]
  have hcoll : (k:ℝ)^2*((r+n+4*B:ℕ):ℝ)*(q^w)⁻¹ ≤ (k:ℝ)^2*(6*n)*W :=
    mul_le_mul (mul_le_mul_of_nonneg_left htr (sq_nonneg _)) hJ (by positivity) (by positivity)
  have hinner : dilatedRate K k T w +
      (k:ℝ)*(12*q^(-(w:ℝ)/2)+12*(B:ℝ)*q^(-((d-B:ℕ):ℝ)/2)+(q^w)⁻¹) +
      (k:ℝ)^2*((r+n+4*B:ℕ):ℝ)*(q^w)⁻¹ + 1/Real.sqrt ((Iq K r-k.choose 2:ℕ):ℝ) ≤
      (C+25*k+6*k^2+2)*n*W := by
    have hC : 0 ≤ C := by dsimp [C];positivity
    nlinarith only [hloc,mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α:=ℝ) k),hcoll,hdiag,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn' hC) hW]
  have hp : ((d+B:ℕ):ℝ)^k*(2*(n:ℝ))^k ≤ (2*(n:ℝ))^k*(2*(n:ℝ))^k :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdB _) (by positivity)
  unfold finiteError
  refine (mul_le_mul_of_nonneg_left hinner (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right hp (show 0 ≤ (C+25*k+6*k^2+2)*n*W by dsimp [C];positivity)).trans_eq ?_
  change ((2*(n:ℝ))^k*(2*(n:ℝ))^k)*((C+25*k+6*k^2+2)*n*W) = (4^k*(C+25*k+6*k^2+2))*(n:ℝ)^(2*k+1)*W
  rw [mul_pow,pow_succ (n:ℝ) (2*k),Nat.mul_comm 2 k,pow_mul]
  rw [show (4:ℝ)^k=(2:ℝ)^k*2^k by rw [←mul_pow]; norm_num]
  ring


end

attribute [local instance] fintypeDegreeLTK

/-- Square slopes with distinct rational intercepts, with a common degree cutoff. -/
theorem uniform_dilated_walsh (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Type u) [Field K] [Fintype K] [CharP K 2],
    ∀ c z : Fin k → K[X], ∀ γ : K[X] →+ ZMod 2, (∀ i,(c i).Monic) →
      (∀ i,(c i).natDegree ≤ unitWidth k n) →
      (∀ i,(z i).natDegree < n+2*(c i).natDegree) →
      (∀ i j,i≠j → Part37f.rowCore c z i j≠0) →
      |Part39a.wAvg (dilWalsh c z n γ)| ≤ (qK K:ℝ)^(-(rate k/2)*(n:ℝ)) := by
  let C := 4^k*((2+(2:ℝ)^(3*(k+1)))+25*k+6*k^2+2)
  have hAbs := absorb_uniform (show rate k/2 < rate k by linarith [rate_pos k])
    (show 0<C by unfold C; positivity) (2*k+1)
  filter_upwards [hAbs, dilated_schedule_eventually (K:=ZMod 2) k,
      supply.{u} k, eventually_ge_atTop (1000*(k+1)^2)]
    with n hn hg hs hlarge K _ _ _ c z γ hc hB hz hcore
  let i₀ : Fin k := ⟨0,hk⟩
  have G := hg (unitWidth k n) le_rfl i₀
  have ha := (hs K).1
  have hdn : oddDegree k n ≤ n := by have := G.split;omega
  have hwr : 2*unitWidth k n ≤ radius k n := by unfold radius; omega
  have hdb : unitWidth k n ≤ oddDegree k n-unitWidth k n := by have := G.radius_degree; omega
  have ht : unitWidth k n ≤ tupleDegree k n i₀ := by have := G.twice_radius i₀;omega
  have hrate : 2*rate k*(n:ℝ)*((8^(k+1):ℕ):ℝ) ≤ unitWidth k n := by
    unfold rate
    have hh' : (n:ℝ) ≤ ((2000*(k+1)^2:ℕ):ℝ)*(unitWidth k n:ℝ) := by
      exact_mod_cast width_linear k n hlarge
    field_simp
    exact hh'
  exact (dilated_full_finite_walsh G.toDilatedSchedule c z γ hc hB hz hcore (by omega)).trans
    ((error_polynomial G.input_pos G.radius_pos (G.radius_degree.trans hdn) hdn (by omega)
      (by omega) hdb ht ha hrate).trans (hn _ (by exact_mod_cast two_le_qK (K:=K))))

open SuperPolyChar2.Part32a SuperPolyChar2.Part32d SuperPolyChar2.Part34 SuperPolyChar2.Part37
open SuperPolyChar2.Part37f SuperPolyChar2.Part39a SuperPolyChar2.Part39j
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part36b2b
attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- A short truncation permits counting tuples directly, without a field-dependent
divisor-moment constant. -/
private theorem head_transfer {n J k : ℕ} (hk : 1 ≤ k) (hn : 4 ≤ n) (hfit : 2*(k*J) ≤ n)
    (h : Fin k → K[X]) (hd : ∀ i, (h i).natDegree < n)
    (hclasses : ∀ d ∈ Fintype.piFinset (fun _ : Fin k => monicDegLeFinsetK K J),
      |affineHeadClass (fun _ => 1) h d n| ≤ ((qK K:ℝ)^(2*(k*J)))⁻¹) :
    |liouvilleFullSpaceCorrK K h n| ≤ (2^k+8*(k:ℝ))*((qK K:ℝ)^J)⁻¹ := by
  let q : ℝ := qK K
  have hq : 1 ≤ q := by dsimp [q]; exact_mod_cast (Fintype.card_pos (α:=K))
  have hq0 := zero_lt_one.trans_le hq
  let S := Fintype.piFinset (fun _ : Fin k => monicDegLeFinsetK K J)
  have hsize : (S.card:ℝ) ≤ (2*q^J)^k := by
    simp only [S,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (Part47e.small_moduli_count (K:=K) J) _
  let X := ∑ F : MonicDegK K n, ((∏ i, lambdaK (F.1+h i):ℤ):ℝ)
  let Y := ∑ F : MonicDegK K n, ((∏ i, lambdaHeadK K J (F.1+h i):ℤ):ℝ)
  have htr := lambda_product_mean_truncation_le (B:=0) (J:=J) hn (by omega)
    (fun _ => 1) h (fun _ => monic_one) (fun _ => by simp)
    (fun _ => isCoprime_one_left) (fun i => by have := hd i; omega)
  simp only [one_mul,Nat.add_zero] at htr
  have hjk : J ≤ k*J := Nat.le_mul_of_pos_left J hk
  have hp : q^((((n+1)/2:ℕ)):ℝ)/q^n ≤ (q^J)⁻¹ := by
    rw [Real.rpow_natCast,←one_div,div_le_div_iff₀ (pow_pos hq0 _) (pow_pos hq0 _),one_mul,←pow_add]
    exact pow_le_pow_right₀ hq (by omega)
  have htail : |X-Y|/q^n ≤ 8*k*(q^J)⁻¹ := by
    refine htr.trans ?_
    rw [mul_div_assoc]
    nlinarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) k)]
  have he := affine_head_mean_eq (fun _ => 1) h (fun _ => isCoprime_one_left) hfit
  simp only [one_mul,Int.cast_sum,one_div_mul_eq_div] at he
  have hhead : |Y|/q^n ≤ 2^k*(q^J)⁻¹ := by
    rw [←abs_of_pos (pow_pos hq0 n),←abs_div]
    change |Y/q^n| ≤ _
    rw [show Y/q^n = _ from he]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _d ∈ S, (q^(2*(k*J)))⁻¹ := by
        apply Finset.sum_le_sum
        intro d hd'
        rw [abs_div,abs_of_pos (pow_pos hq0 _)]
        exact (div_le_self (abs_nonneg _) (one_le_pow₀ hq)).trans (hclasses d hd')
      _ = (S.card:ℝ)*(q^(2*(k*J)))⁻¹ := by simp
      _ ≤ (2*q^J)^k*(q^(2*(k*J)))⁻¹ := mul_le_mul_of_nonneg_right hsize (by positivity)
      _ = 2^k*(q^(k*J))⁻¹ := by
        rw [mul_pow,←pow_mul, Nat.mul_comm J k, Nat.mul_comm 2 (k*J), pow_mul q (k*J) 2]
        field_simp
      _ ≤ 2^k*(q^J)⁻¹ := mul_le_mul_of_nonneg_left
        (by simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hq hjk))
        (by positivity)
  have hsub : |X| ≤ |Y|+|X-Y| := by simpa using abs_add_le Y (X-Y)
  have hx : liouvilleFullSpaceCorrK K h n = X/q^n := by
    simp only [liouvilleFullSpaceCorrK,X,q,Int.cast_sum,one_div_mul_eq_div,
      show lamK (K:=K) = lambdaK (K:=K) by rfl]
  rw [hx, abs_div,abs_of_pos (pow_pos hq0 _),add_mul]
  exact (div_le_div_of_nonneg_right hsub (by positivity : 0 ≤ q^n)).trans
    (by rw [add_div]; exact add_le_add hhead htail)

def cutoffDenom (k : ℕ) := 64*(1000*(k+1)^2)*8^(k+1)*k
noncomputable def chowlaRate (k : ℕ) : ℝ := 1/(4*(cutoffDenom k:ℝ))

theorem chowlaRate_pos (k : ℕ) (hk : 1 ≤ k) : 0 < chowlaRate k := by
  unfold chowlaRate cutoffDenom
  positivity

/-- A direct count of square-divisor tuples yields a simultaneous cutoff for
true Liouville correlations over arbitrary finite fields of characteristic two. -/
theorem uniform_liouville_chowla (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Type u) [Field K] [Fintype K] [CharP K 2],
    ∀ h : Fin k → K[X], Function.Injective h → (∀ i, (h i).natDegree<n) →
      |liouvilleFullSpaceCorrK K h n| ≤ (qK K:ℝ)^(-(chowlaRate k)*n) := by
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.mp (uniform_dilated_walsh.{u} k hk)
  let D := 1000*(k+1)^2
  let W := 8^(k+1)
  let N := cutoffDenom k
  have hD : 1≤D := by change 0<D; unfold D; positivity
  have hW : 1≤W := Nat.one_le_pow (k+1) 8 (by decide)
  have hN : 0<N := by unfold N cutoffDenom; positivity
  let κ : ℝ := 1/(2*(N:ℝ))
  have hc : chowlaRate k < κ := by
    change 1/(4*(N:ℝ)) < 1/(2*(N:ℝ))
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith [show 0 < (N:ℝ) by positivity])
  have hp := absorb_uniform hc (show 0<(2:ℝ)^k+8*k by positivity) 0
  filter_upwards [eventually_ge_atTop (max (max (2*N) (2*s₀+1)) 4),hp] with n hn H K _ _ _ h hi hd
  have h4 : 4 ≤ n := (le_max_right ..).trans hn
  have hnN : 2*N ≤ n := (le_max_left ..).trans ((le_max_left ..).trans hn)
  have hns : 2*s₀+1 ≤ n := (le_max_right ..).trans ((le_max_left ..).trans hn)
  let J := n/N
  have hJ : 1 ≤ J := (Nat.le_div_iff_mul_le hN).mpr (by simp;omega)
  have hcap : 64*D*W*(k*J) ≤ n := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_div_le n N
  have hcap' : 8*D*(k*J) ≤ n :=
    (Nat.mul_le_mul_right _ (by nlinarith only [Nat.mul_le_mul_left D hW] : 8*D ≤ 64*D*W)).trans hcap
  have hfit : (D+2)*(k*J) ≤ n := (Nat.mul_le_mul_right _ (by omega : D+2 ≤ 8*D)).trans hcap'
  have hquarter : 4*(k*J) ≤ n := (Nat.mul_le_mul_right _ (by omega : 4≤8*D)).trans hcap'
  have hcut : κ*(n:ℝ) ≤ J := by
    have h1 := Nat.lt_mul_div_succ n hN
    have h2 : n ≤ 2*N*J := by
      calc n ≤ N*(J+1) := h1.le
           _ ≤ N*(2*J) := Nat.mul_le_mul_left N (by omega)
           _ = _ := by ring
    have h2r : (n:ℝ) ≤ (2*(N:ℝ))*(J:ℝ) := by exact_mod_cast h2
    dsimp only [κ]; rw [one_div_mul_eq_div,div_le_iff₀ (by positivity)]
    linarith

  have hq : 2 ≤ (qK K:ℝ) := by exact_mod_cast two_le_qK (K:=K)
  have hq0 : 0 < (qK K:ℝ) := by linarith only [hq]
  have hEnd := H _ hq
  rw [pow_zero,mul_one] at hEnd
  have hJpow : ((qK K:ℝ)^J)⁻¹ ≤ (qK K:ℝ)^(-κ*n) := by
    rw [←one_div, inv_nat_pow _ hq0]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hq]) (by linarith only [hcut])
  refine le_trans (head_transfer (J:=J) hk h4 (by omega) h hd ?_)
    ((mul_le_mul_of_nonneg_left hJpow (by positivity)).trans hEnd)
  intro d hmem
  have hm i := Part36b1b.mem_monicDegLeFinsetK.mp (Fintype.mem_piFinset.mp hmem i)
  let L := tupleLcmK d
  have hL : L.natDegree ≤ k*J :=
    (natDegree_lcmModK_le_sum (fun i => (hm i).1)).trans ((Finset.sum_le_sum
      (fun i _ => (hm i).2)).trans_eq (by simp))
  have hhalf : 2*L.natDegree<n := by omega
  unfold affineHeadClass
  split_ifs with sol
  · let r := sol.choose
    have hsol (i) : (d i)^2 ∣ r+h i := by simpa [r] using sol.choose_spec i
    let c i := L /ₘ d i
    let z i := (r %ₘ L^2+h i) /ₘ (d i)^2
    let s := n-2*L.natDegree
    obtain ⟨hcs,hdet⟩ := square_head_rows hi hd (fun i => (hm i).1) hsol hhalf
    have hw : L.natDegree ≤ Part41i.unitWidth k s := by
      apply (Nat.le_div_iff_mul_le hD).mpr
      have hbound := Nat.mul_le_mul_left D hL
      rw [Nat.add_mul] at hfit
      dsimp [s]; rw [Nat.mul_comm L.natDegree]; omega
    have nle : n ≤ 2*s := by dsimp [s];omega

    have hh := hs₀ s (by omega) K c z 0 (fun i => (hcs i).1)
      (fun i => ((hcs i).2.1).trans hw) (fun i => (hcs i).2.2) hdet
    simp only [dilWalsh_zero] at hh
    change |affineMuCorrK (fun i => 1*(c i)^2) (fun i => (1*(r %ₘ L^2)+h i) /ₘ (d i)^2) s| ≤ _
    simp only [one_mul]
    rw [show affineMuCorrK (fun i => (c i)^2) z s = dilatedCorrK c z s by rfl]
    rw [dilatedCorrK_eq_avg_degLT]
    apply hh.trans
    rw [←one_div, inv_nat_pow _ hq0]
    have hb : 16*D*W*(k*J) ≤ s := by nlinarith only [hcap,nle]
    have hb' : 16*(D:ℝ)*W*((k*J:ℕ):ℝ) ≤ s := by exact_mod_cast hb
    have hr : ((2*(k*J):ℕ):ℝ) ≤ rate k/2*(s:ℝ) := by
      have hdbl : (2000*(k+1)^2:ℕ) = 2*D := by unfold D; ring
      unfold rate
      rw [hdbl]
      change _ ≤ 1/(2*((2*D:ℕ):ℝ)*(W:ℝ))/2*s
      push_cast at hb' ⊢
      field_simp
      linarith only [hb']
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hq]) (by linarith only [hr])
  · rw [abs_zero]; positivity

open Char2Chowla.Part25b1 Char2Chowla.Part25d1 SuperPolyChar2.Part35 SuperPolyChar2.Part41p

noncomputable def walshRate (k : ℕ) : ℝ := min 1 (chowlaRate (k*2^2))/8

theorem walshRate_pos (k : ℕ) (hk : 1 ≤ k) : 0 < walshRate k :=
  div_pos (lt_min zero_lt_one (chowlaRate_pos _ (Nat.mul_pos hk (by decide)))) (by norm_num)

/-- The fourth moment of the Walsh spectrum only uses the untwisted result
at order four times the original order. -/
theorem uniform_liouville_walsh (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Type u) [Field K] [Fintype K] [CharP K 2],
    ∀ h : Fin k → K[X], Function.Injective h → (∀ i, (h i).natDegree<n) →
    ∀ χ : degreeLT K n →+ ZMod 2,
      |walshHat (prodLiouvilleOnVnK h n) χ| ≤ (qK K:ℝ)^(-(walshRate k)*n) := by
  let a := min 1 (chowlaRate (k*2^2))
  have hk4 : 1 ≤ k*2^2 := Nat.mul_pos hk (by decide)
  have ha : 0 < a := lt_min zero_lt_one (chowlaRate_pos _ hk4)
  have hp := absorb_uniform (show a/2<a by linarith) (show 0<((k*k*2^2:ℕ):ℝ)+1 by positivity) 0
  filter_upwards [uniform_liouville_chowla.{u} _ hk4,hp,eventually_ge_atTop 1]
    with n H hp' hn K _ _ _ h hi hd χ
  let f := prodLiouvilleOnVnK h n
  have h4 : |walshHat f χ|^4 ≤ gowersNormPow 2 f := by
    rw [gowers_u2_eq_sum_walshHat_pow_four (degreeLT_add_self_K n)]
    rw [show |walshHat f χ|^4 = walshHat f χ^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]]
    exact Finset.single_le_sum (fun j _ => by positivity : ∀ j ∈ (univ : Finset (degreeLT K n →+ ZMod 2)),0≤walshHat f j^4) (mem_univ χ)

  let q : ℝ := qK K
  have hq : 2 ≤ q := by unfold q; exact_mod_cast two_le_qK (K:=K)
  have hq1 : 1 ≤ q := by linarith only [hq]
  have hq0 := zero_lt_one.trans_le hq1
  have hc := liouville_gowers_power_le (s:=2) hn h hi hd
    (Real.rpow_nonneg hq0.le _) (H K)
  have he := hp' q hq
  rw [pow_zero,mul_one,add_mul,one_mul] at he
  have hv : gowersNormPow 2 f ≤ q^(-(a/2)*n) := by
    refine hc.trans ((add_le_add ?_ ?_).trans he)
    · rw [div_eq_mul_one_div,inv_nat_pow q hq0]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1
        (by nlinarith only [mul_le_mul_of_nonneg_right (show a≤1 from min_le_left ..) (Nat.cast_nonneg (α:=ℝ) n)])) (by positivity)
    · exact Real.rpow_le_rpow_of_exponent_le hq1 (mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_right ..)) (by positivity))
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (Real.rpow_nonneg hq0.le _)
  apply (h4.trans hv).trans_eq
  change q ^ (-(a/2)*n) = (q ^ (-(a/8)*n))^4
  rw [← Real.rpow_natCast _ 4,←Real.rpow_mul hq0.le]
  congr 1
  push_cast
  ring

/-- A bounded shift of the exponent costs no fixed proportion of the saving. -/
theorem absorb_uniform_offset {a δ C : ℝ} (ha : δ < a) (hC : 0 < C) (B : ℝ) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℝ, 2 ≤ q →
      C*q^B*(n:ℝ)^p*q^(-a*(n:ℝ)) ≤ q^(-δ*(n:ℝ)) := by
  obtain ⟨b,hl,hr⟩ := exists_between ha
  have hbound := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (B/(b-δ)))
  filter_upwards [absorb_uniform hr hC p,hbound] with n hn hN q hq
  have hq0 : 0<q := by linarith only [hq]
  have hb := (div_le_iff₀ (sub_pos.mpr hl)).mp
    (show B/(b-δ) ≤ (n:ℝ) from hN)
  calc
    _ = q^B*(C*(n:ℝ)^p*q^(-a*(n:ℝ))) := by ring
    _ ≤ q^B*q^(-b*(n:ℝ)) :=
      mul_le_mul_of_nonneg_left (hn q hq) (Real.rpow_nonneg hq0.le _)
    _ ≤ _ := by
      rw [← Real.rpow_add hq0]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hq]) (by linarith only [hb])

/-- All four rounded rates have thresholds independent of the field. -/
theorem uniform_mobius_explicit (i : Fin 4) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Type u) [Field K] [Fintype K] [CharP K 2],
      WalshEstimate K ((i:ℕ)+1) n ((qK K:ℝ)^(-Part41m.rate i*n)) := by
  let k := (i:ℕ)+1
  have hp := absorb_uniform (Part41m.rate_lt_innerRate i)
    (show 0 < (4:ℝ)^k*((2+(2:ℝ)^(3*bins k))+15*k+2) by positivity) (2*k+1)
  filter_upwards [hp,eventually_ge_atTop 1000000000000] with n H hn K _ _ _ h hi hd γ
  have G := Part41m.rounded_schedule (K:=K) i hn
  exact (finite_schedule_bound G (by omega) (by omega)
    ((Part41m.rate_pos i).trans (Part41m.rate_lt_innerRate i)) h hi hd γ).trans
    (H _ (by exact_mod_cast two_le_qK (K:=K)))

/-- The strict interiors of the optimized one- and two-point intervals. -/
theorem uniform_mobius_optimized {k : ℕ} (hk : k=1 ∨ k=2)
    {δ : ℝ} (hδ : δ < 1/(Part44a.divisor k:ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Type u) [Field K] [Fintype K] [CharP K 2],
      WalshEstimate K k n ((qK K:ℝ)^(-δ*n)) := by
  have hp := absorb_uniform_offset hδ
    (show 0 < (4:ℝ)^k*((2+(2:ℝ)^(3*bins k))+15*k+2) by positivity) 2 (2*k+1)
  filter_upwards [hp,eventually_ge_atTop 200000] with n H hn K _ _ _ h hi hd γ
  have he := H _ (show 2 ≤ (qK K:ℝ) by exact_mod_cast two_le_qK (K:=K))
  rw [Real.rpow_two] at he
  exact (Part44a.walsh_at_schedule_limit (K:=K) hk hn h hi hd γ).trans he

/-- Transfer the optimized one-point rate through the entire square-divisor sum.
The short residual degrees cost a fixed power of q, removed by the strict margin. -/
theorem uniform_liouville_optimized {δ : ℝ} (hδ : 0 < δ) (hs : δ < 1/74) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Type u) [Field K] [Fintype K] [CharP K 2],
      ∀ χ : K[X] →+ ZMod 2, |liouvilleWalshCorrK K n χ| ≤ (qK K:ℝ)^(-δ*n) := by
  obtain ⟨b,hl,hr⟩ := exists_between hs
  have hb : b < 1/2 := by linarith only [hr]
  have hb0 := hδ.trans hl
  obtain ⟨N,hN⟩ := eventually_atTop.mp (uniform_mobius_optimized.{u} (k:=1)
    (δ:=b) (Or.inl rfl) (by norm_num [Part44a.divisor,bins]; exact hr))
  let B := b*((N+1:ℕ):ℝ)
  have ht : 0 < 1-(2:ℝ)^(2*b-1) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hb]))
  have hp := absorb_uniform_offset hl (one_div_pos.mpr ht) B 0
  filter_upwards [hp] with n H K _ _ _ χ
  let q := (qK K:ℝ)
  have hq2 : 2 ≤ q := by unfold q; exact_mod_cast two_le_qK (K:=K)
  have hq : 1<q := by linarith only [hq2]
  have hq0 := zero_lt_one.trans hq
  have hC : 1 ≤ q^B := Real.one_le_rpow hq.le (by unfold B; positivity)
  have hM (m : ℕ) (η : K[X]→+ZMod 2) : |singleMuWalshCorrK K m η| ≤ q^B*q^(-b*m) := by
    by_cases hbig : N+1 ≤ m
    · have w := hN m (by omega) K (fun _ : Fin 1 => (0:K[X]))
        (fun _ _ _ => Subsingleton.elim _ _) (fun _ => by simp; omega) η
      rw [singleMu_eq]
      exact w.trans (le_mul_of_one_le_left (Real.rpow_nonneg hq0.le _) hC)
    · apply (abs_singleMuWalshCorrK_le_one η m).trans
      rw [←Real.rpow_add hq0]
      have hm : (m:ℝ)≤((N+1:ℕ):ℝ) := by exact_mod_cast (by omega : m≤N+1)
      apply Real.one_le_rpow hq.le
      unfold B
      linarith only [mul_le_mul_of_nonneg_left hm hb0.le]
  have hden : 1-(2:ℝ)^(2*b-1) ≤ 1-q^(2*b-1) :=
    sub_le_sub_left (Real.rpow_le_rpow_of_nonpos (by norm_num) hq2 (by linarith only [hb])) _
  have he := H q hq2
  rw [pow_zero,mul_one,one_div_mul_eq_div] at he
  exact (Part44a.liouville_from_walsh_profile hb (zero_le_one.trans hC) hM n χ).trans
    ((mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (zero_le_one.trans hC) ht hden) (Real.rpow_nonneg hq0.le _)).trans he)

end SuperPolyChar2.ExtensionThreshold
