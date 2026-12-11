import SuperPolyChar2.Part46iSmallPrimeSieve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Rough-polynomial transfer from uniform Type I cancellation -/

namespace SuperPolyChar2.Part51RoughTransfer

open Finset Filter Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part46i
open scoped Classical Topology
attribute [local instance] fintypeMonicDegK

variable (K : Type*) [Field K] [Fintype K] [CharP K 2]

noncomputable def invNorm (D : K[X]) : ℝ := ((qK K : ℝ)^D.natDegree)⁻¹

noncomputable def roughSum (z n : ℕ) (f : K[X] → ℝ) : ℝ :=
  ∑ F : MonicDegK K n, if Part46a.Rough z F.1 then f F.1 else 0

noncomputable def progressionSum (n : ℕ) (D : K[X]) (f : K[X] → ℝ) : ℝ :=
  ∑ F : MonicDegK K n, if D ∣ F.1 then f F.1 else 0

omit [CharP K 2] in
theorem retained_weight_le_exp (z k : ℕ) :
    (∑ U ∈ supports K z k, invNorm K (∏ p ∈ U,p)) ≤ Real.exp (primeMass K z) := by
  classical
  let w := invNorm K
  have he (U) (hu : U ∈ supports K z k) :
      invNorm K (∏ p ∈ U,p) = ∏ p ∈ U, w p := by
    have hm p (hp : p ∈ U) :=
      (mem_smoothPrimesK_iff.mp ((mem_powerset.mp (mem_filter.mp hu).1) hp)).1
    unfold invNorm
    simp only [w,invNorm, natDegree_prod_of_monic U (fun p => p) hm,
      Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  calc
    _ = ∑ U ∈ supports K z k, ∏ p ∈ U,w p := sum_congr rfl he
    _ ≤ ∑ U ∈ (sievePrimes K z).powerset, ∏ p ∈ U,w p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun U _ _ => by
        apply prod_nonneg
        intro i _
        dsimp [w,invNorm]
        positivity)
    _ = ∏ p ∈ sievePrimes K z, (1+w p) := by
      simpa [add_comm] using (Finset.prod_one_add (f := w) (sievePrimes K z)).symm
    _ ≤ Real.exp (primeMass K z) := by
      rw [primeMass, Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun i _ => by dsimp [w,invNorm]; positivity)
        (fun i _ => by simpa [w,invNorm,add_comm] using Real.add_one_le_exp (invNorm K i))

omit [CharP K 2] in
/-- Upper bound normalized by the whole layer, not by the rough population.
The only cancellation hypothesis is the uniform Type I estimate on the moduli
actually used by the finite signed sieve. -/
theorem roughSum_le_of_typeI (z k n : ℕ) (f : K[X] → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hf : ∀ F : MonicDegK K n, |f F.1| ≤ 1)
    (hI : ∀ D : K[X], D.Monic → D.natDegree ≤ (k-1)*(z-1) →
      |progressionSum K n D f| ≤ (qK K:ℝ)^n * invNorm K D * ε) :
    |roughSum K z n f| ≤ (qK K:ℝ)^n *
      (Real.exp (primeMass K z) * ε + (primeMass K z)^k/k.factorial) := by
  classical
  let S := supports K z k
  let Q := (qK K:ℝ)^n
  let A := ∑ F : MonicDegK K n, f F.1 * roughWeight K z k F.1
  have hA : A = ∑ U ∈ S, (-1:ℝ)^U.card * progressionSum K n (∏ p ∈ U,p) f := by
    unfold A
    simp_rw [rough_weight_eq_moduli, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro U _
    unfold progressionSum
    rw [mul_sum]
    apply sum_congr rfl
    intro F _
    split_ifs <;> simp [mul_comm]
  have hAb : |A| ≤ Q * (Real.exp (primeMass K z) * ε) := by
    rw [hA]
    calc
      _ ≤ ∑ U ∈ S, |(-1:ℝ)^U.card * progressionSum K n (∏ p ∈ U,p) f| :=
        abs_sum_le_sum_abs ..
      _ ≤ ∑ U ∈ S, Q * invNorm K (∏ p ∈ U,p) * ε := by
        apply sum_le_sum
        intro U hu
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        obtain ⟨hm,hd,_⟩ := modulus_spec K hu
        exact hI _ hm hd
      _ = (∑ U ∈ S, invNorm K (∏ p ∈ U,p)) * (Q * ε) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro U _
        ring
      _ ≤ Real.exp (primeMass K z) * (Q*ε) :=
        mul_le_mul_of_nonneg_right (retained_weight_le_exp K z k) (by positivity)
      _ = _ := by ring
  have hdiff : |roughSum K z n f - A| ≤ Q * ((primeMass K z)^k/k.factorial) := by
    unfold roughSum A
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ F : MonicDegK K n, |(if Part46a.Rough z F.1 then f F.1 else 0) -
          f F.1 * roughWeight K z k F.1| := abs_sum_le_sum_abs ..
      _ ≤ ∑ F : MonicDegK K n, |(if Part46a.Rough z F.1 then (1:ℝ) else 0) -
          roughWeight K z k F.1| := by
        apply sum_le_sum
        intro F _
        rw [show (if Part46a.Rough z F.1 then f F.1 else 0) -
            f F.1 * roughWeight K z k F.1 =
            f F.1 * ((if Part46a.Rough z F.1 then (1:ℝ) else 0) -
            roughWeight K z k F.1) by split_ifs <;> ring, abs_mul]
        simpa using mul_le_mul_of_nonneg_right (hf F) (abs_nonneg _)
      _ ≤ _ := by simpa [Q, mul_div_assoc] using rough_weight_L1 K z k n
  calc
    |roughSum K z n f| = |(roughSum K z n f - A) + A| := by ring_nf
    _ ≤ |roughSum K z n f - A| + |A| := abs_add_le ..
    _ ≤ Q * ((primeMass K z)^k/k.factorial) +
        Q * (Real.exp (primeMass K z) * ε) := add_le_add hdiff hAb
    _ = _ := by dsimp [Q]; ring

noncomputable def roughEuler (z : ℕ) : ℝ :=
  ∏ p ∈ sievePrimes K z, (1-invNorm K p)

omit [CharP K 2] in
private theorem invNorm_prod {z : ℕ} (U : Finset K[X]) (hu : U ⊆ sievePrimes K z) :
    invNorm K (∏ p ∈ U,p) = ∏ p ∈ U, invNorm K p := by
  have hm p (hp : p ∈ U) := (mem_smoothPrimesK_iff.mp (hu hp)).1
  simp only [invNorm,natDegree_prod_of_monic U (fun p => p) hm,
    Finset.prod_inv_distrib,Finset.prod_pow_eq_pow_sum]

omit [CharP K 2] in
private theorem divisor_count_eq (n : ℕ) (D : K[X]) (hm : D.Monic) (h : D.natDegree≤n) :
    progressionSum K n D (fun _ => 1) = (qK K:ℝ)^n * invNorm K D := by
  classical
  unfold progressionSum
  rw [Finset.sum_boole]
  change ((dvdFinsetK K n D).card:ℝ) = _
  rw [card_monicDegK_dvd n hm, ite_eq_left h, Nat.cast_pow]
  unfold invNorm
  rw [show (qK K:ℝ)^n = (qK K:ℝ)^(n-D.natDegree)*(qK K:ℝ)^D.natDegree by
    rw [←pow_add,Nat.sub_add_cancel h]]
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast Fintype.card_pos (α:=K)
  field_simp [ne_of_gt hq]

omit [CharP K 2] in
private theorem mean_weight_exact (z k n : ℕ) (h : (k-1)*(z-1) ≤ n) :
    (∑ F : MonicDegK K n, roughWeight K z k F.1) =
      (qK K:ℝ)^n * ∑ U ∈ supports K z k, (-1:ℝ)^U.card * ∏ p ∈ U, invNorm K p := by
  classical
  simp_rw [rough_weight_eq_moduli]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro U hu
  have hspec := modulus_spec K hu
  have he (F : MonicDegK K n) :
      (if (∏ p ∈ U,p) ∣ F.1 then (-1:ℝ)^U.card else 0) =
        (-1:ℝ)^U.card * (if (∏ p ∈ U,p) ∣ F.1 then (1:ℝ) else 0) := by
    split_ifs <;> ring
  simp_rw [he]
  rw [← mul_sum]
  change (-1:ℝ)^U.card * progressionSum K n _ (fun _ => 1) = _
  rw [divisor_count_eq K n _ hspec.1 (hspec.2.1.trans h),
    invNorm_prod K U (mem_powerset.mp (mem_filter.mp hu).1)]
  ring

omit [CharP K 2] in
theorem euler_truncation_error (z k : ℕ) :
    |roughEuler K z - ∑ U ∈ supports K z k, (-1:ℝ)^U.card * ∏ p ∈ U, invNorm K p| ≤
      Real.exp (2*primeMass K z) / 2^k := by
  classical
  let S := sievePrimes K z
  let w := invNorm K
  let a (U : Finset K[X]) := (-1:ℝ)^U.card * ∏ p ∈ U, w p
  have hE : roughEuler K z = ∑ U ∈ S.powerset, a U := by
    unfold roughEuler
    change (∏ p ∈ S,(1-w p)) = _
    simp only [sub_eq_add_neg,prod_one_add,Finset.prod_neg,a]
  have hsplit := sum_filter_add_sum_filter_not S.powerset (fun U => U.card<k) a
  change (∑ U ∈ supports K z k,a U) + (∑ U ∈ S.powerset with ¬U.card<k,a U) = _ at hsplit
  rw [hE, ← hsplit, add_sub_cancel_left]
  have hp (U : Finset K[X]) : 0 ≤ ∏ p ∈ U,w p := by
    apply prod_nonneg
    intro i _
    dsimp [w,invNorm]; positivity
  calc
    _ ≤ ∑ U ∈ S.powerset with ¬U.card<k, |a U| := abs_sum_le_sum_abs ..
    _ ≤ ∑ U ∈ S.powerset with ¬U.card<k, (∏ p ∈ U,2*w p) / 2^k := by
      apply sum_le_sum
      intro U hu
      dsimp [a]
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (hp U),
        Finset.prod_mul_distrib,prod_const]
      have hpow : (2:ℝ)^k ≤ 2^U.card :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_of_not_gt (mem_filter.mp hu).2)
      apply (le_div_iff₀ (by positivity)).mpr
      linarith [mul_le_mul_of_nonneg_right hpow (hp U)]
    _ ≤ ∑ U ∈ S.powerset, (∏ p ∈ U,2*w p) / 2^k := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      intro U _ _
      apply div_nonneg _ (by positivity)
      apply prod_nonneg
      intro p _
      dsimp [w,invNorm]; positivity
    _ = (∏ p ∈ S, (1+2*w p))/2^k := by simp only [div_eq_mul_inv, ← sum_mul, Finset.prod_one_add]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [primeMass, mul_sum, Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun i _ => by dsimp [w,invNorm]; positivity)
        (fun i _ => by simpa [w,invNorm,add_comm] using Real.add_one_le_exp (2*invNorm K i))

omit [CharP K 2] in
/-- The same actual sieve also approximates the rough population. -/
theorem rough_count_euler_error (z k n : ℕ) (h : (k-1)*(z-1) ≤ n) :
    |roughSum K z n (fun _ => 1) - (qK K:ℝ)^n * roughEuler K z| ≤
      (qK K:ℝ)^n * ((primeMass K z)^k/k.factorial +
        Real.exp (2*primeMass K z)/2^k) := by
  classical
  let Q := (qK K:ℝ)^n
  let A := ∑ F : MonicDegK K n, roughWeight K z k F.1
  have h1 : |roughSum K z n (fun _ => 1)-A| ≤ Q*((primeMass K z)^k/k.factorial) := by
    unfold roughSum A
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans (by simpa [Q,mul_div_assoc] using rough_weight_L1 K z k n)
  have h2 : |A-Q*roughEuler K z| ≤ Q*(Real.exp (2*primeMass K z)/2^k) := by
    unfold A
    rw [mean_weight_exact K z k n h]
    change |Q * _ - Q * _| ≤ _
    rw [←mul_sub,abs_mul,abs_of_nonneg (by dsimp [Q]; positivity),abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (euler_truncation_error K z k) (by dsimp [Q]; positivity)
  calc
    _ = |(roughSum K z n (fun _ => 1)-A)+(A-Q*roughEuler K z)| := by dsimp [Q]; ring_nf
    _ ≤ _ := abs_add_le ..
    _ ≤ _ := (add_le_add h1 h2).trans_eq (by dsimp [Q]; ring)

private theorem sum_sq_invNorm_le (z : ℕ) :
    ∑ p ∈ sievePrimes K z, (invNorm K p)^2 ≤ 1 := by
  classical
  have hp (p) (h : p ∈ sievePrimes K z) := mem_smoothPrimesK_iff.mp h
  have hm : ∀ p ∈ sievePrimes K z, p.natDegree ∈ Icc 1 z :=
    fun p h => mem_Icc.mpr ⟨(hp p h).2.1.natDegree_pos,(hp p h).2.2.trans (Nat.sub_le ..)⟩
  rw [←sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ i ∈ Icc 1 z, (Iq K i:ℝ)/((qK K:ℝ)^i)^2 := by
      apply sum_le_sum
      intro i _
      let T := (sievePrimes K z).filter (fun p => p.natDegree=i)
      have sub : T ⊆ monicIrredFinsetK K i := by
        intro p hp'
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hp'
        exact mem_monicIrredFinsetK.mpr ⟨(hp p h₁).1,h₂,(hp p h₁).2.1⟩
      change (∑ p ∈ T,(invNorm K p)^2) ≤ _
      rw [sum_congr rfl (g := fun _ => (((qK K:ℝ)^i)⁻¹)^2)
        (fun p hp' => by rw [invNorm,(mem_filter.mp hp').2]),sum_const,nsmul_eq_mul,inv_pow]
      have hc : (T.card:ℝ) ≤ Iq K i := by exact_mod_cast card_le_card sub
      simpa [div_eq_mul_inv] using
        (mul_le_mul_of_nonneg_right hc
          (show 0≤ (((qK K:ℝ)^i)^2)⁻¹ by positivity))
    _ ≤ _ := (Part32c.sum_Iq_div_qpow_sq_le (K:=K) (z:=z) (jMin:=1) (by decide : 1 ≤ 1)).trans
      (by simpa using (div_le_one (qK_cast_pos (K:=K))).mpr (qK_cast_ge_two (K:=K)))

/-- The finite coarse Euler lower bound, with a constant uniform in the field. -/
theorem euler_lower {z : ℕ} (hz : 0<z) :
    (Real.exp 3 * (z:ℝ))⁻¹ ≤ roughEuler K z := by
  classical
  let w := invNorm K
  let S := sievePrimes K z
  have hq : 2≤(qK K:ℝ) := qK_cast_ge_two (K:=K)
  have hw0 (p) : 0 ≤ w p := by dsimp [w,invNorm]; positivity
  have hw (p) (hp : p ∈ S) : w p ≤ 1/2 := by
    have hd := (mem_smoothPrimesK_iff.mp hp).2.1.natDegree_pos
    unfold w invNorm
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num]
    apply inv_anti₀ (by norm_num)
    calc
      (2:ℝ) ≤ qK K := hq
      _ = (qK K:ℝ)^1 := by simp
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hd
  have hpos (p) (hp : p ∈ S) : 0 < 1-w p := by linarith [hw p hp]
  have hepos : 0<roughEuler K z := Finset.prod_pos hpos
  have hlocal (p) (hp : p ∈ S) : (1-w p)⁻¹ ≤ Real.exp (w p+2*(w p)^2) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (hpos p hp))
    have hx : (1-w p)⁻¹ -1 ≤ w p+2*(w p)^2 := by
      rw [sub_le_iff_le_add, ← one_div, div_le_iff₀ (hpos p hp)]
      nlinarith only [mul_nonneg (sq_nonneg (w p)) (show 0≤1-2*w p by linarith [hw p hp])]
    exact (Real.exp_log (inv_pos.mpr (hpos p hp))).symm.le.trans
      (Real.exp_le_exp.mpr (h.trans hx))
  have hinv : (roughEuler K z)⁻¹ ≤ Real.exp 3 * (z:ℝ) := by
    unfold roughEuler
    rw [←Finset.prod_inv_distrib]
    calc
      _ ≤ ∏ p ∈ S, Real.exp (w p+2*(w p)^2) :=
        Finset.prod_le_prod₀ (fun p hp => (inv_pos.mpr (hpos p hp)).le) hlocal
      _ ≤ Real.exp (3+Real.log z) := by
        rw [←Real.exp_sum, Real.exp_le_exp, sum_add_distrib, ←mul_sum]
        change primeMass K z + 2*(∑ p ∈ sievePrimes K z, (invNorm K p)^2) ≤ _
        linarith [prime_mass_le_log K hz,sum_sq_invNorm_le K z]
      _ = _ := by rw [Real.exp_add, Real.exp_log (by exact_mod_cast hz)]
  simpa using inv_anti₀ (inv_pos.mpr hepos) hinv

/-- Rounded cutoff at the advertised quarter-power scale. -/
noncomputable def cutoff (n : ℕ) : ℕ := ⌊Real.sqrt (Real.sqrt (n:ℝ)) / (Real.log n)^2⌋₊ + 1

omit [Fintype K] [CharP K 2] in
theorem rough_cutoff_iff (n : ℕ) (F : K[X]) :
    Part46a.Rough (cutoff n) F ↔
      ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors F,
        Real.sqrt (Real.sqrt (n:ℝ))/(Real.log n)^2 < (P.natDegree:ℝ) := by
  unfold Part46a.Rough cutoff
  simp only [Nat.succ_le_iff, Nat.floor_lt (by positivity : 0 ≤
    Real.sqrt (Real.sqrt (n:ℝ))/(Real.log n)^2)]

noncomputable def depth (n : ℕ) : ℕ := ⌈12 * Real.log (n:ℝ)⌉₊

private theorem fourth_root_pow (x : ℝ) (hx : 0≤x) :
    (Real.sqrt (Real.sqrt x))^4 = x := by
  rw [show (4:ℕ)=2*2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx]

private theorem half_le_log_two : (1/2:ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<(2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  norm_num at h ⊢
  linarith

set_option maxHeartbeats 1000000 in
theorem schedule_bounds :
    ∀ᶠ n : ℕ in atTop,
      let L := Real.log (n:ℝ)
      let r := Real.sqrt (Real.sqrt (n:ℝ))
      1≤L ∧ 13≤r ∧ 0<cutoff n ∧ (cutoff n:ℝ) ≤ 2*r/L^2 ∧
      (depth n:ℝ)≤13*L ∧ (n:ℝ)^6≤(2:ℝ)^(depth n) ∧
      (depth n-1)*(cutoff n-1)≤n := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hl := Real.tendsto_log_atTop.comp hn
  have hr := Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hn)
  have hs := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/4)).bound
    (show (0:ℝ)<1 by norm_num)
  filter_upwards [hl.eventually_ge_atTop 1,hr.eventually_ge_atTop 13, hn.eventually hs]
    with n hL hr hsmall
  let L := Real.log (n:ℝ)
  let r := Real.sqrt (Real.sqrt (n:ℝ))
  change 1 ≤ L at hL
  change 13 ≤ r at hr
  have hLp : 0<L := by linarith
  have hrpow : r^4 = n := fourth_root_pow _ (by positivity)
  have hrp : 0≤r := by linarith
  have he : (n:ℝ)^(1/4:ℝ) = r := by
    unfold r
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity)]
    norm_num
  rw [show Real.log (n:ℝ) ^ (2:ℝ) = L^2 by
       dsimp [L]; norm_cast, he, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
       abs_of_nonneg hrp,one_mul] at hsmall
  have hz0 : 1 ≤ r/L^2 := (le_div_iff₀ (by positivity)).mpr (by simpa using hsmall)
  have hz1 : 0 < cutoff n := by unfold cutoff; omega
  have hz : (cutoff n:ℝ) ≤ 2*r/L^2 := by
    have hh : (⌊r/L^2⌋₊:ℝ) ≤ r/L^2 := Nat.floor_le (by positivity)
    change ((⌊r/L^2⌋₊ + 1 : ℕ):ℝ) ≤ _
    push_cast
    have heq : 2*r/L^2 = 2*(r/L^2) := by ring
    rw [heq]
    linarith
  have hk : (depth n:ℝ)≤13*L := by
    have hm := Nat.ceil_lt_add_one (show 0≤12*L by positivity)
    change (depth n:ℝ) < 12*L+1 at hm
    linarith
  have hkp : 12*L ≤ (depth n:ℝ) := Nat.le_ceil _
  have hpow : (n:ℝ)^6≤(2:ℝ)^(depth n) := by
    have hp : 0 < (n:ℝ) := by rw [←hrpow]; positivity
    rw [←Real.exp_log hp, ←Real.exp_nat_mul L, ←Real.exp_log (show (0:ℝ)<2 by norm_num),
      ←Real.exp_nat_mul (Real.log 2)]
    apply Real.exp_le_exp.mpr
    norm_num
    nlinarith only [mul_le_mul_of_nonneg_right half_le_log_two (Nat.cast_nonneg (depth n)),hkp]
  have hD : ((depth n-1)*(cutoff n-1):ℕ) ≤ n := by
    have hab : (depth n:ℝ)*(cutoff n:ℝ) ≤ (n:ℝ) := by
      calc
        _ ≤ (13*L)*(2*r/L^2) := mul_le_mul hk hz (Nat.cast_nonneg _) (by positivity)
        _ = 26*r/L := by field_simp; norm_num
        _ ≤ 26*r := (div_le_self (by positivity) hL)
        _ ≤ r^4 := by nlinarith only [mul_nonneg hrp (show 0≤r^3-26 from sub_nonneg.mpr ((by norm_num : (26:ℝ)≤13^3).trans (pow_le_pow_left₀ (by norm_num) hr 3)))]
        _ = _ := hrpow
    exact (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)).trans (by exact_mod_cast hab)
  exact ⟨hL,hr,hz1,hz,hk,hpow,hD⟩

noncomputable def roughAverage (z n : ℕ) (f : K[X] → ℝ) : ℝ :=
  roughSum K z n f / roughSum K z n (fun _ => 1)

noncomputable def typeIError (z k n : ℕ) (C : ℝ) : ℝ :=
  C * ((k:ℝ)*(z:ℝ) + Real.sqrt ((n:ℝ)*Real.log n)) / n

private theorem normalized_typeI_error {z k n : ℕ} {C : ℝ} (hC : 0≤C)
    (hL : 1 ≤ Real.log (n:ℝ)) (hr : 13≤Real.sqrt (Real.sqrt (n:ℝ)))
    (hz : (z:ℝ)≤2*Real.sqrt (Real.sqrt (n:ℝ))/(Real.log n)^2)
    (hk : (k:ℝ)≤13*Real.log n) :
    (z:ℝ)^2 * typeIError z k n C ≤ 108*C/(Real.log n)^3 := by
  let L := Real.log (n:ℝ)
  let r := Real.sqrt (Real.sqrt (n:ℝ))
  change 1≤L at hL
  change 13≤r at hr
  change (z:ℝ)≤2*r/L^2 at hz
  change (k:ℝ)≤13*L at hk
  have hlpos : 0<L := by linarith
  have hrpos : 0<r := by linarith
  have hrpow : r^4 = n := fourth_root_pow _ (by positivity)
  have hnpos : 0<(n:ℝ) := by rw [←hrpow]; positivity
  have hs : Real.sqrt ((n:ℝ)*L) ≤ r^2*L := by
    rw [←hrpow, ←Real.sqrt_sq (show (0:ℝ)≤r^2*L by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith only [mul_nonneg (show 0≤r^4 by positivity)
      (mul_nonneg hlpos.le (sub_nonneg.mpr hL))]
  have h2 : r^3 ≤ r^4 :=
    pow_le_pow_right₀ (show (1:ℝ)≤r by linarith) (by decide)
  have h3 : (z:ℝ)^2 * ((k:ℝ)*z + Real.sqrt ((n:ℝ)*L)) ≤ 108*(n:ℝ)/L^3 := by
    calc
      _ ≤ (2*r/L^2)^2 * ((13*L)*(2*r/L^2) + r^2*L) := by
        calc
          _ ≤ (2*r/L^2)^2 * ((k:ℝ)*z + Real.sqrt ((n:ℝ)*L)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hz 2) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul hk hz (Nat.cast_nonneg _) (by positivity)) hs) (by positivity)
      _ = (104*(r^3/L^2)+4*r^4)/L^3 := by field_simp; ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hd : r^3/L^2 ≤ r^3 := div_le_self (by positivity) (by nlinarith)
        linarith
  calc
    _ = C * ((z:ℝ)^2 * ((k:ℝ)*z + Real.sqrt ((n:ℝ)*L))) / n := by
      unfold typeIError L
      ring
    _ ≤ C*(108*(n:ℝ)/L^3)/n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC) hnpos.le
    _ = _ := by change _ = 108*C/L^3; field_simp

/-- Scheduled rough cancellation follows from a genuine uniform Type I bound
for signed weights. The average is normalized by the rough population. -/
theorem scheduled_roughAverage_bound (f : K[X] → ℝ) (C : ℝ) (hC : 0≤C)
    (hf : ∀ n (F : MonicDegK K n), |f F.1|≤1)
    (hI : ∀ᶠ n : ℕ in atTop, ∀ D : K[X], D.Monic →
      D.natDegree ≤ (depth n-1)*(cutoff n-1) →
      |progressionSum K n D f| ≤ (qK K:ℝ)^n * invNorm K D *
        (C*((D.natDegree:ℝ)+Real.sqrt ((n:ℝ)*Real.log n))/n)) :
    ∀ᶠ n : ℕ in atTop, 0<roughSum K (cutoff n) n (fun _ => 1) ∧
      |roughAverage K (cutoff n) n f| ≤
        216*Real.exp 4*C/(Real.log n)^3 + 2*Real.exp 5/(n:ℝ)^3 := by
  have hnat := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [schedule_bounds,hI,hnat.eventually_ge_atTop (4*Real.exp 5+1)] with n hn hIn hbig
  let L := Real.log (n:ℝ)
  let r := Real.sqrt (Real.sqrt (n:ℝ))
  let z := cutoff n
  let k := depth n
  let Q := (qK K:ℝ)^n
  let ε := typeIError z k n C
  let R := roughSum K z n (fun _ => 1)
  obtain ⟨hL,hr,hzp,hz,hk,hpow,hD⟩ := hn
  change 1≤L at hL
  change 13≤r at hr
  change (z:ℝ)≤2*r/L^2 at hz
  change (k:ℝ)≤13*L at hk
  change 0<z at hzp
  change (n:ℝ)^6≤(2:ℝ)^k at hpow
  change (k-1)*(z-1)≤n at hD
  have hzr : 0<(z:ℝ) := by exact_mod_cast hzp
  have hrp : 0<r := by linarith
  have hlp : 0<L := by linarith
  have hq : 0<Q := by dsimp [Q]; exact pow_pos (qK_cast_pos (K:=K)) n
  have hε : 0≤ε := by dsimp [ε,typeIError]; positivity
  have hnpos : 0<(n:ℝ) := by linarith [Real.exp_pos (5:ℝ)]
  have hzn : (z:ℝ)≤n := by
    calc
      _ ≤ 2*r/L^2 := hz
      _ ≤ 2*r := div_le_self (by positivity) (by nlinarith)
      _ ≤ r^4 := by nlinarith only [mul_nonneg hrp.le (show (0:ℝ)≤r^3-2 from sub_nonneg.mpr
        ((by norm_num : (2:ℝ)≤13^3).trans (pow_le_pow_left₀ (by norm_num) hr 3)))]
      _ = _ := fourth_root_pow _ (by positivity)
  have hM := prime_mass_le_log K hzp
  have hex (j : ℝ) (hj : 0≤j) :
      Real.exp (j*primeMass K z) ≤ Real.exp (j*(1+Real.log z)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hM hj)
  have hex1 : Real.exp (primeMass K z) ≤ Real.exp 1 * z := by
    simpa only [one_mul,Real.exp_add, Real.exp_log hzr] using hex 1 (by norm_num)
  have hex2 : Real.exp (2*primeMass K z) ≤ Real.exp 2 * (z:ℝ)^2 := by
    have heq : Real.exp (2*(1+Real.log (z:ℝ))) = Real.exp 2 * (z:ℝ)^2 := by
      rw [mul_add,mul_one,Real.exp_add,show 2*Real.log (z:ℝ)=(2:ℕ)*Real.log (z:ℝ) by norm_num,
        Real.exp_nat_mul,Real.exp_log hzr]
    exact (hex 2 (by norm_num)).trans_eq heq
  have htail : (primeMass K z)^k/k.factorial ≤ Real.exp 2 * (z:ℝ)^2 / (n:ℝ)^6 :=
    (small_prime_error_exp K hzp k).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow)
  have hetail : Real.exp (2*primeMass K z)/2^k ≤ Real.exp 2 * (z:ℝ)^2 / (n:ℝ)^6 :=
    (div_le_div_of_nonneg_right hex2 (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow)
  have hpop := rough_count_euler_error K z k n hD
  have hlow := euler_lower K hzp
  have hhalf : 2 * (Real.exp 2 * (z:ℝ)^2 / (n:ℝ)^6) ≤ (2*Real.exp 3 * (z:ℝ))⁻¹ := by
    rw [←one_div]
    apply (le_div_iff₀ (show 0<2*Real.exp 3*(z:ℝ) by positivity)).mpr
    change (2 * (Real.exp 2 * (z:ℝ)^2 / (n:ℝ)^6)) * (2*Real.exp 3*(z:ℝ)) ≤ 1
    rw [show (2 * (Real.exp 2 * (z:ℝ)^2 / (n:ℝ)^6)) * (2*Real.exp 3*(z:ℝ)) =
      ((2*Real.exp 3*(z:ℝ)) * (2*Real.exp 2*(z:ℝ)^2))/(n:ℝ)^6 by ring]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    have hconst : Real.exp 2 * Real.exp 3 = Real.exp 5 := by rw [←Real.exp_add]; norm_num
    calc
      (2*Real.exp 3*(z:ℝ)) * (2*Real.exp 2*(z:ℝ)^2) =
          4*Real.exp 5*(z:ℝ)^3 := by rw [←hconst]; ring
      _ ≤ 4*Real.exp 5*(n:ℝ)^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hzr.le hzn 3) (by positivity)
      _ ≤ (n:ℝ)^6 := by
        have he : 1≤(n:ℝ) := by linarith [Real.exp_pos (5:ℝ)]
        have hn3 : (n:ℝ)≤(n:ℝ)^3 := by simpa using pow_le_pow_right₀ he (by decide : (1:ℕ)≤3)
        have hh := mul_le_mul_of_nonneg_right (show 4*Real.exp 5≤(n:ℝ)^3 by linarith) (show 0≤(n:ℝ)^3 by positivity)
        nlinarith only [hh]
  have hR : Q/(2*Real.exp 3*z) ≤ R := by
    have hneg := (neg_le_of_abs_le hpop)
    change -(Q*_) ≤ R-Q*roughEuler K z at hneg
    have hsum := (add_le_add htail hetail).trans (show Real.exp 2 * (z:ℝ)^2 / (n:ℝ)^6 +
        Real.exp 2 * (z:ℝ)^2 / (n:ℝ)^6 ≤ (2*Real.exp 3*(z:ℝ))⁻¹ by linarith only [hhalf])
    have hh := mul_le_mul_of_nonneg_left hlow hq.le
    have hh2 := mul_le_mul_of_nonneg_left hsum hq.le
    have he : Q * (Real.exp 3 * (z:ℝ))⁻¹ =
        Q/(2*Real.exp 3*z)+Q*(2*Real.exp 3*z)⁻¹ := by field_simp; ring
    rw [he] at hh
    linarith only [hh,hh2,hneg]
  have hRp : 0<R := lt_of_lt_of_le (by positivity) hR
  have ht : |roughSum K z n f| ≤ Q*(Real.exp 1*z*ε + Real.exp 2*(z:ℝ)^2/(n:ℝ)^6) :=
    (roughSum_le_of_typeI K z k n f ε hε (hf n) (fun D hm hd => by
      apply (hIn D hm hd).trans
      apply mul_le_mul_of_nonneg_left _ (by dsimp [invNorm]; positivity)
      unfold ε typeIError
      apply div_le_div_of_nonneg_right _ hnpos.le
      apply mul_le_mul_of_nonneg_left _ hC
      apply add_le_add_left
      exact_mod_cast hd.trans (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)))).trans
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hex1 hε) htail) hq.le)
  have h4 : (z:ℝ)^2*ε ≤ 108*C/L^3 := normalized_typeI_error hC hL hr hz hk
  refine ⟨hRp,?_⟩
  unfold roughAverage
  change |roughSum K z n f / R| ≤ _
  rw [abs_div,abs_of_nonneg hRp.le]
  calc
    _ ≤ (Q*(Real.exp 1*z*ε + Real.exp 2*(z:ℝ)^2/(n:ℝ)^6))/(Q/(2*Real.exp 3*z)) :=
      div_le_div₀ (by positivity) ht (by positivity) hR
    _ = 2*Real.exp 4*((z:ℝ)^2*ε) + 2*Real.exp 5*((z:ℝ)^3/(n:ℝ)^6) := by
      rw [show Real.exp 4 = Real.exp 1 * Real.exp 3 by rw [←Real.exp_add]; norm_num,
        show Real.exp 5 = Real.exp 2 * Real.exp 3 by rw [←Real.exp_add]; norm_num]
      field_simp
    _ ≤ 2*Real.exp 4*(108*C/L^3) + 2*Real.exp 5*((n:ℝ)^3/(n:ℝ)^6) := by
      exact add_le_add (mul_le_mul_of_nonneg_left h4 (by positivity))
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ hzr.le hzn 3) (by positivity)) (by positivity))
    _ = _ := by change _ = 216*Real.exp 4*C/L^3 + _; field_simp; ring

/-- Conditional endpoint: the advertised uniform Type I estimate implies
cancellation normalized by the actual rough-polynomial population. -/
theorem tendsto_roughAverage_zero_of_typeI (f : K[X] → ℝ) (C : ℝ) (hC : 0≤C)
    (hf : ∀ n (F : MonicDegK K n), |f F.1|≤1)
    (hI : ∀ᶠ n : ℕ in atTop, ∀ D : K[X], D.Monic →
      D.natDegree ≤ (depth n-1)*(cutoff n-1) →
      |progressionSum K n D f| ≤ (qK K:ℝ)^n * invNorm K D *
        (C*((D.natDegree:ℝ)+Real.sqrt ((n:ℝ)*Real.log n))/n)) :
    Tendsto (fun n : ℕ => roughAverage K (cutoff n) n f) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hL := Real.tendsto_log_atTop.comp hn
  have hin : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hn
  have hil : Tendsto (fun n : ℕ => (Real.log (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hL
  have hmajor :
      Tendsto (fun n : ℕ => 216*Real.exp 4*C/(Real.log n)^3 + 2*Real.exp 5/(n:ℝ)^3)
        atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, inv_pow, zero_pow (by decide : (3:ℕ) ≠ 0), mul_zero, zero_add]
      using ((hil.pow 3).const_mul (216*Real.exp 4*C)).add ((hin.pow 3).const_mul (2*Real.exp 5))
  apply (tendsto_zero_iff_norm_tendsto_zero).mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hmajor
  filter_upwards [scheduled_roughAverage_bound K f C hC hf hI] with n h
  simpa only [Real.norm_eq_abs] using h.2

end SuperPolyChar2.Part51RoughTransfer
