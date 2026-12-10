import SuperPolyChar2.Part45ahThirdEndpoints
import SuperPolyChar2.Part46fSignedReduction

/-! # The Type II contribution of prime markers in the Buchstab band -/

namespace SuperPolyChar2.Part46j

open Finset Filter Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part40d Part40f Part45ah Part46f
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

/-- Sum over the actual short irreducible and monic cofactor. The long-side
coefficient may count eligible marked divisors as well as impose roughness. -/
noncomputable def primeLayer (f : K[X]→ℤ) (h : K[X]) (n d : ℕ) (α : K[X]→ℤ) : ℤ :=
  ∑ P ∈ monicIrredFinsetK K d, ∑ a ∈ monics K (n-d), α a * f (P*a+h)

omit [CharP K 2] in
private theorem sum_layer (d : ℕ) (F : K[X]→ℝ) :
    ∑ a ∈ monics K d, F a = ∑ a : MonicDegK K d, F a.1 := by
  classical
  exact Finset.sum_image (fun _ _ _ _ eq => Subtype.ext eq)

omit [CharP K 2] in
private theorem shifted_layer_eq (f : K[X]→ℤ) (h : K[X]) {n d : ℕ} (hd : d≤n)
    (α : K[X]→ℤ) :
    realWeightedShift f h (n-d) d
      (fun a => if a∈monics K (n-d) then (α a:ℝ)/((n:ℝ)+1) else 0)
      (fun b => if Irreducible b then 1 else 0) =
      (primeLayer f h n d α:ℝ)/(((n:ℝ)+1)*(qK K:ℝ)^n) := by
  classical
  have raw : (primeLayer f h n d α : ℝ) =
      ∑ a : MonicDegK K (n-d), ∑ b : MonicDegK K d,
        if Irreducible b.1 then (α a.1:ℝ)*(f (b.1*a.1+h):ℝ) else 0 := by
    unfold primeLayer
    push_cast
    rw [Finset.sum_comm]
    have primes : monicIrredFinsetK K d=(monics K d).filter Irreducible := rfl
    rw [primes, sum_layer]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_filter, sum_layer]
  have mem (a : MonicDegK K (n-d)) : a.1 ∈ monics K (n-d) := mem_image.mpr ⟨a,mem_univ _,rfl⟩
  unfold realWeightedShift
  rw [raw,←pow_add,Nat.sub_add_cancel hd]
  simp_rw [mem, ite_true]
  rw [←div_div]
  congr 1
  simp_rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : Irreducible b.1
  · simp [hb]; ring
  · simp [hb]

private theorem sqrt_pays_polynomial {Q c C : ℝ} (hQ : 1<Q) (hc : 0<c) (hC : 0<C) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*((n:ℝ)+1)^k ≤ Q^(c*(n.sqrt:ℝ)) := by
  obtain ⟨D,hD⟩ := exists_nat_gt (1/c)
  have dp : 0<D := by
    have : (0:ℝ)<D := (one_div_pos.mpr hc).trans hD
    exact_mod_cast this
  have dl : 1 ≤ c*(D:ℝ) := by linarith [(div_lt_iff₀ hc).mp hD]
  filter_upwards [Part45w.polynomial_paid_by_gap hQ (show 0<C*2^k by positivity) k D dp,
    eventually_ge_atTop (1:ℕ)] with n pay hn
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have fac := pow_le_pow_left₀ (show (0:ℝ)≤n+1 by positivity) (show (n:ℝ)+1≤2*n by linarith) k
  have gain : (n.sqrt/D:ℕ) ≤ c*(n.sqrt:ℝ) := by
    have hdv : (D:ℝ)*(n.sqrt/D:ℕ)≤(n.sqrt:ℝ) := by exact_mod_cast Nat.mul_div_le n.sqrt D
    nlinarith only [mul_le_mul_of_nonneg_left hdv hc.le,
      mul_le_mul_of_nonneg_right dl (Nat.cast_nonneg (n.sqrt/D) : (0:ℝ)≤_)]
  calc C*((n:ℝ)+1)^k ≤ C*((2:ℝ)*n)^k := mul_le_mul_of_nonneg_left fac hC.le
    _ = C*2^k*(n:ℝ)^k := by rw [mul_pow]; ring
    _ ≤ _ := (pay _ le_rfl).trans (by rw [←Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hQ.le gain)

/-- Every power is saved relative to the actual degree-n prime count,
uniformly in the collection of degrees and in the (possibly signed)
cofactor coefficients. The window extends down to floor(sqrt n). -/
theorem prime_band_rapid {f : K[X]→ℤ} (H : GapThird f) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, (∀ d ∈ S, n.sqrt≤d ∧ 3*d+n.sqrt≤n) →
      ∀ h : K[X], ((h≠0 ∧ h.natDegree<n) ∨ h.natDegree=n+1) →
      ∀ α : ℕ→K[X]→ℤ, (∀ d ∈ S, ∀ a ∈ monics K (n-d), |α d a|≤(n:ℤ)+1) →
        ((n:ℝ)+1)^k*(∑ d ∈ S, |(primeLayer f h n d (α d):ℝ)|) ≤ Iq K n := by
  classical
  obtain ⟨c,hc,G⟩ := H
  let v := min (1/2:ℝ) c
  have hv : 0<v := lt_min (by norm_num) hc
  let Q : ℝ := qK K
  have hQ : 1<Q := by dsimp only [Q,qK]; exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  have Qpos := zero_lt_one.trans hQ
  filter_upwards [G, sqrt_pays_polynomial hQ hv (by norm_num : 0<(4:ℝ)) (k+3),
    eventually_ge_atTop (1:ℕ)] with n bound pay hn
  intro S hS h hh α weight
  let W : ℝ := (n:ℝ)+1
  have wp : 0<W := by dsimp [W]; positivity
  have sp : 1≤n.sqrt := Nat.le_sqrt'.mpr (by simpa using hn)
  have layer (d : ℕ) (hd : d∈S) : |(primeLayer f h n d (α d):ℝ)| ≤
      (W*Q^n)*(2*Q^(-v*(n.sqrt:ℝ))) := by
    obtain ⟨hs,hb⟩ := hS d hd
    have hd' : d≤n := by omega
    let a (x : K[X]) : ℝ := if x∈monics K (n-d) then (α d x:ℝ)/W else 0
    let b (x : K[X]) : ℝ := if Irreducible x then 1 else 0
    have ha (x : K[X]) : |a x|≤1 := by
      dsimp [a]
      split_ifs with hx
      · rw [abs_div, abs_of_pos wp, div_le_one wp]
        dsimp only [W]; exact_mod_cast weight d hd x hx
      · norm_num
    have hbb (x : K[X]) : |b x|≤1 := by dsimp [b]; split_ifs <;> norm_num
    have est := Part42o.real_bound_of_complex f h (n-d) d
      (bound (n-d) d (n-3*d) (by omega) (by omega) (by omega) (by omega) h hh) a b ha hbb
    rw [show realWeightedShift f h (n-d) d a b =
      (primeLayer f h n d (α d):ℝ)/(W*Q^n) from shifted_layer_eq f h hd' _,abs_div,
      abs_of_pos (mul_pos wp (pow_pos Qpos n)),div_le_iff₀ (mul_pos wp (pow_pos Qpos n))] at est
    have ex1 : -(d:ℝ)/2 ≤ -v*(n.sqrt:ℝ) := by
      have hdR : (n.sqrt:ℝ)≤d := by exact_mod_cast hs
      linarith only [hdR,mul_le_mul_of_nonneg_right (min_le_left (1/2:ℝ) c) (Nat.cast_nonneg n.sqrt)]
    have ex2 : -c*(n-3*d:ℕ) ≤ -v*(n.sqrt:ℝ) := by
      have hdR : (n.sqrt:ℝ)≤(n-3*d:ℕ) := by exact_mod_cast (by omega : n.sqrt≤n-3*d)
      nlinarith only [mul_le_mul_of_nonneg_left hdR hc.le,
        mul_le_mul_of_nonneg_right (min_le_right (1/2:ℝ) c) (Nat.cast_nonneg n.sqrt)]
    apply est.trans
    rw [mul_comm (W*_)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [Real.rpow_le_rpow_of_exponent_le hQ.le ex1,Real.rpow_le_rpow_of_exponent_le hQ.le ex2]
  have sc : S.card≤n+1 := by
    calc _ ≤ (Finset.range (n+1)).card := Finset.card_le_card (fun d hd =>
          mem_range.mpr (by have := (hS d hd).2; omega))
      _ = _ := card_range _
  have total : ∑ d ∈ S, |(primeLayer f h n d (α d):ℝ)| ≤ W*((W*Q^n)*(2*Q^(-v*(n.sqrt:ℝ)))) := by
    apply (sum_le_sum layer).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by dsimp only [W]; exact_mod_cast sc : (S.card:ℝ)≤W) (by positivity)
  have iq : Q^n≤2*((n:ℝ)*Iq K n) := by dsimp only [Q]; exact_mod_cast Iq_lower_bound (K:=K) hn
  have qv := Real.rpow_pos_of_pos Qpos (v*(n.sqrt:ℝ))
  have rem : 4*W^(k+3)*Q^(-v*(n.sqrt:ℝ))≤1 := by
    rw [neg_mul, Real.rpow_neg Qpos.le, ←div_eq_mul_inv,div_le_one qv]
    exact pay
  have hP : (0:ℝ)<n := by exact_mod_cast hn
  have hN : (n:ℝ)≤W := by dsimp [W]; linarith
  have hp := mul_le_mul_of_nonneg_left total (pow_nonneg wp.le k)
  have gain : (2*(n:ℝ)) * (W^k * (W*((W*Q^n)*(2*Q^(-v*(n.sqrt:ℝ)))))) ≤ Q^n := by
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by norm_num : 0≤(2:ℝ)))
      (by positivity))
    rw [pow_add] at rem
    nlinarith only [mul_le_mul_of_nonneg_right rem (pow_nonneg Qpos.le n)]
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : 0<(2:ℝ)) hP)
  exact ((mul_le_mul_of_nonneg_left hp (by positivity : 0≤2*(n:ℝ))).trans gain).trans
    (iq.trans_eq (by ring))

end SuperPolyChar2.Part46j
