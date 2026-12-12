import SuperPolyChar2.Part62Base
import SuperPolyChar2.Part48e2DivisorMoment

/-!
# From bounded complex weights to divisor-bounded real weights

The tail is measured on the full long layer. The second divisor moment
therefore pays for truncation even when several factorizations of a long
polynomial enter its weight.
-/

namespace SuperPolyChar2.Part62

open Finset Polynomial Part40d Part46f Part49b Char2Chowla.Part27a1
open scoped Classical Topology

attribute [local instance] fintypeMonicDegK

section General

variable {F : Type*} [Field F] [Fintype F]

private theorem gap_monic_sum (j : ℕ) (v : F[X] → ℝ) :
    ∑ a ∈ monics F j, v a = ∑ a : MonicDegK F j, v a.1 :=
  Finset.sum_image (fun _ _ _ _ e => Subtype.ext e)

private theorem gap_count (d : ℕ) : (monics F d).card = qK F ^ d := by
  rw [monics,card_image_of_injective _ Subtype.val_injective,card_univ,card_monicDegK]

private theorem gap_second_moment (j : ℕ) :
    (∑ a ∈ monics F j, ((Part36b1b.monicDivisorsK a).card:ℝ) ^ 2) ≤
      ((j:ℝ)+1)^3 * (qK F:ℝ)^j := by
  rw [gap_monic_sum]
  simpa only [Nat.cast_add, Nat.cast_one] using Part48e.divisor_second_moment (K:=F) j

/-- Both weights are only bounded on their actual monic layers. They are
extended by zero before applying the complex estimate. -/
private theorem gap_bounded_sum (h : F[X]) {n d : ℕ} (fit : d ≤ n) (f : F[X] → ℤ)
    {W R : ℝ} (wp : 0 < W) (α β : F[X] → ℝ)
    (ha : ∀ a ∈ monics F (n-d), |α a| ≤ W)
    (hb : ∀ b ∈ monics F d, |β b| ≤ 1)
    (H : ∀ φ ψ : F[X] → ℂ, (∀ a, ‖φ a‖ ≤ 1) → (∀ b, ‖ψ b‖ ≤ 1) →
      ‖weightedShift f h (n-d) d φ ψ‖ ≤ R) :
    |bilinearSum f h n d α β| ≤ R*(W*(qK F:ℝ)^n) := by
  let φ (a : F[X]) : ℝ := if a ∈ monics F (n-d) then α a/W else 0
  let ψ (b : F[X]) : ℝ := if b ∈ monics F d then β b else 0
  have hφ (a : F[X]) : |φ a| ≤ 1 := by
    unfold φ
    split
    · rw [abs_div,abs_of_pos wp,div_le_one wp]
      exact ha a (by assumption)
    · norm_num
  have hψ (b : F[X]) : |ψ b| ≤ 1 := by
    unfold ψ
    split
    · exact hb b (by assumption)
    · norm_num
  have he := Part42o.real_bound_of_complex f h (n-d) d H φ ψ hφ hψ
  have mem {j : ℕ} (a : MonicDegK F j) : a.1 ∈ monics F j :=
    mem_image.mpr ⟨a,mem_univ _,rfl⟩
  have eq : Part40f.realWeightedShift f h (n-d) d φ ψ =
      bilinearSum f h n d α β / (W*(qK F:ℝ)^n) := by
    unfold Part40f.realWeightedShift bilinearSum
    rw [←pow_add,Nat.sub_add_cancel fit,←div_div]
    congr 1
    rw [Finset.sum_comm,gap_monic_sum]
    simp_rw [gap_monic_sum,Finset.sum_div]
    simp only [φ,ψ,mem,ite_true]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring
  have hq : 0 < (qK F:ℝ) := by exact_mod_cast (Fintype.card_pos (α := F))
  have hden := mul_pos wp (pow_pos hq n)
  rwa [eq,abs_div,abs_of_pos hden,div_le_iff₀ hden] at he

end General

private theorem gap_long_moment (j : ℕ) :
    (∑ a ∈ monics K j, divs a ^ 2) ≤ ((j:ℝ)+1)^3 * (2:ℝ)^j := by
  have hq : qK K = 2 := by simp [qK,K,ZMod.card]
  simpa only [divs,hq,Nat.cast_ofNat] using gap_second_moment (F:=K) j

private theorem gap_tail_sum {n d : ℕ} (fit : d ≤ n) {f : Pol → ℤ} (hf : SignFn f)
    {W : ℝ} (wp : 0 < W) (α β : Pol → ℝ)
    (ha : ∀ a ∈ monics K (n-d), |α a| ≤ divs a ^ 2 / W)
    (hb : ∀ b ∈ monics K d, |β b| ≤ 1) :
    |bilinearSum f shift n d α β| ≤ (((n:ℝ)+1)^3/W)*(2:ℝ)^n := by
  have hf1 (x : Pol) : |(f x : ℝ)| ≤ 1 := by
    rcases hf with rfl|rfl
    · exact_mod_cast abs_muK_le_one x
    · exact_mod_cast Part34.abs_lamK_le_one x
  have hcard : (monics K d).card = 2^d := by
    rw [gap_count]
    simp [qK,K,ZMod.card]
  unfold bilinearSum
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _b ∈ monics K d, (((n:ℝ)+1)^3*(2:ℝ)^(n-d))/W := by
      apply sum_le_sum
      intro b hmb
      apply (abs_sum_le_sum_abs ..).trans
      calc
        _ ≤ ∑ a ∈ monics K (n-d), divs a^2/W := by
          apply sum_le_sum
          intro a hma
          rw [abs_mul,abs_mul]
          exact (mul_le_of_le_one_right (by positivity) (hf1 _)).trans
            ((mul_le_of_le_one_right (abs_nonneg _) (hb b hmb)).trans (ha a hma))
        _ ≤ _ := by
          rw [← sum_div]
          apply div_le_div_of_nonneg_right _ wp.le
          apply (gap_long_moment (n-d)).trans
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_pow_left₀ (by positivity)
            (add_le_add_left (Nat.cast_le.mpr (Nat.sub_le n d)) _) _
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,hcard,Nat.cast_pow,Nat.cast_ofNat]
      have eq : (2:ℝ)^d * (2:ℝ)^(n-d) = (2:ℝ)^n := by
        rw [← pow_add,Nat.add_sub_of_le fit]
      rw [←eq]
      ring

/-- A saving of order (n+1)^(-2T-5) for unit weights suffices after
truncating the long weight at (n+1)^(T+4). -/
theorem gap_divisor_transfer {n d T : ℕ} (hn : 1 ≤ n) (fit : d ≤ n)
    {f : Pol → ℤ} (hf : SignFn f) (α β : Pol → ℝ)
    (ha : ∀ a ∈ monics K (n-d), |α a| ≤ divs a)
    (hb : ∀ b ∈ monics K d, |β b| ≤ 1)
    (H : ∀ φ ψ : Pol → ℂ, (∀ a, ‖φ a‖ ≤ 1) → (∀ b, ‖ψ b‖ ≤ 1) →
      ‖weightedShift f shift (n-d) d φ ψ‖ ≤ 1/((n:ℝ)+1)^(2*T+5)) :
    |bilinearSum f shift n d α β| ≤ (2:ℝ)^n / (n:ℝ)^T := by
  let N := (n:ℝ)+1
  let W := N^(T+4)
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have hN : 0 < N := by unfold N; positivity
  have wp : 0 < W := pow_pos hN _
  let v (a : Pol) := if |α a| ≤ W then α a else 0
  have hv (a : Pol) (_ : a ∈ monics K (n-d)) : |v a| ≤ W := by
    unfold v
    split
    · assumption
    · simpa only [abs_zero] using wp.le
  have hu (a : Pol) (h : a ∈ monics K (n-d)) :
      |α a - v a| ≤ divs a^2/W := by
    unfold v
    split
    · rw [sub_self,abs_zero]
      positivity
    · rename_i large
      rw [sub_zero,le_div_iff₀ wp,sq]
      exact mul_le_mul (ha a h) ((le_of_not_ge large).trans (ha a h)) wp.le
        ((abs_nonneg _).trans (ha a h))
  have small := gap_bounded_sum shift fit f wp v β hv hb H
  rw [show qK K = 2 by simp [qK,K,ZMod.card], Nat.cast_ofNat] at small
  have tail := gap_tail_sum fit hf wp (fun a => α a-v a) β hu hb
  have splitSum : bilinearSum f shift n d α β =
      bilinearSum f shift n d v β + bilinearSum f shift n d (fun a => α a-v a) β := by
    unfold bilinearSum
    simp only [sub_mul,sum_sub_distrib,add_sub_cancel]
  rw [splitSum]
  apply (abs_add_le ..).trans
  apply (add_le_add small tail).trans
  change 1/N^(2*T+5)*(W*(2:ℝ)^n) + N^3/W*(2:ℝ)^n ≤ _
  have h1 : 1/N^(2*T+5)*W = 1/N^(T+1) := by
    unfold W
    rw [show 2*T+5 = T+4+(T+1) by omega,pow_add]
    field_simp
  have h2 : N^3/W = 1/N^(T+1) := by
    unfold W
    rw [show T+4 = 3+(T+1) by omega,pow_add]
    field_simp
  rw [← mul_assoc,h1,h2,←add_mul,←add_div]
  have hnN : (n:ℝ) ≤ N := by unfold N; linarith
  have hpow : (2:ℝ)*(n:ℝ)^T ≤ N^(T+1) := by
    rw [pow_succ,mul_comm]
    have htwo : 2 ≤ N := by
      have : (1:ℝ) ≤ n := by exact_mod_cast hn
      unfold N
      linarith
    exact mul_le_mul (pow_le_pow_left₀ np.le hnN _) htwo (by norm_num) (by positivity)
  rw [show (1:ℝ)+1 = 2 by norm_num]
  apply (mul_le_mul_of_nonneg_right (show 2/N^(T+1) ≤ 1/(n:ℝ)^T from by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact hpow) (by positivity : 0 ≤ (2:ℝ)^n)).trans_eq
  ring

end SuperPolyChar2.Part62
