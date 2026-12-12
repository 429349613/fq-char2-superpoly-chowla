import SuperPolyChar2.ExtensionTransfer
import SuperPolyChar2.Part53GeneralRoughRay
import SuperPolyChar2.Part36b1aCompositeApDensities

/-! # Nonunit mass for arbitrary bounded rough weights on the binary monic layer -/
namespace SuperPolyChar2.ExtensionNonunit
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part53HayesBinary Part53ArithmeticBoxes Part53FixedRoughBinPrime
open Part53MixedActualAssembly (primeProfile)
open Part53GeneralPooledLimit (strictCut)
open ExtensionTransfer
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK

variable {n z : ℕ} {D : B[X]} {C : ℝ}

private def largeFactors (D : B[X]) (z : ℕ) :=
  (irredSuppK D).filter (fun P => z ≤ P.natDegree)

private theorem factor_count (hm : D.Monic) (hz : 0 < z) :
    (largeFactors D z).card ≤ D.natDegree / z := by
  have hprod : (∏ P ∈ irredSuppK D, P) ∣ D :=
    (prod_monic_primes_dvd_iff_K (fun _ hP => monic_of_mem_irredSuppK hP)
      (fun _ hP => prime_of_mem_irredSuppK hP) D).mpr
      (fun _ hP => ((mem_irredSuppK_iff hm.ne_zero).mp hP).2.2)
  apply (Nat.le_div_iff_mul_le hz).mpr
  calc
    _ = ∑ _ ∈ largeFactors D z, z := by simp
    _ ≤ ∑ P ∈ largeFactors D z, P.natDegree :=
      sum_le_sum fun _ hp => (mem_filter.mp hp).2
    _ ≤ ∑ P ∈ irredSuppK D, P.natDegree :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := by
      rw [← natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)]
      exact natDegree_le_of_dvd hprod hm.ne_zero

private theorem rough_divisor {K : Type*} [Field K] {F P : K[X]}
    (hf : F.Monic) (hr : Rough z F) (hp : P.Monic) (hi : Irreducible P) (hd : P ∣ F) :
    z ≤ P.natDegree :=
  hr P ((Polynomial.mem_normalizedFactors_iff hf.ne_zero).mpr ⟨hi,hp,hd⟩)

private theorem bad_factor (hm : D.Monic) (x : Digits n)
    (hr : Rough z (monicOf x).val) (hu : ¬ IsUnit (residue D x)) :
    ∃ P ∈ largeFactors D z, P ∣ (monicOf x).val := by
  by_contra! h
  apply hu
  apply (Part46l4.unit_mk_iff D (monicOf x).val).mpr
  apply isCoprime_of_irreducible_dvd (fun ⟨_,hm0⟩ => hm.ne_zero hm0)
  intro Q hQ hQF hQD
  have pm := monic_normalize hQ.ne_zero
  have pi := irreducible_normalize_iff.mpr hQ
  have d := normalize_dvd_iff.mpr hQF
  have lo := rough_divisor (monicOf x).property.1 hr pm pi d
  exact h _ (mem_filter.mpr ⟨(mem_irredSuppK_iff hm.ne_zero).mpr
    ⟨pm,pi,normalize_dvd_iff.mpr hQD⟩,lo⟩) d

private theorem multiples {P : B[X]} (pm : P.Monic) (pn : P.natDegree ≤ n) :
    (∑ x : Digits n, if P ∣ (monicOf x).val then C else 0) =
      (2:ℝ)^(n-P.natDegree)*C := by
  let f (F : MonicDegK B n) := if P ∣ F.val then C else 0
  change ∑ x, f ((monicEquiv n) x) = _
  rw [(monicEquiv n).sum_comp]
  unfold f
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have ht := Part36b1a.card_monicDegK_dvd pm pn
  have ha : ((univ : Finset (MonicDegK B n)).filter (fun a => P ∣ a.val)).card =
      (2:ℕ)^(n-P.natDegree) := by
    have he : qK B = 2 := by simp [qK,B,ZMod.card]
    rw [he] at ht
    convert ht using 1
    congr!
  rw [ha]
  push_cast
  rfl

/-- Size cap for the nonunits. The integer quotient automatically vanishes
when the modulus has degree below the support cutoff. -/
def E (n z : ℕ) (A : ℝ) : ℝ := A*((n/z:ℕ):ℝ)*(2:ℝ)^n / (2:ℝ)^z

/-- Only the support of the weight and its pointwise bound enter. No
squarefreeness of the modulus or uniformity in a real parameter is required. -/
theorem mass_bound (hm : D.Monic) (hd : D.natDegree ≤ n) (hz : 0 < z)
    (H : Digits n → ℝ) (hC : 0 ≤ C) (hw : ∀ x, |H x| ≤ C)
    (hs : ∀ x, H x ≠ 0 → Rough z (monicOf x).val) :
    nonunitMass (residue D) H ≤
      C*((D.natDegree/z:ℕ):ℝ)*(2:ℝ)^n / (2:ℝ)^z := by
  let S := largeFactors D z
  let w (P : B[X]) (x : Digits n) := if P ∣ (monicOf x).val then C else 0
  have pos (P : B[X]) (x : Digits n) : 0 ≤ w P x := by unfold w; split <;> positivity
  have single (P : B[X]) (hp : P ∈ S) :
      ∑ x, w P x ≤ C * ((2:ℝ)^n / 2^z) := by
    obtain ⟨hp,lo⟩ := mem_filter.mp hp
    obtain ⟨pm,_,d⟩ := (mem_irredSuppK_iff hm.ne_zero).mp hp
    have pn := (natDegree_le_of_dvd d hm.ne_zero).trans hd
    unfold w
    rw [multiples pm pn, mul_comm]
    apply mul_le_mul_of_nonneg_left _ hC
    rw [le_div_iff₀ (by positivity),←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold nonunitMass
  calc
    _ ≤ ∑ x, ∑ P ∈ S, w P x := by
      refine sum_le_sum fun x _ => ?_
      split_ifs with hu
      · exact sum_nonneg (fun P _ => pos P x)
      by_cases hx : H x = 0
      · rw [hx,abs_zero]; exact sum_nonneg (fun P _ => pos P x)
      obtain ⟨P,hp,d⟩ := bad_factor hm x (hs x hx) hu
      have h := single_le_sum (s:=S) (f:=fun Q => w Q x) (fun Q _ => pos Q x) hp
      exact (hw x).trans (by simpa only [w,ite_eq_left d] using h)
    _ ≤ ∑ _ ∈ S, C*((2:ℝ)^n/2^z) := by rw [sum_comm]; exact sum_le_sum single
    _ = (S.card:ℝ)*(C*((2:ℝ)^n/2^z)) := by simp
    _ ≤ ((D.natDegree/z:ℕ):ℝ)*(C*((2:ℝ)^n/2^z)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast factor_count hm hz) (by positivity)
    _ = _ := by ring

/-- Subtracting an arbitrary multiple of the prime indicator preserves
the rough support on every layer of degree at least z. -/
theorem residual_bound (hm : D.Monic) (hd : D.natDegree ≤ n) (hz : 0 < z)
    (hzn : z ≤ n) (W : B[X] → ℝ) (b : ℝ) (hC : 0 ≤ C)
    (hw : ∀ x : Digits n, |W (monicOf x).val| ≤ C)
    (hs : ∀ x : Digits n, W (monicOf x).val ≠ 0 → Rough z (monicOf x).val) :
    nonunitMass (residue D) (residual n W b) ≤ E n z (C+|b|) := by
  have hh (x : Digits n) : |residual n W b x| ≤ C+|b| := by
    unfold ExtensionTransfer.residual primeProfile
    refine (abs_sub _ _).trans (add_le_add (hw x) ?_)
    split <;> simp
  have hr (x : Digits n) (h : residual n W b x ≠ 0) : Rough z (monicOf x).val := by
    by_cases hi : Irreducible (monicOf x).val
    · exact rough_prime (monicOf x).property.1 hi ((monicOf x).property.2.symm ▸ hzn)
    exact hs x (by simpa [ExtensionTransfer.residual,primeProfile,hi] using h)
  refine (mass_bound hm hd hz _ (by positivity) hh hr).trans ?_
  unfold E
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_le_div_right hd) (by positivity))
    (by positivity)) (by positivity)

/-- Squaring and normalizing the support estimate gives the rate at the
strict cutoff, including when n/u is integral. -/
theorem E_rate (n : ℕ) (u A : ℝ) :
    (E n (strictCut u n) A)^2 / ((2:ℝ)^n)^2 ≤
      (A*n)^2 * ((2:ℝ)^(-(2/u)))^n := by
  let z := strictCut u n
  have hdeg : (n:ℝ)/u ≤ (z:ℝ) := by
    simpa only [z,strictCut,Nat.cast_add,Nat.cast_one] using
      (Nat.lt_floor_add_one ((n:ℝ)/u)).le
  have hpow : ((2:ℝ)^z)⁻¹ ^ 2 ≤ ((2:ℝ)^(-(2/u)))^n := by
    rw [← Real.rpow_natCast (2:ℝ) z,← Real.rpow_neg (by norm_num : (0:ℝ)≤2),← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
      ← Real.rpow_natCast _ n, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    rw [neg_mul, neg_mul, div_mul_eq_mul_div]
    linarith only [hdeg, show (2:ℝ)*n/u=2*(n/u) by ring]
  have hsq : (A*((n/z:ℕ):ℝ))^2 ≤ (A*n)^2 := by
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.div_le_self n z) _) (sq_nonneg _)
  refine le_trans (le_of_eq ?_) (mul_le_mul hsq hpow (sq_nonneg _) (sq_nonneg _))
  change (A*((n/z:ℕ):ℝ)*2^n / 2^z)^2 / ((2:ℝ)^n)^2 = _
  field_simp

/-- All elementary weight conditions, given exact centering and a majorant
for the polynomial loss. -/
theorem weight_input {u b P : ℝ} {S : Finset B[X]} (hu : 1 < u) (hn : 0 < n)
    (W : B[X] → ℝ) (mono : ∀ D ∈ S, D.Monic) (size : ∀ D ∈ S, D.natDegree ≤ n)
    (hc : ∑ x, ExtensionTransfer.residual n W b x = 0)
    (hC : 0 ≤ C) (hw : ∀ x : Digits n, |W (monicOf x).val| ≤ C)
    (hs : ∀ x : Digits n, W (monicOf x).val ≠ 0 → Rough (strictCut u n) (monicOf x).val)
    (hp : ((C+|b|)*n)^2 ≤ P) :
    WeightInput n (ExtensionTransfer.residual n W b) S u (E n (strictCut u n) (C+|b|)) P := by
  refine ⟨hc,?_,fun D hd => residual_bound (mono D hd) (size D hd) (Nat.succ_pos _)
      (Part53GeneralRoughRay.strictCut_le_degree hu hn) W b hC hw hs,?_⟩
  · have ha : (C+|b|)^2 ≤ P := by
      exact (pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity)
        (by exact_mod_cast hn : (1:ℝ) ≤ n)) _).trans hp
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ ∑ _x : Digits n, P := by
        apply sum_le_sum
        intro x _
        have h : |ExtensionTransfer.residual n W b x| ≤ C+|b| := by
          unfold ExtensionTransfer.residual primeProfile
          refine (abs_sub _ _).trans (add_le_add (hw x) ?_)
          split <;> simp
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ha
      _ = _ := by simp [Digits,ZMod.card,mul_comm]
  · exact (E_rate n u _).trans (mul_le_mul_of_nonneg_right hp (by positivity))

/-- Exact centering forces a linear bound for the coefficient of the
prime profile, with no restriction on the support of the other weight. -/
theorem normalization {b : ℝ} (hn : 0 < n) (W : B[X] → ℝ)
    (hc : ∑ x, ExtensionTransfer.residual n W b x = 0)
    (hC : 0 ≤ C) (hw : ∀ x : Digits n, |W (monicOf x).val| ≤ C) :
    |b| ≤ 2*n*C := by
  have ct : ∑ x : Digits n, primeProfile n x = (Iq B n:ℝ) := by
    let S := univ.filter (fun x : Digits n => Irreducible (monicOf x).val)
    have e : S.card = (monicIrredFinsetK B n).card := by
      refine card_bij (fun x _ => (monicOf x).val) ?_ ?_ ?_
      · intro x hx
        exact mem_monicIrredFinsetK_iff.mpr ⟨(monicOf x).property.1,
          (mem_filter.mp hx).2, (monicOf x).property.2⟩
      · exact fun _ _ _ _ hh => (monicEquiv n).injective (Subtype.ext hh)
      · intro P hP
        obtain ⟨hm,hi,hd⟩ := mem_monicIrredFinsetK_iff.mp hP
        let Q : MonicDegK B n := ⟨P,hm,hd⟩
        let x := (monicEquiv n).symm Q
        have xp : (monicOf x).val = P := congrArg Subtype.val ((monicEquiv n).apply_symm_apply Q)
        exact ⟨x, mem_filter.mpr ⟨mem_univ _, by rw [xp]; exact hi⟩, xp⟩
    unfold primeProfile
    rw [←sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast e
  unfold ExtensionTransfer.residual at hc
  rw [sum_sub_distrib,←mul_sum,ct,sub_eq_zero] at hc
  have hlo : (2:ℝ)^n ≤ 2*((n:ℝ)*(Iq B n:ℝ)) := by
    have h := Iq_lower_bound (K:=B) hn
    rw [show qK B=2 by simp [qK,B,ZMod.card]] at h
    exact_mod_cast h
  have hi : 0 < (Iq B n:ℝ) := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) n) h
    linarith only [hh,hlo,show (0:ℝ)<2^n by positivity]
  apply (mul_le_mul_iff_left₀ hi).mp
  calc
    |b| * (Iq B n:ℝ) = |b * (Iq B n:ℝ)| := by rw [abs_mul,abs_of_pos hi]
    _ = |∑ x : Digits n, W (monicOf x).val| := by rw [hc]
    _ ≤ ∑ _x : Digits n,C := (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ => hw x)
    _ = (2:ℝ)^n*C := by simp [Digits,ZMod.card]
    _ ≤ 2*((n:ℝ)*(Iq B n:ℝ))*C := mul_le_mul_of_nonneg_right hlo hC
    _ = _ := by ring

/-- The weight hypotheses with a polynomial budget independent of the
centering coefficient. -/
theorem weight_input_normalized {u b P : ℝ} {S : Finset B[X]} (hu : 1 < u) (hn : 0 < n)
    (W : B[X] → ℝ) (mono : ∀ D ∈ S, D.Monic) (size : ∀ D ∈ S, D.natDegree ≤ n)
    (hc : ∑ x, ExtensionTransfer.residual n W b x = 0)
    (hC : 0 ≤ C) (hw : ∀ x : Digits n, |W (monicOf x).val| ≤ C)
    (hs : ∀ x : Digits n, W (monicOf x).val ≠ 0 → Rough (strictCut u n) (monicOf x).val)
    (hp : ((C+2*n*C)*n)^2 ≤ P) :
    WeightInput n (ExtensionTransfer.residual n W b) S u (E n (strictCut u n) (C+|b|)) P := by
  refine weight_input hu hn W mono size hc hC hw hs ?_
  exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (add_le_add_right (normalization hn W hc hC hw) C) (by positivity)) 2).trans hp

end
end SuperPolyChar2.ExtensionNonunit
