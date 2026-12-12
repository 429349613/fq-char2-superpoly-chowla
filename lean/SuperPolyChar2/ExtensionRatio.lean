import SuperPolyChar2.ExtensionTransfer
import SuperPolyChar2.Part53InfiniteSingular
import SuperPolyChar2.Part53GeneralRoughRay

/-! # Mean-square transfer to the actual ratios on strict rough layers -/
namespace SuperPolyChar2.ExtensionRatio
open Finset Filter Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part53HayesBinary Part53ArithmeticBoxes Part53InfiniteSingular
open Part53TwinNormalizationTransfer Part53TypicalSingularTail
open Part53FixedRoughBinPrime Part53GeneralPooledLimit Part53GeneralBoxNormalization
open Part53GeneralRoughRay Part53MixedActualAssembly ExtensionTransfer
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

/-- Division by zero is allowed: if the denominator vanishes, so does the numerator. -/
theorem ratio_square {a d b y r s : ℝ} (ad : |a| ≤ d) (bb : |b| ≤ 1)
    (ry : r ≤ y) (hl : 1/9 ≤ s) :
    (a/d-b)^2 ≤ 486*((a-b*y)^2+(d-y)^2+(s-r)^2) := by
  let x := a/d
  have dp : 0 ≤ d := (abs_nonneg _).trans ad
  have hx : |x| ≤ 1 := by
    by_cases hd : d = 0
    · simp [x,hd]
    · rw [show x = a/d by rfl,abs_div,abs_of_nonneg dp,div_le_one (lt_of_le_of_ne dp (Ne.symm hd))]
      exact ad
  have ax : d*x=a := by
    by_cases hd : d=0
    · rw [hd,zero_mul]
      exact (abs_nonpos_iff.mp (hd ▸ ad)).symm
    · exact mul_div_cancel₀ _ hd
  have xx : |x-b| ≤ 2 := (abs_sub _ _).trans (by linarith)
  have hxy : y*|x-b| ≤ |a-b*y| + |d-y| := by
    calc
      _ ≤ |y*(x-b)| := by rw [abs_mul]; gcongr; exact le_abs_self _
      _ = |a-b*y-(d-y)*x| := by congr 1; linear_combination ax
      _ ≤ _ := by
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hx
  have h : 1/9*|x-b| ≤ |a-b*y| + |d-y| + 2*|s-r| := by
    calc
      _ ≤ (y+|s-r|)*|x-b| := mul_le_mul_of_nonneg_right (by linarith [le_abs_self (s-r)]) (abs_nonneg _)
      _ ≤ _ := by
        rw [add_mul, mul_comm 2]
        exact add_le_add hxy (mul_le_mul_of_nonneg_left xx (abs_nonneg _))
  have sq := pow_le_pow_left₀ (by positivity) h 2
  have hs (u v w : ℝ) : (u+v+2*w)^2 ≤ 6*(u^2+v^2+w^2) := by
    nlinarith [sq_nonneg (u-v),sq_nonneg (2*u-w),sq_nonneg (2*v-w)]
  have hf := sq.trans (hs _ _ _)
  rw [mul_pow,sq_abs,sq_abs,sq_abs,sq_abs] at hf
  change (x-b)^2 ≤ _
  linarith

variable {n : ℕ}
private theorem signed_le (g : Population) (F : B[X]) :
    |(signWeight g F).re| ≤ 1 := by
  apply (Complex.abs_re_le_norm _).trans
  cases g
  · simp [signWeight]
  · rw [signWeight,Complex.norm_intCast]; exact_mod_cast abs_muK_le_one F
  · rw [signWeight,Complex.norm_intCast]; exact_mod_cast Part34.abs_lamK_le_one F

def layerWeight (g : Population) (u : ℝ) (n : ℕ) (F : B[X]) : ℝ :=
  if Rough (strictCut u n) F then (signWeight g F).re else 0

def mass (g : Population) (u : ℝ) (n : ℕ) : ℝ :=
  total B g n (strictCut u n)

def factor (g : Population) (u : ℝ) (n : ℕ) := mass g u n / (Iq B n:ℝ)

private theorem mass_bound (g : Population) (u : ℝ) (n : ℕ) :
    |mass g u n| ≤ mass .rough u n := by
  unfold mass total
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro F _
  simpa only [signWeight,Complex.one_re] using signed_le g F

private theorem shift_bound (g : Population) (u : ℝ) (h : Digits n) :
    |shifted (layerWeight g u n) h| ≤ shifted (layerWeight .rough u n) h := by
  unfold shifted
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro P _
  unfold layerWeight
  split
  · simpa only [signWeight,Complex.one_re] using signed_le g (P+tail h)
  · simp

private theorem primes_pos (hn : 0<n) : 0 < (Iq B n:ℝ) := by
  have lo := Iq_lower_bound (K:=B) hn
  suffices 0 < Iq B n by exact_mod_cast this
  by_contra! h
  rw [show Iq B n=0 by omega,mul_zero,mul_zero] at lo
  exact (not_le_of_gt (pow_pos (Fintype.card_pos (α:=B)) n)) lo

theorem mass_lower {u : ℝ} (hu : 1<u) (hn : 0<n) :
    (Iq B n:ℝ) ≤ mass .rough u n := by
  have hp : monicIrredFinsetK B n ⊆ roughMonics (K:=B) n (strictCut u n) := by
    intro F h
    obtain ⟨fm,fi,fd⟩ := mem_monicIrredFinsetK_iff.mp h
    refine mem_filter.mpr ⟨?_,rough_prime fm fi (by rw [fd]; exact strictCut_le_degree hu hn)⟩
    simp only [Part53FixedRoughBinPrime.monics,mem_image,mem_univ,true_and,Subtype.exists]
    exact ⟨F,⟨fm,fd⟩,rfl⟩
  simp only [mass,total,signWeight,Complex.one_re,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast card_le_card hp

private theorem series_lower {h : Digits n} (hh : h ∈ nonzeroAdmissible n) :
    1/9 ≤ singularSeries (tail h) := by
  refine singularSeries_admissible_lower ?_ (mem_filter.mp (mem_erase.mp hh).2).2
  intro z
  apply (mem_erase.mp hh).1
  funext i
  rw [←tail_coeff h i,z,coeff_zero]
  rfl

def scaled (g : Population) (u : ℝ) (n : ℕ) (h : Digits n) : ℝ :=
  ((n:ℝ)^2/(2:ℝ)^n) * shifted (layerWeight g u n) h

def scaledPairs (n : ℕ) (h : Digits n) : ℝ := ((n:ℝ)^2/(2:ℝ)^n) * twins n h

def shiftError (g : Population) (u : ℝ) (n : ℕ) (h : Digits n) : ℝ :=
  scaled g u n h - factor g u n * scaledPairs n h

def pairError (n : ℕ) (h : Digits n) := singularSeries (tail h) - scaledPairs n h

def ratioError (g : Population) (u : ℝ) (n : ℕ) (h : Digits n) : ℝ :=
  shiftedProfile u g n (tail h) / shiftedProfile u .rough n (tail h) -
      mass g u n / mass .rough u n

theorem pointwise (g : Population) {u : ℝ} (hu : 1<u) (hn : 0<n)
    {h : Digits n} (hh : h ∈ nonzeroAdmissible n) :
    (ratioError g u n h)^2 ≤
      486*((shiftError g u n h)^2+(shiftError .rough u n h)^2+(pairError n h)^2) := by
  have ca : 0 < (n:ℝ)^2/(2:ℝ)^n := by positivity
  have hp := primes_pos hn
  have hm := mass_lower hu hn
  have mp := lt_of_lt_of_le hp hm
  have ad : |scaled g u n h| ≤ scaled .rough u n h := by
    rw [scaled,scaled,abs_mul,abs_of_pos ca]
    exact mul_le_mul_of_nonneg_left (shift_bound g u h) ca.le
  have bb : |mass g u n / mass .rough u n| ≤ 1 := by
    rw [abs_div,abs_of_pos mp,div_le_one mp]
    exact mass_bound _ _ _
  have ry : scaledPairs n h ≤ factor .rough u n * scaledPairs n h := by
    apply le_mul_of_one_le_left
    · unfold scaledPairs twins; positivity
    · exact (one_le_div hp).mpr hm
  have hf : mass g u n / mass .rough u n * (factor .rough u n * scaledPairs n h) =
      factor g u n * scaledPairs n h := by
    unfold factor
    field_simp
  have hrel := ratio_square ad bb ry (series_lower hh)
  rw [hf] at hrel
  have e : scaled g u n h / scaled .rough u n h =
      shiftedProfile u g n (tail h) / shiftedProfile u .rough n (tail h) := by
    rw [scaled, scaled, mul_div_mul_left _ _ ca.ne']
    rfl
  rw [e] at hrel
  exact hrel

theorem slice_card (hn : 3 ≤ n) :
    (2:ℝ)^n/8 ≤ (nonzeroAdmissible n).card := by
  have C := (div_eq_iff (by positivity : (2:ℝ)^n≠0)).mp
    (binary_admissible_probability (show 2≤n by omega))
  change ((admissible n).card:ℝ) = 1/4*2^n at C
  have hp : (8:ℝ) ≤ 2^n := by
    calc
      _ = (2:ℝ)^3 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hn
  have h : 1 ≤ (admissible n).card := by
    exact_mod_cast (show (1:ℝ) ≤ (admissible n).card by linarith)
  rw [nonzero_admissible_card,Nat.cast_sub h,Nat.cast_one]
  linarith

def variance (g : Population) (u : ℝ) (n : ℕ) : ℝ :=
  (∑ h ∈ nonzeroAdmissible n, (ratioError g u n h)^2)/(nonzeroAdmissible n).card

theorem variance_bound (g : Population) {u : ℝ} (hu : 1<u) (hn : 3≤n)
    {v : ℝ}
    (a : (∑ h : Digits n, (shiftError g u n h)^2)/(2:ℝ)^n ≤ v)
    (d : (∑ h : Digits n, (shiftError .rough u n h)^2)/(2:ℝ)^n ≤ v)
    (p : (∑ h ∈ nonzeroAdmissible n, (pairError n h)^2)/(2:ℝ)^n ≤ v) :
    variance g u n ≤ 11664*v := by
  have hv : 0 ≤ v := le_trans (by positivity) p
  have L := slice_card hn
  have cp := lt_of_lt_of_le (by positivity : (0:ℝ)<2^n/8) L
  have sub (w : Population) :
      (∑ h ∈ nonzeroAdmissible n, (shiftError w u n h)^2) ≤
      ∑ h : Digits n, (shiftError w u n h)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have v1 := (sub g).trans ((div_le_iff₀ (by positivity : (0:ℝ)<2^n)).mp a)
  have v2 := (sub .rough).trans ((div_le_iff₀ (by positivity : (0:ℝ)<2^n)).mp d)
  have v3 := (div_le_iff₀ (by positivity : (0:ℝ)<2^n)).mp p
  unfold variance
  rw [div_le_iff₀ cp]
  apply (sum_le_sum (fun h hh => pointwise g hu (by omega : 0<n) hh)).trans
  rw [← mul_sum,sum_add_distrib,sum_add_distrib]
  linarith only [v1,v2,v3,mul_le_mul_of_nonneg_left L hv]

attribute [local instance] fintypeMonicDegK
private theorem monic_sum {K : Type*} [Field K] [Fintype K] [CharP K 2] (m : ℕ)
    (v : K[X] → ℝ) :
    ∑ F ∈ Part53FixedRoughBinPrime.monics m, v F =
      ∑ F : MonicDegK K m, v F.val := by
  rw [Part53FixedRoughBinPrime.monics, sum_image (by
    intro a _ b _ he
    exact Subtype.ext he)]

theorem centered_of_total {W : B[X] → ℝ} {m : ℝ} (hn : 0<n)
    (h : ∑ F ∈ Part53FixedRoughBinPrime.monics n, W F = m) :
    ∑ x, ExtensionTransfer.residual n W (m/(Iq B n:ℝ)) x = 0 := by
  have reindex : ∑ x : Digits n, W (monicOf x).val = m := by
    rw [monic_sum] at h
    refine Eq.trans ?_ h
    let _ : Fintype (MonicDegK B n) := fintypeMonicDegK B n
    refine Finset.sum_bij (fun x _ => monicEquiv n x) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · exact fun _ _ _ _ hh => (monicEquiv n).injective hh
    · exact fun x _ => ⟨(monicEquiv n).symm x, mem_univ _, (monicEquiv n).apply_symm_apply _⟩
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
  unfold ExtensionTransfer.residual
  rw [sum_sub_distrib,← mul_sum,reindex,ct,div_mul_cancel₀ _ (primes_pos hn).ne',sub_self]

theorem mass_centered (g : Population) (u : ℝ) (hn : 0<n) :
    ∑ x, ExtensionTransfer.residual n (layerWeight g u n) (factor g u n) x = 0 := by
  apply centered_of_total hn
  unfold mass total roughMonics
  rw [sum_filter]
  rfl

theorem layer_transfer {u η : ℝ} (hη : η < 1/2) (hηu : η < 2/u) (K : ℕ)
    (g : Population)
    (H : ∀ᶠ n : ℕ in atTop, TransferInputs n (layerWeight g u n) (factor g u n) u ((n:ℝ)^K)) :
    ∀ᶠ n : ℕ in atTop, (∑ h : Digits n, (shiftError g u n h)^2)/(2:ℝ)^n ≤
      ((2:ℝ)^(-η))^n := by
  filter_upwards [transfer_exponential hη hηu K (layerWeight g u) (factor g u) H] with n hv
  refine le_trans (le_of_eq ?_) hv
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  unfold shiftError ExtensionTransfer.shiftError scaled scaledPairs
  ring

theorem ratio_transfer {u η : ℝ} (hu : 1<u) (hη : η < 1/2) (hηu : η < 2/u) (K : ℕ)
    (g : Population)
    (H : ∀ g : Population, ∀ᶠ n : ℕ in atTop,
      TransferInputs n (layerWeight g u n) (factor g u n) u ((n:ℝ)^K))
    (P : ∀ᶠ n : ℕ in atTop,
      (∑ h ∈ nonzeroAdmissible n, (pairError n h)^2)/(2:ℝ)^n ≤ ((2:ℝ)^(-η))^n) :
    ∀ᶠ n : ℕ in atTop, variance g u n ≤ 11664*((2:ℝ)^(-η))^n := by
  filter_upwards [layer_transfer hη hηu K g (H g), layer_transfer hη hηu K .rough (H .rough),
      P, eventually_ge_atTop (3:ℕ)] with n hs hd hp hn
  exact variance_bound g hu hn hs hd hp

end
end SuperPolyChar2.ExtensionRatio
