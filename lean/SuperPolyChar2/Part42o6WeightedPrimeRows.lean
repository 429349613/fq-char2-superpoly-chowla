import SuperPolyChar2.Part42o4SparsePrimeRates
import SuperPolyChar2.Part42oaFieldSparse

/-! # Complex weights on prime pairs with the sparse diagonal estimate -/
namespace SuperPolyChar2.Part42o
open Polynomial Finset Filter Char2Chowla.Part27a1 Part39a Part42q Part42r
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

noncomputable def weightedPrimeMean (f : K[X]→ℤ) (h : K[X]) (A B : ℕ) (α β : K[X]→ℂ) : ℂ :=
  (∑ P∈monicIrredFinsetK K A, α P * ∑ Q∈monicIrredFinsetK K B, β Q*((f (Q*P+h):ℤ):ℂ))/
     ((Iq K A:ℂ)*(Iq K B:ℂ))

private noncomputable def rowEnvelope (f : K[X]→ℤ) (h : K[X]) (B : ℕ) (b : K[X]→ℝ) (x : K[X]) : ℝ :=
  ∑ Q∈monicIrredFinsetK K B,b Q*(f (Q*x+h):ℝ)

private noncomputable def signedKernel (f : K[X]→ℤ) (h : K[X]) (B : ℕ) (β : K[X]→ℝ)
    (a b : K[X]) : ℝ :=
  (if rowEnvelope f h B β a < 0 then -1 else 1)*β b*(f (b*a+h):ℝ)

private theorem signedKernel_row (f : K[X]→ℤ) (h : K[X]) (B : ℕ) (β : K[X]→ℝ) (a : K[X]) :
    (∑ b∈monicIrredFinsetK K B,signedKernel f h B β a b)=|rowEnvelope f h B β a| := by
  simp only [signedKernel,mul_assoc,←mul_sum]
  split_ifs with hv
  · rw [abs_of_neg hv,neg_one_mul];rfl
  · rw [abs_of_nonneg (le_of_not_gt hv),one_mul];rfl

private theorem signedKernel_bounded (f : K[X]→ℤ) (hf : ∀a, |f a|≤1) (h : K[X]) (B : ℕ)
    (β : K[X]→ℝ) (hb : ∀a, |β a|≤1) (a b : K[X]) : |signedKernel f h B β a b|≤1 := by
  have h := mul_le_mul (hb b) (show |(f (b*a+h):ℝ)|≤1 by exact_mod_cast hf _) (abs_nonneg _) zero_le_one
  unfold signedKernel
  split <;> simpa only [neg_one_mul,one_mul,abs_mul,abs_neg] using h

private theorem signedKernel_gram {A B : ℕ} (f : K[X]→ℤ) (h : K[X]) (β : K[X]→ℝ) (hb : ∀a,|β a|≤1)
    (i j : MonicDegK K B) :
    |wAvg (fun a : MonicDegK K A => signedKernel f h B β a.1 i.1 * signedKernel f h B β a.1 j.1)| ≤
    |wAvg (fun a : MonicDegK K A => (f (i.1*a.1+h):ℝ)*(f (j.1*a.1+h):ℝ))| := by
  have hp (a : MonicDegK K A) : signedKernel f h B β a.1 i.1 * signedKernel f h B β a.1 j.1 =
      (β i.1*β j.1)*((f (i.1*a.1+h):ℝ)*(f (j.1*a.1+h):ℝ)) := by
    unfold signedKernel
    split <;> ring
  simp_rw [hp]
  rw [wAvg,wAvg,←Finset.mul_sum,mul_div_assoc,abs_mul,abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  simpa only [one_mul] using mul_le_mul (hb i.1) (hb j.1) (abs_nonneg _) zero_le_one

private theorem weightedPrimeMean_le_components (f : K[X]→ℤ) (h : K[X]) (A B : ℕ) (α β : K[X]→ℂ)
    (ha : ∀a, ‖α a‖≤1) :
    ‖weightedPrimeMean f h A B α β‖ ≤
    |primeKernelMean (signedKernel f h B (fun b => (β b).re)) A B|+
    |primeKernelMean (signedKernel f h B (fun b => (β b).im)) A B| := by
  let row a := ∑ Q∈monicIrredFinsetK K B, β Q*((f (Q*a+h):ℤ):ℂ)
  let denom : ℝ := (Iq K A:ℝ)*(Iq K B:ℝ)
  have hD : 0≤denom := by dsimp [denom]; positivity
  have hbound (a : K[X]) : ‖α a*row a‖ ≤ |rowEnvelope f h B (fun b => (β b).re) a|+
      |rowEnvelope f h B (fun b => (β b).im) a| := by
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (ha a)).trans
    have he := Complex.norm_le_abs_re_add_abs_im (row a)
    simpa only [row,rowEnvelope,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
      Complex.intCast_re,Complex.intCast_im,mul_zero,sub_zero,zero_add] using he
  unfold weightedPrimeMean primeKernelMean
  simp_rw [signedKernel_row]
  rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  change _/denom ≤ |_/denom| + |_/denom|
  rw [abs_div,abs_div,abs_of_nonneg hD,←add_div]
  apply div_le_div_of_nonneg_right _ hD
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (fun a _ => hbound a)).trans
  rw [sum_add_distrib,abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _),
    abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)]

private abbrev F := ZMod 2

theorem field_weightedPrimeMean_narrow [CharP K 2] (f : K[X]→ℤ) (hf : ∀a, |f a|≤1)
    {C : ℝ} (hC : 0<C) (H : Part42u.NarrowPairEstimateFor f C 40000) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B → 20*B≤n →
      ∀ h : K[X], Part42u.lowOrUpper n A B h → ∀ α β : K[X]→ℂ,
      (∀ a, ‖α a‖≤1) → (∀ b, ‖β b‖≤1) →
      ‖weightedPrimeMean f h A B α β‖ ≤ 2*(2*Real.sqrt ((A:ℝ)*B)/Real.sqrt ((qK K:ℝ)^B)+(qK K:ℝ)^(-c*n)) := by
  obtain ⟨c,hc,hw⟩ := field_primeKernelMean_sparse_of_pairs f hC H
  refine ⟨c,hc,?_⟩
  filter_upwards [hw] with n hn A B hB hs h hh α β ha hb
  have comp (b : K[X]→ℝ) (hb' : ∀ y, |b y|≤1) :=
    hn A B hB hs h hh (signedKernel f h B b) (signedKernel_bounded f hf h B b hb')
      (signedKernel_gram f h b hb')
  have he := add_le_add (comp (fun b => (β b).re) (fun b => (Complex.abs_re_le_norm _).trans (hb b)))
      (comp (fun b => (β b).im) (fun b => (Complex.abs_im_le_norm _).trans (hb b)))
  rw [two_mul]
  exact (weightedPrimeMean_le_components f h A B α β ha).trans he

theorem weightedPrimeMean_narrow (f : F[X]→ℤ) (hf : ∀a, |f a|≤1)
    {C : ℝ} (hC : 0<C) (H : NarrowPairEstimateFor f C 40000) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B → 20*B≤n →
      ∀ h : F[X], binaryHeight n A B h → ∀ α β : F[X]→ℂ,
      (∀ a, ‖α a‖≤1) → (∀ b, ‖β b‖≤1) →
      ‖weightedPrimeMean f h A B α β‖ ≤ 2*(2*Real.sqrt ((A:ℝ)*B)/Real.sqrt ((2:ℝ)^B)+(2:ℝ)^(-c*n)) := by
  have hp : Part42u.NarrowPairEstimateFor f C 40000 := by
    simpa only [Part42u.NarrowPairEstimateFor,Part42r.NarrowPairEstimateFor,
      show qK F=2 by decide,Nat.cast_ofNat] using H
  have hh := field_weightedPrimeMean_narrow f hf hC hp
  simpa only [Part42u.lowOrUpper,binaryHeight,show qK F=2 by decide,Nat.cast_ofNat] using hh

end SuperPolyChar2.Part42o
