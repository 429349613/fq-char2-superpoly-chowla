import SuperPolyChar2.Part42o4SparsePrimeRates
import SuperPolyChar2.Part42xQuarterBand
import SuperPolyChar2.Part42x2QuarterLiouville

/-! # The prime-normalized estimate and the logarithmic short-side threshold -/
namespace SuperPolyChar2.Part42o
open Polynomial Filter Char2Chowla.Part27a1 Part42q Part42x
open scoped Topology
private abbrev F := ZMod 2

def SparseQuarter (f : F[X]→ℤ) (ε : ℝ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B →
    (B:ℝ)≤(1/4-ε)*n → ∀ h : F[X], binaryHeight n A B h →
    |primePairMean f h A B| ≤ 2*Real.sqrt ((A:ℝ)*B)/Real.sqrt ((2:ℝ)^B)+(2:ℝ)^(-c*n)

private theorem sparse_quarter_of_branches {f : F[X]→ℤ} {ε : ℝ}
    (narrow : ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B → 20*B≤n →
      ∀ h : F[X], binaryHeight n A B h →
      |primePairMean f h A B|≤2*Real.sqrt ((A:ℝ)*B)/Real.sqrt ((2:ℝ)^B)+(2:ℝ)^(-c*n))
    (wide : ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B →
      (1/20:ℝ)*n≤B → (B:ℝ)≤(1/4-ε)*n → ∀ h : F[X],binaryHeight n A B h →
      |primePairMean f h A B|≤C*Real.exp (-c*n)) :
    SparseQuarter f ε := by
  obtain ⟨a,ha,hn⟩ := narrow
  obtain ⟨u,C,hu,hC,hw⟩ := wide
  let t := u/Real.log 2
  let c := min a (t/2)
  have ht : 0<t := div_pos hu (Real.log_pos (by norm_num))
  have hc : 0<c := lt_min ha (half_pos ht)
  have hct : c<t := (min_le_right ..).trans_lt (half_lt_self ht)
  refine ⟨c,hc,?_⟩
  filter_upwards [hn,hw,Part41k.absorb_q_polynomial (by norm_num : 1<(2:ℝ)) hct hC 0]
    with n Hn Hw Hc A B hA hB hband h hh
  by_cases he : 20*B≤n
  · exact (Hn A B hB he h hh).trans (add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (Nat.cast_nonneg _))))
  · have hge : (n:ℝ)≤20*B := by exact_mod_cast (by omega : n≤20*B)
    have hx := Hw A B hA hB (by linarith) hband h hh
    have heq : Real.exp (-u*n)=(2:ℝ)^(-t*n) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
      dsimp [t];congr 1;field_simp
    rw [heq] at hx
    exact (hx.trans (by simpa only [pow_zero,mul_one] using Hc)).trans
      (le_add_of_nonneg_left (by positivity))

theorem primePairMean_quarter_mobius {ε : ℝ} (hε : 0<ε) : SparseQuarter muK ε :=
  sparse_quarter_of_branches primePairMean_sparse_mobius
    (prime_pair_mobius_quarter_band hε (by norm_num : (0:ℝ)<1/20))

theorem primePairMean_quarter_liouville {ε : ℝ} (hε : 0<ε) : SparseQuarter lambdaK ε :=
  sparse_quarter_of_branches primePairMean_sparse_liouville
    (prime_pair_liouville_quarter_band hε (by norm_num : (0:ℝ)<1/20))

/-- Above (1+τ)log₂(n), the prime-sampling diagonal itself decays exponentially
in the short degree. The constant is independent of both input degrees. -/
theorem sampling_diagonal_log {τ : ℝ} (hτ : 0<τ) {n A B : ℕ} (hn : 0<n) (ha : A≤n) (hb : 1≤B)
    (hlog : (1+τ)*Real.log n≤Real.log 2*B) :
    let u := τ/(4*(1+τ))
    2*Real.sqrt ((A:ℝ)*B)/Real.sqrt ((2:ℝ)^B) ≤
      (2/(u*Real.log 2))*(2:ℝ)^(-u*B) := by
  intro u
  have hl := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hp : 0<1+τ := by linarith
  have hu : 0<u := by dsimp [u];positivity
  have hs : Real.sqrt (A:ℝ)≤(2:ℝ)^((B:ℝ)/(2*(1+τ))) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [←Real.rpow_natCast _ 2,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    have he : (B:ℝ)/(2*(1+τ))* ((2:ℕ):ℝ)=B/(1+τ) := by field_simp;ring
    rw [he,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    apply (show (A:ℝ)≤n by exact_mod_cast ha).trans
    rw [← Real.exp_log (by exact_mod_cast hn : 0<(n:ℝ))]
    apply Real.exp_le_exp.mpr
    rw [←mul_div_assoc,le_div_iff₀ hp]
    linarith
  have hbp : 1≤(B:ℝ) := by exact_mod_cast hb
  have hsb : Real.sqrt (B:ℝ) ≤ 1/(u*Real.log 2)*(2:ℝ)^(u*B) := by
    have hlin := Real.add_one_le_exp (Real.log 2*(u*B))
    have hsq : Real.sqrt (B:ℝ)≤B := Real.sqrt_le_iff.mpr ⟨by positivity, by
      nlinarith only [mul_le_mul_of_nonneg_right hbp (Nat.cast_nonneg (α:=ℝ) B)]⟩
    apply hsq.trans
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (mul_pos hu hl),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hlin,show (B:ℝ)*(u*Real.log 2)=Real.log 2*(u*B) by ring]
  rw [div_eq_mul_one_div,Part41k.inv_sqrt_nat_pow (2:ℝ) (by norm_num),Real.sqrt_mul (Nat.cast_nonneg (α:=ℝ) A)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hs hsb
    (Real.sqrt_nonneg _) (by positivity)) (by norm_num : 0≤(2:ℝ))) (by positivity)).trans_eq
  have hcombine : (2:ℝ)^((B:ℝ)/(2*(1+τ)))*(2:ℝ)^(u*B)*(2:ℝ)^(-(B:ℝ)/2)=(2:ℝ)^(-u*B) := by
    rw [←Real.rpow_add (by norm_num : (0:ℝ)<2),←Real.rpow_add (by norm_num : (0:ℝ)<2)]
    dsimp only [u];congr 1;field_simp;ring
  rw [←hcombine]
  ring

def LogQuarter (f : F[X]→ℤ) (ε τ : ℝ) : Prop :=
  ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B →
    (1+τ)*Real.log n ≤ Real.log 2*B → (B:ℝ)≤(1/4-ε)*n → ∀ h : F[X], binaryHeight n A B h →
    |primePairMean f h A B| ≤ C*(2:ℝ)^(-(τ/(4*(1+τ)))*B)+(2:ℝ)^(-c*n)

theorem logarithmic_of_sparse {f : F[X]→ℤ} {ε τ : ℝ} (hτ : 0<τ) (h : SparseQuarter f ε) :
    LogQuarter f ε τ := by
  obtain ⟨c,hc,H⟩ := h
  refine ⟨c,2/((τ/(4*(1+τ)))*Real.log 2),hc,by positivity [Real.log_pos (by norm_num : (1:ℝ)<2)],?_⟩
  filter_upwards [H,eventually_ge_atTop 1] with n hn hn1 A B hA hB hlog hband h hh
  have ha : A≤n := by rcases hh with ⟨_,_,hE⟩|⟨_,_,hE⟩ <;> omega
  exact (hn A B hA hB hband h hh).trans (add_le_add (sampling_diagonal_log hτ hn1 ha hB hlog) le_rfl)

theorem primePairMean_log_mobius {ε τ : ℝ} (hε : 0<ε) (hτ : 0<τ) : LogQuarter muK ε τ :=
  logarithmic_of_sparse hτ (primePairMean_quarter_mobius hε)

theorem primePairMean_log_liouville {ε τ : ℝ} (hε : 0<ε) (hτ : 0<τ) : LogQuarter lambdaK ε τ :=
  logarithmic_of_sparse hτ (primePairMean_quarter_liouville hε)

end SuperPolyChar2.Part42o
