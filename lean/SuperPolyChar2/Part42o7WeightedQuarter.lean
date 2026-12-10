import SuperPolyChar2.Part42o6WeightedPrimeRows
import SuperPolyChar2.Part42o5QuarterPrimeRates

/-! # Prime-normalized rectangular complex weights on the full quarter band -/
namespace SuperPolyChar2.Part42o
open Finset Filter Polynomial Char2Chowla.Part27a1 Part39s Part40d Part42q Part42r Part42x
open scoped Classical Topology
private abbrev F := ZMod 2
variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance complexPrimeMonic (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

omit [Fintype K] in
noncomputable def restrictPrime (α : K[X]→ℂ) (x : K[X]) : ℂ :=
  if Irreducible x then α x else 0

private theorem restrict_sum (n : ℕ) (α γ : K[X]→ℂ) :
    (∑ x : MonicDegK K n, restrictPrime α x.1 * γ x.1) =
      ∑ p∈monicIrredFinsetK K n,α p*γ p := by
  rw [←primeRows_sum n (fun p => α p*γ p),primeRows,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : Irreducible x.1 <;> simp [restrictPrime,hx]

omit [Fintype K] in
theorem restrict_norm (α : K[X]→ℂ) (ha : ∀a,‖α a‖≤1) (x : K[X]) :
    ‖restrictPrime α x‖≤1 := by unfold restrictPrime;split <;> simp [ha]

theorem weightedPrimeMean_full_cost [CharP K 2] (f : K[X]→ℤ) (h : K[X]) (A B : ℕ) (α β : K[X]→ℂ)
    (hA : 1≤A) (hB : 1≤B) :
    ‖weightedPrimeMean f h A B α β‖ ≤ (4*(A:ℝ)*B)*
      ‖weightedShift f h A B (restrictPrime α) (restrictPrime β)‖ := by
  let S := ∑ P∈monicIrredFinsetK K A, α P * ∑ Q∈monicIrredFinsetK K B,β Q*(f (Q*P+h):ℂ)
  have hn : weightedShift f h A B (restrictPrime α) (restrictPrime β) =
      S/((qK K:ℂ)^A*(qK K:ℂ)^B) := by
    rw [weightedShift,complex_bilinear_eq_sum,card_monicDegK,card_monicDegK,Nat.cast_pow,Nat.cast_pow]
    simp only [mul_assoc,← Finset.mul_sum,Complex.ofReal_intCast]
    congr 1
    have hs (P : K[X]) := restrict_sum B β (fun Q => (f (Q*P+h):ℂ))
    simp_rw [hs]
    exact restrict_sum A α (fun P => ∑ Q∈monicIrredFinsetK K B,β Q*(f (Q*P+h):ℂ))
  have hpA := Iq_lower_bound (K:=K) hA
  have hpB := Iq_lower_bound (K:=K) hB
  have posI {n : ℕ} (h : (qK K)^n≤2*(n*Iq K n)) : 0<(Iq K n:ℝ) := by
    have hz : 0<Iq K n := by
      by_contra! hh
      rw [Nat.eq_zero_of_le_zero hh,mul_zero,mul_zero] at h
      exact (Nat.pow_pos (show 0<qK K from qK_pos)).not_ge h
    exact_mod_cast hz
  have hx := posI hpA
  have hy := posI hpB
  have ha : (qK K:ℝ)^A ≤ 2*((A:ℝ)*(Iq K A:ℝ)) := by exact_mod_cast hpA
  have hb : (qK K:ℝ)^B ≤ 2*((B:ℝ)*(Iq K B:ℝ)) := by exact_mod_cast hpB
  have hq₀ : 0<(qK K:ℝ) := qK_cast_pos
  have hprod := mul_le_mul ha hb (by positivity) (by positivity)
  rw [hn,norm_div,norm_mul,norm_pow,norm_pow,Complex.norm_natCast]
  change ‖S/((Iq K A:ℂ)*(Iq K B:ℂ))‖ ≤ _
  rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,←mul_div_assoc,
    div_le_div_iff₀ (mul_pos hx hy) (by positivity)]
  have hh := mul_le_mul_of_nonneg_left hprod (norm_nonneg S)
  nlinarith only [hh]

def WeightedSparseQuarter (f : F[X]→ℤ) (ε : ℝ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B → (B:ℝ)≤(1/4-ε)*n →
    ∀ h : F[X], binaryHeight n A B h → ∀ α β : F[X]→ℂ, (∀ a,‖α a‖≤1) → (∀ b,‖β b‖≤1) →
    ‖weightedPrimeMean f h A B α β‖ ≤
      2*(2*Real.sqrt ((A:ℝ)*B)/Real.sqrt ((2:ℝ)^B)+(2:ℝ)^(-c*n))

theorem weighted_sparse_quarter_of_pairs {f : F[X]→ℤ} {C ε : ℝ}
    (hf : ∀ z, |f z|≤1) (hC : 0<C) (hp : NarrowPairEstimateFor f C 40000)
    (hq : QuarterEstimate f ε) : WeightedSparseQuarter f ε := by
  obtain ⟨a,ha,Hn⟩ := weightedPrimeMean_narrow f hf hC hp
  obtain ⟨b,hb,Hw⟩ := hq
  let u := min b (1/40)
  have hu : 0<u := lt_min hb (by norm_num)
  let c := min a (u/2)
  have hc : 0<c := lt_min ha (half_pos hu)
  refine ⟨c,hc,?_⟩
  filter_upwards [Hn,Hw,Part41k.absorb_q_polynomial (by norm_num : 1<(2:ℝ))
    ((min_le_right a (u/2)).trans_lt (half_lt_self hu)) (by norm_num : (0:ℝ)<8) 2]
    with n hn hw he A B hA hB hband h hh α β ha' hb'
  have lepow {v w : ℝ} (hv : v≤w) : (2:ℝ)^(-w*n)≤(2:ℝ)^(-v*n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (neg_le_neg hv) (Nat.cast_nonneg _))
  by_cases hs : 20*B≤n
  · exact (hn A B hB hs h hh α β ha' hb').trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (lepow (min_le_left ..))) (by norm_num))
  · have hsum : A+B≤n := by rcases hh with ⟨_,_,hE⟩|⟨_,_,hE⟩ <;> omega
    have hBn : (n:ℝ)≤20*B := by exact_mod_cast (by omega : n≤20*B)
    have hUn : u*n ≤ B/2 := by
      have hh := mul_le_mul_of_nonneg_right (min_le_right b (1/40)) (Nat.cast_nonneg (α:=ℝ) n)
      dsimp [u];linarith
    have hd := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (show -(B:ℝ)/2≤ -u*n by linarith)
    have hx := hw A B hB hband h hh (restrictPrime α) (restrictPrime β) (restrict_norm α ha') (restrict_norm β hb')
    have hrow := hx.trans (add_le_add hd (lepow (min_le_left b (1/40))))
    have hs' := (weightedPrimeMean_full_cost f h A B α β hA hB).trans (mul_le_mul_of_nonneg_left hrow (by positivity))
    have hn' : (A:ℝ)*B ≤ (n:ℝ)^2 := by
      rw [sq]; exact mul_le_mul (by exact_mod_cast (show A≤n by omega)) (by exact_mod_cast (show B≤n by omega)) (by positivity) (by positivity)
    have hsc := mul_le_mul_of_nonneg_right hn' (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) (-u*n))
    have hconv : ‖weightedPrimeMean f h A B α β‖ ≤ (2:ℝ)^(-c*n) :=
      (hs'.trans (by nlinarith only [hsc] : _ ≤ 8*(n:ℝ)^2*(2:ℝ)^(-u*n))).trans he
    apply hconv.trans
    have hd₀ : 0 ≤ 2*Real.sqrt ((A:ℝ)*B)/Real.sqrt ((2:ℝ)^B) := by positivity
    linarith only [hd₀,Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) (-c*n)]

theorem weightedPrimeMean_quarter_mobius {ε : ℝ} (hε : 0<ε) : WeightedSparseQuarter muK ε :=
  weighted_sparse_quarter_of_pairs abs_muK_le_one (by norm_num : (0:ℝ)<5300)
    (narrow_mobius_pairs 40000 (by decide)) (mobius_quarter_band hε)

theorem weightedPrimeMean_quarter_liouville {ε : ℝ} (hε : 0<ε) : WeightedSparseQuarter lambdaK ε := by
  apply weighted_sparse_quarter_of_pairs _ (by norm_num : (0:ℝ)<5324)
    (Part42z.narrow_liouville_pairs 40000 (by decide)) (liouville_quarter_band hε)
  intro z;unfold lambdaK;split_ifs <;> simp [abs_pow]

/-- All complex weights of modulus at most one share the same logarithmic threshold. -/
theorem weightedPrimeMean_quarter_log {f : F[X]→ℤ} {ε τ : ℝ} (hτ : 0<τ) (H : WeightedSparseQuarter f ε) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B →
      (1+τ)*Real.log n≤Real.log 2*B → (B:ℝ)≤(1/4-ε)*n →
      ∀ h : F[X], binaryHeight n A B h → ∀ α β : F[X]→ℂ, (∀ a,‖α a‖≤1) → (∀ b,‖β b‖≤1) →
      ‖weightedPrimeMean f h A B α β‖ ≤ C*(2:ℝ)^(-(τ/(4*(1+τ)))*B)+2*(2:ℝ)^(-c*n) := by
  obtain ⟨c,hc,hw⟩ := H
  let u := τ/(4*(1+τ))
  refine ⟨c,2*(2/(u*Real.log 2)),hc,by dsimp [u];positivity [Real.log_pos (by norm_num : (1:ℝ)<2)],?_⟩
  filter_upwards [hw,eventually_ge_atTop 1] with n hn hn1 A B hA hB hlog hband h hh α β ha hb
  have hAn : A≤n := by rcases hh with ⟨_,_,hE⟩|⟨_,_,hE⟩ <;> omega
  have he := add_le_add (sampling_diagonal_log hτ hn1 hAn hB hlog) (le_refl ((2:ℝ)^(-c*n)))
  apply (hn A B hA hB hband h hh α β ha hb).trans
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤2)).trans_eq (by dsimp [u];ring)

end SuperPolyChar2.Part42o
