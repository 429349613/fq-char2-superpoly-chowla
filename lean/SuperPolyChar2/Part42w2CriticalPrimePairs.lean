import SuperPolyChar2.Part42wSameDegree
import SuperPolyChar2.Part42zNarrowLiouville
import SuperPolyChar2.Part42o2LogPrimeSampling

/-! # Liouville and prime-pair averages at the critical shift height -/
namespace SuperPolyChar2.Part42w

open Polynomial Filter Char2Chowla.Part27a1 SuperPolyChar2.Part40f SuperPolyChar2.Part42o
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem same_degree_liouville : ThroughSameDegree (lambdaK (K:=K)) 30001 := by
  apply through_same_degree_of_strict (p:=30000) (by decide)
    (fun x => by unfold lambdaK; split_ifs <;> simp [abs_pow]) (fun _ hu x => lambdaK_C_mul hu x)
  obtain ⟨u,C,hu,hC,H⟩ := Part42z.affine_pair_lower_exponential (K:=K)
  exact ⟨C,u,hC,hu,H⟩

/-- The height includes every shift at which the leading coefficients can cancel. -/
def SamplingBound (f : K[X] → ℤ) (p : ℕ) (height : ℕ := 0) : Prop :=
  ∃ C c : ℝ,0<C ∧ 0<c ∧ ∀ᶠ A : ℕ in atTop, ∀ B ≤ A/p,
    ∀ h : K[X], h≠0 → h.natDegree≤A+B+height → qWeightBound f h A B C c

theorem sampling_bound_of_same {f : K[X] → ℤ} {p height : ℕ} (H : LayerEstimate f p height) :
    SamplingBound f p height := by
  obtain ⟨C,u,hC,hu,H⟩ := H
  let q : ℝ := qK K
  have hq : 1<q := by dsimp [q]; exact_mod_cast two_le_qK (K:=K)
  have hl := Real.log_pos hq
  let c := u/(2*Real.log q)
  have hc : 0<c := div_pos hu (by positivity)
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [H] with A hA B hB h h₀ hd α β ha hb
  have Hα (x) : ‖(α x:ℂ)‖≤1 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using ha x
  have Hβ (x) : ‖(β x:ℂ)‖≤1 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb x
  have hx := hA B hB h h₀ hd _ _ Hα Hβ
  have he : Part40e.layerShiftSum f h A B (fun x => (α x:ℂ)) (fun y => (β y:ℂ))
      = (realWeightedShift f h A B α β:ℂ) := by
    simp only [Part40e.layerShiftSum,realWeightedShift,Complex.ofReal_div,Complex.ofReal_sum,
      Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_intCast]
  rw [he,Complex.norm_real,Real.norm_eq_abs,Part41k.inv_sqrt_nat_pow _ (zero_lt_one.trans hq)] at hx
  apply hx.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hC.le)
  change Real.exp (-u*(A:ℝ)) ≤ q^(-c*((A:ℝ)+B))
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hq)]
  apply Real.exp_le_exp.mpr
  have hBA : (B:ℝ)≤A := by exact_mod_cast hB.trans (Nat.div_le_self ..)
  have he' : c*(2*Real.log q)=u := div_mul_cancel₀ u (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left hBA (mul_nonneg hc.le hl.le),
    congrArg (fun t : ℝ => t*A) he']

theorem mobius_sampling_bound : SamplingBound (muK (K:=K)) 18005 :=
  sampling_bound_of_same same_degree_mobius

theorem liouville_sampling_bound : SamplingBound (lambdaK (K:=K)) 30001 :=
  sampling_bound_of_same same_degree_liouville

/-- On each fixed proportional band, both normalizations give a true exponent. -/
def PrimeLinear (f : K[X]→ℤ) (p : ℕ) (height : ℕ := 0) : Prop :=
  ∀ θ : ℝ, 0<θ → ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ᶠ A : ℕ in atTop, ∀ B ≤ A/p,
    θ*((A:ℝ)+B)≤B → ∀ h : K[X], h≠0 → h.natDegree≤A+B+height →
      |primePairMean f h A B|≤C*Real.exp (-c*((A:ℝ)+B))

theorem prime_linear_of_sampling {f : K[X]→ℤ} {p height : ℕ} (H : SamplingBound f p height) :
    PrimeLinear f p height := by
  intro θ hθ
  obtain ⟨C,c,hC,hc,H⟩ := H
  let q : ℝ := qK K
  have hq : 1<q := by dsimp [q]; exact_mod_cast two_le_qK (K:=K)
  have hl := Real.log_pos hq
  let δ := min ((Real.log q/2)*θ) (c*Real.log q)/2
  have hδ : 0<δ := half_pos (lt_min (mul_pos (half_pos hl) hθ) (mul_pos hc hl))
  refine ⟨16*C/δ^2,δ,by positivity,hδ,?_⟩
  filter_upwards [H,eventually_ge_atTop 1] with A hA ha B hB hband h h₀ hd
  have hA' : 0<(A:ℝ) := by exact_mod_cast (by omega : 0<A)
  have hb : 1≤B := by
    have hpos : 0<(B:ℝ) := (mul_pos hθ (by positivity)).trans_le hband
    exact_mod_cast hpos
  apply primePairMean_linear_band ha hb hC.le (half_pos hl) (mul_pos hc hl) hθ hband
  intro α β ha' hb'
  have he := hA B hB h h₀ hd α β ha' hb'
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hq),Real.rpow_def_of_pos (zero_lt_one.trans hq)] at he
  convert! he using 3 <;> ring

theorem prime_mobius_critical_linear : PrimeLinear (muK (K:=K)) 18005 :=
  prime_linear_of_sampling mobius_sampling_bound

theorem prime_liouville_critical_linear : PrimeLinear (lambdaK (K:=K)) 30001 :=
  prime_linear_of_sampling liouville_sampling_bound

end SuperPolyChar2.Part42w
