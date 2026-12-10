import SuperPolyChar2.Part42w4AffineLiouville
import SuperPolyChar2.Part42w2CriticalPrimePairs

/-! # Uniform complex and prime-pair estimates throughout the natural height window -/
namespace SuperPolyChar2.Part42w
open Polynomial Finset Filter Char2Chowla.Part27a1
open Part39a Part39s Part40a Part40d Part40f Part42o
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

omit [CharP K 2] in
private theorem layer_eq_weighted (f : K[X]→ℤ) (h : K[X]) (A B : ℕ) (α β : K[X]→ℂ) :
    Part40e.layerShiftSum f h A B α β=weightedShift f h A B α β := by
  unfold Part40e.layerShiftSum weightedShift
  rw [complex_bilinear_eq_sum]
  simp only [Complex.ofReal_intCast,card_monicDegK,Nat.cast_pow]

/-- Both low shifts and monic upper shifts have diagonal coefficient one.
This statement treats the two height regimes before the critical output strata. -/
theorem sharp_shaped_typeII {f : K[X]→ℤ} {p : ℕ} (hf : ∀ x,|f x|≤1) (H : ShapePair f p) :
    ∃ C c : ℝ,0<C ∧ 0<c ∧ ∀ᶠ A : ℕ in atTop, ∀ B≤A/p, ∀ h : K[X],h≠0 →
      (h.natDegree<A+B ∨ (h.Monic ∧ h.natDegree=A+B+1)) → ∀ α β : K[X]→ℂ,
      (∀ a,‖α a‖≤1) → (∀ b,‖β b‖≤1) → ‖weightedShift f h A B α β‖ ≤
      1/Real.sqrt ((qK K:ℝ)^B)+C*Real.exp (-c*A) := by
  obtain ⟨C,u,hC,hu,H⟩ := H
  let domain (A B : ℕ) (h : K[X]) := B≤A/p ∧ h≠0 ∧
    (h.natDegree<A+B ∨ (h.Monic ∧ h.natDegree=A+B+1))
  have hdom {A B : ℕ} {h : K[X]} (hd : domain A B h) : h≠0 ∧ h.natDegree≤2*A+2 := by
    have hBA := hd.1.trans (Nat.div_le_self ..)
    exact ⟨hd.2.1,by rcases hd.2.2 with lo|hi;omega;have := hi.2;omega⟩
  obtain ⟨v,hv,H'⟩ := Part42r.true_typeII_of_retained (K:=K) f hf 1 (by decide)
    domain hdom hu hC.le (by
      filter_upwards [H] with A hA B h hh b j hne _ _
      let m : Fin 2 → K[X] := ![b.1,j.1]
      have hm (i) : (m i).Monic := by fin_cases i;exact b.2.1;exact j.2.1
      have hmd (i) : (m i).natDegree=B := by fin_cases i;exact b.2.2;exact j.2.2
      have det : m 1*h+m 0*h≠0 := by
        rw [←add_mul]
        exact mul_ne_zero (fun hz => hne (Subtype.ext (add_eq_zero_iff_eq_polyK.mp hz).symm)) hh.2.1
      have shape : RowShape A m (fun _ => h) := by
        rcases hh.2.2 with lo|hi
        · exact Or.inl (fun i => (hmd i).symm ▸ lo)
        · exact Or.inr (fun i => ⟨hi.1,(hmd i).symm ▸ hi.2⟩)
      simpa [Fin.prod_univ_two,m] using hA B hh.1 m (fun _ => h) hm (fun i => (hmd i).le) shape det)
  refine ⟨Real.sqrt (C+4),v,by positivity,hv,?_⟩
  filter_upwards [H'] with A hA B hB h h0 hs α β hα hβ
  exact hA B h ⟨hB,h0,hs⟩ α β hα hβ

/-- The critical height is supplied by output stratification. Above it,
rescaling the polynomial variable makes the arbitrary leading coefficient monic. -/
theorem natural_window_of_shape {f : K[X]→ℤ} {p : ℕ}
    (hp : 1≤p) (hf : ∀ x,|f x|≤1) (hs : ∀ (u:K),u≠0 → ∀ x,f (C u*x)=f x)
    (he : ∀ s d x,f (scaleDegree s d x)=f x) (H : ShapePair f p) : LayerEstimate f (p+1) 1 := by
  have hlo : StrictPair f p := by
    obtain ⟨C,c,hC,hc,H⟩ := H
    refine ⟨C,c,hC,hc,?_⟩
    filter_upwards [H] with A hA B hB b z hb hbd hz hdet
    exact hA B hB b z hb hbd (Or.inl hz) hdet
  obtain ⟨C₀,c₀,hC₀,hc₀,H₀⟩ := through_same_degree_of_strict hp hf hs hlo
  obtain ⟨C₁,c₁,hC₁,hc₁,H₁⟩ := sharp_shaped_typeII hf H
  let M := max C₀ (max 1 C₁)
  let c := min c₀ c₁
  have hM : 0<M := hC₀.trans_le (le_max_left ..)
  have hc : 0<c := lt_min hc₀ hc₁
  refine ⟨M,c,hM,hc,?_⟩
  filter_upwards [H₀,H₁] with A hA htop B hB h h0 hd α β hα hβ
  let E := Real.exp (-c*A)
  have hE : 0≤E := (Real.exp_pos _).le
  have hr (w : ℝ) (hw : c≤w) : Real.exp (-w*A) ≤ E := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hw) (Nat.cast_nonneg _))
  by_cases low : h.natDegree ≤ A+B
  · apply (hA B hB h h0 low α β hα hβ).trans
    apply mul_le_mul (le_max_left ..) (add_le_add_right (hr _ (min_le_left ..)) _) (by positivity) hM.le
  · have hi : h.natDegree=A+B+1 := by omega
    obtain ⟨s,hm,hdeg⟩ := top_shift_monic hi
    have hb : B≤A/p := (Nat.le_div_iff_mul_le (by omega : 0<p)).mpr (by
      have he := (Nat.le_div_iff_mul_le (by omega : 0<p+1)).mp hB
      exact (Nat.mul_le_mul_left B (Nat.le_succ p)).trans he)
    have hp' := htop B hb (scaleDegree s (A+B) h) hm.ne_zero (Or.inr ⟨hm,hdeg⟩)
      (α ∘ scaleDegree s⁻¹ A) (β ∘ scaleDegree s⁻¹ B) (fun x => hα _) (fun x => hβ _)
    rw [weightedShift_scale f he s h A B α β,←layer_eq_weighted] at hp'
    apply hp'.trans
    change _ ≤ M*(1/Real.sqrt ((qK K:ℝ)^B)+E)
    rw [mul_add]
    apply add_le_add
    · exact le_mul_of_one_le_left (by positivity) ((le_max_left 1 C₁).trans (le_max_right ..))
    · exact mul_le_mul ((le_max_right 1 C₁).trans (le_max_right ..))
        (hr _ (min_le_right ..)) (Real.exp_nonneg _) hM.le

/-- Every nonzero moving shift of degree at most A+B+1, including all leading coefficients. -/
theorem natural_mobius_typeII : LayerEstimate (muK (K:=K)) 18005 1 :=
  natural_window_of_shape (p:=18004) (by decide) abs_muK_le_one
    (fun _ hu x => muK_C_mul hu x) mu_scaleDegree shape_mobius

theorem natural_liouville_typeII : LayerEstimate (lambdaK (K:=K)) 30001 1 :=
  natural_window_of_shape (p:=30000) (by decide)
    (fun x => by unfold lambdaK;split_ifs <;> simp [abs_pow])
    (fun _ hu x => lambdaK_C_mul hu x) lambda_scaleDegree shape_liouville

theorem natural_prime_mobius_exponential : PrimeLinear (muK (K:=K)) 18005 1 :=
  prime_linear_of_sampling (sampling_bound_of_same natural_mobius_typeII)

theorem natural_prime_liouville_exponential : PrimeLinear (lambdaK (K:=K)) 30001 1 :=
  prime_linear_of_sampling (sampling_bound_of_same natural_liouville_typeII)

end SuperPolyChar2.Part42w
