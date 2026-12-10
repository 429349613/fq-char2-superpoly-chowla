import SuperPolyChar2.Part42o6WeightedPrimeRows

/-! # Unitary changes of indeterminate on the prime-normalized average -/
namespace SuperPolyChar2.Part42o
open Polynomial Finset Char2Chowla.Part27a1 Part40f
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]

omit [Fintype K] in
theorem irreducible_scaleDegree (s : Kˣ) (d : ℕ) (p : K[X]) :
    Irreducible (scaleDegree s d p) ↔ Irreducible p := by
  have hu : IsUnit (C ((↑s⁻¹:K)^d) : K[X]) :=
    (isUnit_iff_ne_zero.mpr (pow_ne_zero d (Units.ne_zero s⁻¹))).map C
  rw [scaleDegree,irreducible_isUnit_mul hu]
  exact ⟨fun h => by simpa only [RingEquiv.symm_apply_apply] using h.map (stretch s).symm,
    fun h => h.map (stretch s)⟩

theorem prime_sum_scale {M : Type*} [AddCommMonoid M] (s : Kˣ) (d : ℕ) (g : K[X]→M) :
    (∑ P∈monicIrredFinsetK K d,g (scaleDegree s d P))=∑ P∈monicIrredFinsetK K d,g P := by
  classical
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  have he := (monicScale s d).sum_comp (fun x : MonicDegK K d => if Irreducible x.1 then g x.1 else 0)
  simp only [←primeRows_sum,primeRows,sum_filter]
  apply Eq.trans _ he
  apply sum_congr rfl
  intro x _
  change (if Irreducible x.1 then g (scaleDegree s d x.1) else 0)=
    (if Irreducible (scaleDegree s d x.1) then g (scaleDegree s d x.1) else 0)
  rw [irreducible_scaleDegree]

theorem weightedPrimeMean_scale (f : K[X]→ℤ)
    (hinv : ∀ s d p, f (scaleDegree s d p)=f p)
    (s : Kˣ) (h : K[X]) (A B : ℕ) (α β : K[X]→ℂ) :
    weightedPrimeMean f (scaleDegree s (A+B) h) A B (α ∘ scaleDegree s⁻¹ A) (β ∘ scaleDegree s⁻¹ B) =
      weightedPrimeMean f h A B α β := by
  let U P Q := (α ∘ scaleDegree s⁻¹ A) P*((β ∘ scaleDegree s⁻¹ B) Q*(f (Q*P+scaleDegree s (A+B) h):ℂ))
  have he (P Q) : U (scaleDegree s A P) (scaleDegree s B Q) = α P*(β Q*(f (Q*P+h):ℂ)) := by
    dsimp only [U,Function.comp_apply]
    rw [scaleDegree_inverse,scaleDegree_inverse,mul_comm (scaleDegree s B Q),←scaleDegree_add_prod,hinv,mul_comm P]
  have hs (P : K[X]) := prime_sum_scale s B (U (scaleDegree s A P))
  unfold weightedPrimeMean
  simp only [Finset.mul_sum]
  apply congrArg (fun z : ℂ => z/_)
  change (∑ P∈monicIrredFinsetK K A,∑ Q∈monicIrredFinsetK K B,U P Q)=_
  rw [←prime_sum_scale s A (fun P => ∑ Q∈monicIrredFinsetK K B,U P Q)]
  simp_rw [←hs,he]

theorem primePairMean_scale (f : K[X]→ℤ) (hinv : ∀ s d p,f (scaleDegree s d p)=f p)
    (s : Kˣ) (h : K[X]) (A B : ℕ) :
    primePairMean f (scaleDegree s (A+B) h) A B=primePairMean f h A B := by
  have H := weightedPrimeMean_scale f hinv s h A B (fun _ => 1) (fun _ => 1)
  have eq (N : K[X]) : (primePairMean f N A B:ℂ)=weightedPrimeMean f N A B (fun _ => 1) (fun _ => 1) := by
    simp only [primePairMean,weightedPrimeMean,one_mul,Complex.ofReal_div,Complex.ofReal_sum,
      Complex.ofReal_intCast,Complex.ofReal_mul,Complex.ofReal_natCast]
  exact Complex.ofReal_injective ((eq _).trans (H.trans (eq h).symm))

theorem field_sampling_diagonal_log {q τ : ℝ} (hq : 1<q) (hτ : 0<τ) {n A B : ℕ} (hn : 0<n) (ha : A≤n) (hb : 1≤B)
    (hlog : (1+τ)*Real.log n≤Real.log q*B) :
    let u := τ/(4*(1+τ))
    2*Real.sqrt ((A:ℝ)*B)/Real.sqrt (q^B) ≤
      (2/(u*Real.log q))*q^(-u*B) := by
  intro u
  have hl := Real.log_pos hq
  have hp : 0<1+τ := by linarith
  have hu : 0<u := by dsimp [u];positivity
  have hs : Real.sqrt (A:ℝ)≤q^((B:ℝ)/(2*(1+τ))) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [←Real.rpow_natCast _ 2,←Real.rpow_mul (zero_lt_one.trans hq).le]
    have he : (B:ℝ)/(2*(1+τ))* ((2:ℕ):ℝ)=B/(1+τ) := by field_simp;ring
    rw [he,Real.rpow_def_of_pos (zero_lt_one.trans hq)]
    apply (show (A:ℝ)≤n by exact_mod_cast ha).trans
    rw [← Real.exp_log (by exact_mod_cast hn : 0<(n:ℝ))]
    apply Real.exp_le_exp.mpr
    rw [←mul_div_assoc,le_div_iff₀ hp]
    linarith
  have hbp : 1≤(B:ℝ) := by exact_mod_cast hb
  have hsb : Real.sqrt (B:ℝ) ≤ 1/(u*Real.log q)*q^(u*B) := by
    have hlin := Real.add_one_le_exp (Real.log q*(u*B))
    have hsq : Real.sqrt (B:ℝ)≤B := Real.sqrt_le_iff.mpr ⟨by positivity, by
      nlinarith only [mul_le_mul_of_nonneg_right hbp (Nat.cast_nonneg (α:=ℝ) B)]⟩
    apply hsq.trans
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (mul_pos hu hl),Real.rpow_def_of_pos (zero_lt_one.trans hq)]
    linarith only [hlin,show (B:ℝ)*(u*Real.log q)=Real.log q*(u*B) by ring]
  rw [div_eq_mul_one_div,Part41k.inv_sqrt_nat_pow q (zero_lt_one.trans hq),Real.sqrt_mul (Nat.cast_nonneg (α:=ℝ) A)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hs hsb
    (Real.sqrt_nonneg _) (by positivity)) (by norm_num : 0≤(2:ℝ))) (by positivity)).trans_eq
  have hcombine : q^((B:ℝ)/(2*(1+τ)))*q^(u*B)*q^(-(B:ℝ)/2)=q^(-u*B) := by
    rw [←Real.rpow_add (zero_lt_one.trans hq),←Real.rpow_add (zero_lt_one.trans hq)]
    dsimp only [u];congr 1;field_simp;ring
  rw [←hcombine]
  ring

end SuperPolyChar2.Part42o
