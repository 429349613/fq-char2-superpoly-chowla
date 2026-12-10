import SuperPolyChar2.Part40eOutputLayerBound

/-! # Normalizing a moving shift of degree one above the product degree -/

namespace SuperPolyChar2.Part40f

open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1
open scoped Classical

variable {K : Type*} [Field K]

private theorem squarefree_map_equiv (e : K[X] ≃+* K[X]) {f : K[X]} (hs : Squarefree f) :
    Squarefree (e f) := by
  intro t ht
  have hd := map_dvd e.symm ht
  have hu : IsUnit (e.symm t) := hs _ (by simpa using hd)
  simpa using hu.map e.toMonoidHom

private theorem factor_count_map_equiv (e : K[X] ≃+* K[X]) (f : K[X]) :
    (normalizedFactors (e f)).card = (normalizedFactors f).card := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu =>
    have he : IsUnit (e u) := hu.map e.toMonoidHom
    rw [normalizedFactors_of_isUnit hu,normalizedFactors_of_isUnit he]
  | mul a i ha hi ih =>
    have hi' : Irreducible (e i) := hi.map e
    rw [map_mul, normalizedFactors_mul hi'.ne_zero (by simpa using ha),
      normalizedFactors_mul hi.ne_zero ha, Multiset.card_add, Multiset.card_add,ih,
      normalizedFactors_irreducible hi',normalizedFactors_irreducible hi]
    simp

theorem mu_ringEquiv (e : K[X] ≃+* K[X]) (f : K[X]) : muK (e f) = muK f := by
  have hs : Squarefree (e f) ↔ Squarefree f :=
    ⟨fun h => by simpa using squarefree_map_equiv e.symm h, squarefree_map_equiv e⟩
  simp only [muK,hs,factor_count_map_equiv]

theorem lambda_ringEquiv (e : K[X] ≃+* K[X]) (f : K[X]) : lambdaK (e f) = lambdaK f := by
  simp only [lambdaK,map_eq_zero_iff e e.injective,factor_count_map_equiv]

/-- The polynomial-ring automorphism sending the indeterminate to a unit times itself. -/
noncomputable def stretch (s : Kˣ) : K[X] ≃+* K[X] where
  toFun p := p.comp (C (s:K)*X)
  invFun p := p.comp (C (↑(s⁻¹):K)*X)
  left_inv p := by simp [comp_assoc,mul_comp,←mul_assoc,←C_mul]
  right_inv p := by simp [comp_assoc,mul_comp,←mul_assoc,←C_mul]
  map_mul' := fun p q => mul_comp ..
  map_add' := fun p q => add_comp ..

noncomputable def scaleDegree (s : Kˣ) (d : ℕ) (p : K[X]) : K[X] :=
  C ((↑(s⁻¹):K)^d) * stretch s p

theorem scaleDegree_natDegree (s : Kˣ) (d : ℕ) (p : K[X]) :
    (scaleDegree s d p).natDegree = p.natDegree := by
  unfold scaleDegree
  rw [natDegree_C_mul (pow_ne_zero _ (Units.ne_zero _))]
  change (p.comp (C (s:K)*X)).natDegree = _
  rw [natDegree_comp, natDegree_C_mul (Units.ne_zero s),natDegree_X,mul_one]

theorem scaleDegree_leadingCoeff (s : Kˣ) (d : ℕ) (p : K[X]) :
    (scaleDegree s d p).leadingCoeff = (↑(s⁻¹):K)^d * (p.leadingCoeff * (s:K)^p.natDegree) := by
  rw [← coeff_natDegree,scaleDegree_natDegree]
  change (C _ * p.comp (C (s:K)*X)).coeff p.natDegree = _
  rw [coeff_C_mul,comp_C_mul_X_coeff,coeff_natDegree]

theorem scaleDegree_add_prod (s : Kˣ) (A B : ℕ) (a b h : K[X]) :
    scaleDegree s (A+B) (a*b+h) = scaleDegree s A a * scaleDegree s B b + scaleDegree s (A+B) h := by
  simp only [scaleDegree,map_add,map_mul,pow_add]
  ring

theorem scaleDegree_inverse (s : Kˣ) (d : ℕ) (p : K[X]) :
    scaleDegree s⁻¹ d (scaleDegree s d p) = p := by
  simp only [scaleDegree, stretch, RingEquiv.coe_mk, Equiv.coe_fn_mk, mul_comp, comp_assoc,
    C_comp, X_comp, inv_inv]
  simp [←mul_assoc,←C_mul]
  rw [← map_pow, ← C_mul,mul_inv_cancel₀ (pow_ne_zero _ s.ne_zero),C_1,one_mul]

/-- A bijection of the whole set of monics in each prescribed degree. -/
noncomputable def monicScale (s : Kˣ) (d : ℕ) : MonicDegK K d ≃ MonicDegK K d where
  toFun a := ⟨scaleDegree s d a.1, by
    change (scaleDegree s d a.1).leadingCoeff = 1
    rw [scaleDegree_leadingCoeff,a.2.2,a.2.1.leadingCoeff,one_mul,←mul_pow]; simp,
    (scaleDegree_natDegree ..).trans a.2.2⟩
  invFun a := ⟨scaleDegree s⁻¹ d a.1, by
    change (scaleDegree s⁻¹ d a.1).leadingCoeff = 1
    rw [scaleDegree_leadingCoeff,a.2.2,a.2.1.leadingCoeff,one_mul,←mul_pow]; simp,
    (scaleDegree_natDegree ..).trans a.2.2⟩
  left_inv a := Subtype.ext (scaleDegree_inverse ..)
  right_inv a := Subtype.ext (by simpa using scaleDegree_inverse s⁻¹ d a.1)

theorem top_shift_monic {n : ℕ} {h : K[X]} (hd : h.natDegree = n+1) :
    ∃ s : Kˣ, (scaleDegree s n h).Monic ∧ (scaleDegree s n h).natDegree = n+1 := by
  have h0 : h ≠ 0 := fun e => by simp [e] at hd
  let t := Units.mk0 h.leadingCoeff (leadingCoeff_ne_zero.mpr h0)
  refine ⟨t⁻¹, ?_, (scaleDegree_natDegree ..).trans hd⟩
  change (scaleDegree t⁻¹ n h).leadingCoeff = 1
  rw [scaleDegree_leadingCoeff,hd,pow_succ]
  change _ * ((t:K)*(_*(↑(t⁻¹):K))) = 1
  simp only [inv_inv,Units.val_inv_eq_inv_val]
  field_simp
  rw [← mul_pow,one_div,mul_inv_cancel₀ t.ne_zero,one_pow]

theorem mu_scaleDegree (s : Kˣ) (d : ℕ) (p : K[X]) :
    muK (scaleDegree s d p) = muK p := by
  rw [scaleDegree, muK_C_mul (pow_ne_zero _ (Units.ne_zero _)), mu_ringEquiv]

theorem lambda_scaleDegree (s : Kˣ) (d : ℕ) (p : K[X]) :
    lambdaK (scaleDegree s d p) = lambdaK p := by
  rw [scaleDegree, lambdaK_C_mul (pow_ne_zero _ (Units.ne_zero _)), lambda_ringEquiv]

end SuperPolyChar2.Part40f

namespace SuperPolyChar2.Part40f

open Polynomial Finset Filter
open Char2Chowla.Part27a1
open SuperPolyChar2.Part37h SuperPolyChar2.Part39s SuperPolyChar2.Part40d SuperPolyChar2.Part40e
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance part40fChangeVariableInst1 (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

omit [CharP K 2] in
/-- Reindexing the long and short variables by the same change of indeterminate
preserves the weighted sum after pulling both coefficients back. -/
theorem weightedShift_scale (f : K[X] → ℤ) (hinv : ∀ s d p, f (scaleDegree s d p) = f p)
    (s : Kˣ) (h : K[X]) (A B : ℕ) (α β : K[X]→ℂ) :
    weightedShift f (scaleDegree s (A+B) h) A B (α ∘ scaleDegree s⁻¹ A) (β ∘ scaleDegree s⁻¹ B) =
      weightedShift f h A B α β := by
  classical
  let X := MonicDegK K A
  let Y := MonicDegK K B
  let p := monicScale s A
  let t := monicScale s B
  let H (x : X) (y : Y) := (α ∘ scaleDegree s⁻¹ A) x.1 * ((β ∘ scaleDegree s⁻¹ B) y.1) *
     (((f (y.1*x.1+scaleDegree s (A+B) h):ℝ):ℂ))
  have hval (x : X) (y : Y) :
      H (p x) (t y) = α x.1*β y.1*(((f (y.1*x.1+h):ℝ):ℂ)) := by
    change α (scaleDegree s⁻¹ A (scaleDegree s A x.1))*β (scaleDegree s⁻¹ B (scaleDegree s B y.1))*
      (((f (scaleDegree s B y.1*scaleDegree s A x.1+scaleDegree s (A+B) h):ℝ):ℂ)) = _
    rw [scaleDegree_inverse,scaleDegree_inverse,mul_comm (scaleDegree s B y.1),
      ←scaleDegree_add_prod,hinv,mul_comm x.1]
  have sums : (∑ x : X, ∑ y : Y, H x y) = ∑ x : X, ∑ y : Y, α x.1*β y.1*(((f (y.1*x.1+h):ℝ):ℂ)) := by
    calc _ = ∑ x : X, ∑ y : Y, H (p x) y := (p.sum_comp _).symm
         _ = ∑ x : X, ∑ y : Y, H (p x) (t y) := sum_congr rfl (fun x _ => (t.sum_comp _).symm)
         _ = _ := by simp_rw [hval]
  unfold weightedShift
  rw [complex_bilinear_eq_sum,complex_bilinear_eq_sum]
  exact congrArg (fun z : ℂ => z/((Fintype.card X:ℂ)*(Fintype.card Y:ℂ))) sums

/-- Uniformity over every nonzero polynomial shift up to one degree above the
product, for arbitrary complex 1-bounded long and short coefficients. -/
def FullShiftTypeII (f : K[X] → ℤ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∃ c : ℝ, 0<c ∧ ∀ᶠ A : ℕ in atTop, ∀ B≤A/(80000*(effectiveRows K 2+1)),
    ∀ h : K[X], h≠0 → h.natDegree≤A+B+1 → ∀ α β : K[X]→ℂ,
      (∀ x, ‖α x‖≤1) → (∀ x, ‖β x‖≤1) →
      ‖weightedShift f h A B α β‖ ≤ C*(1/Real.sqrt ((qK K:ℝ)^B)+Real.exp (-c*Real.sqrt A))

private theorem combine_degrees (f : K[X] → ℤ) (hf : ∀ s d p, f (scaleDegree s d p)=f p)
    (low : LowerShiftTypeII f)
    (high : ∃ v : ℝ, 0<v ∧ ∀ᶠ A : ℕ in atTop, ∀ B≤A/(40000*(effectiveRows K 2+1)),
      ∀ N : MonicDegK K (A+B+1), ∀ α β : K[X] → ℂ, (∀ a, ‖α a‖≤1) → (∀ b, ‖β b‖≤1) →
      ‖weightedShift f N.1 A B α β‖ ≤
        1/Real.sqrt ((qK K:ℝ)^B) + Real.sqrt 5 * Real.exp (-v*Real.sqrt A)) :
    FullShiftTypeII f := by
  obtain ⟨d,hd,c,hc,hl⟩ := low
  obtain ⟨v,hv,hh⟩ := high
  let C := max d (Real.sqrt 5+1)
  let w := min c v
  have hC : 0 < C := hd.trans_le (le_max_left ..)
  have hw : 0 < w := lt_min hc hv
  refine ⟨C,hC,w,hw,?_⟩
  filter_upwards [hl,hh] with A hlow hhigh B hB h hnz hdg α β hα hβ
  have hq := qK_cast_pos (K:=K)
  let D := 1/Real.sqrt ((qK K:ℝ)^B)
  let R := Real.exp (-w*Real.sqrt A)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hR : 0 ≤ R := Real.exp_nonneg _
  have hr (z:ℝ) (hz:w ≤ z) : Real.exp (-z*Real.sqrt A) ≤ R :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hz) (Real.sqrt_nonneg _))
  by_cases hs : h.natDegree≤A+B
  · exact (hlow B hB h hnz hs α β hα hβ).trans (mul_le_mul (le_max_left ..)
      (add_le_add (le_refl _) (hr c (min_le_left ..))) (by positivity) hC.le)
  · have hdeg : h.natDegree=A+B+1 := by omega
    obtain ⟨s,hm,hh'⟩ := top_shift_monic hdeg
    let N : MonicDegK K (A+B+1) := ⟨scaleDegree s (A+B) h,hm,hh'⟩
    have hb : B ≤ A/(40000*(effectiveRows K 2+1)) := by
      apply (Nat.le_div_iff_mul_le (by positivity : 0<40000*(effectiveRows K 2+1))).mpr
      have h₁ := (Nat.le_div_iff_mul_le (by positivity : 0<80000*(effectiveRows K 2+1))).mp hB
      nlinarith only [h₁,Nat.zero_le (B*(effectiveRows K 2+1))]
    have hbound := hhigh B hb N (α ∘ scaleDegree s⁻¹ A) (β ∘ scaleDegree s⁻¹ B)
      (fun _ => hα _) (fun _ => hβ _)
    rw [←weightedShift_scale f hf s h A B α β]
    have hC5 : Real.sqrt 5+1 ≤ C := le_max_right .. 
    have hC1 : 1 ≤ C := by linarith [Real.sqrt_nonneg 5]
    have hC' : Real.sqrt 5 ≤ C := by linarith
    refine hbound.trans ?_
    change D+Real.sqrt 5*Real.exp (-v*Real.sqrt A) ≤ C*(D+R)
    rw [mul_add]
    exact add_le_add ((by simpa using mul_le_mul_of_nonneg_right hC1 hD))
      (mul_le_mul hC' (hr v (min_le_right ..)) (Real.exp_nonneg _) hC.le)

/-- Positive linear-band Type II for Möbius with every allowed moving shift. -/
theorem full_mobius_typeII : FullShiftTypeII (muK (K:=K)) :=
  combine_degrees _ mu_scaleDegree lower_mobius_typeII moving_mobius_typeII

/-- Positive linear-band Type II for Liouville with every allowed moving shift. -/
theorem full_liouville_typeII : FullShiftTypeII (lambdaK (K:=K)) :=
  combine_degrees _ lambda_scaleDegree lower_liouville_typeII moving_liouville_typeII

end SuperPolyChar2.Part40f

namespace SuperPolyChar2.Part40f

open Polynomial Finset Filter
open Char2Chowla.Part27a1
open SuperPolyChar2.Part37h SuperPolyChar2.Part39a SuperPolyChar2.Part39s SuperPolyChar2.Part40d
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance part40fChangeVariableInst2 (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

/-- The same normalized arithmetic sum in the real coefficient field. -/
noncomputable def realWeightedShift (f : K[X]→ℤ) (h : K[X]) (A B : ℕ) (α β : K[X]→ℝ) : ℝ :=
  (∑ x : MonicDegK K A, ∑ y : MonicDegK K B, α x.1*β y.1*(f (y.1*x.1+h):ℝ)) /
      ((qK K:ℝ)^A*(qK K:ℝ)^B)

omit [CharP K 2] in
private theorem weightedShift_ofReal (f : K[X]→ℤ) (h : K[X]) (A B : ℕ) (α β : K[X]→ℝ) :
    weightedShift f h A B (fun x => (α x:ℂ)) (fun y => (β y:ℂ)) = (realWeightedShift f h A B α β:ℂ) := by
  unfold weightedShift realWeightedShift
  rw [complex_bilinear_eq_sum]
  simp only [card_monicDegK,Nat.cast_pow, Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_pow]

def FullRealShiftTypeII (f : K[X]→ℤ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∃ c : ℝ, 0<c ∧ ∀ᶠ A : ℕ in atTop, ∀ B≤A/(80000*(effectiveRows K 2+1)),
    ∀ h : K[X], h≠0 → h.natDegree≤A+B+1 → ∀ α β : K[X]→ℝ,
    (∀ x, |α x|≤1) → (∀ x, |β x|≤1) →
    |realWeightedShift f h A B α β| ≤ C*(1/Real.sqrt ((qK K:ℝ)^B)+Real.exp (-c*Real.sqrt A))

omit [CharP K 2] in
private theorem real_of_full (f : K[X]→ℤ) (H : FullShiftTypeII f) : FullRealShiftTypeII f := by
  obtain ⟨C,hC,c,hc,he⟩ := H
  refine ⟨C,hC,c,hc,?_⟩
  filter_upwards [he] with A hA B hB h h0 hd α β hα hβ
  have hx := hA B hB h h0 hd (fun x => (α x:ℂ)) (fun y => (β y:ℂ))
    (fun x => by simpa using hα x) (fun y => by simpa using hβ y)
  simpa only [weightedShift_ofReal,Complex.norm_real,Real.norm_eq_abs] using hx

theorem full_mobius_typeII_real : FullRealShiftTypeII (muK (K:=K)) :=
  real_of_full _ full_mobius_typeII

theorem full_liouville_typeII_real : FullRealShiftTypeII (lambdaK (K:=K)) :=
  real_of_full _ full_liouville_typeII

end SuperPolyChar2.Part40f
