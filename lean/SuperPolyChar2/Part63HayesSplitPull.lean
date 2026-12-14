import SuperPolyChar2.Part63HayesTopNormTower
import SuperPolyChar2.Part63HayesTameDictionary
import SuperPolyChar2.Part63HayesLabelledRay

/-!
# Actual split Lang fibres and joint Hayes ray pullback

The split label is computed over the field of the split centres.
CRT is inverted there before applying the norm to the original ray,
including the permutation of finite centres by base Frobenius.
The infinity norm retains every truncated digit. The point count is
kept separate from these exact arithmetic identifications.
-/

namespace SuperPolyChar2.Part63

open Polynomial Finset Part53HayesUnits Part53RaySeries
open scoped Classical
noncomputable section

section Relative

variable (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Finite E]
  [Algebra F E] {ι : Type*} [Fintype ι] {M : F[X]}
  (γ : ι → F) (m : ι → ℕ)

/-- Actual local coordinates of X−x: (γ_i−x+U) at finite centres,
1−xZ at infinity. -/
def splitPointBox (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) (k : ℕ) (x : E)
    (hx : aeval x M ≠ 0) : SplitFiberBox E m k :=
  (fun i => tameLinear F (γ i) (m i) x ((tameGood_iff F γ m hM x).mp hx i),
    reverseUnit k (monic_X_sub_C x))

omit [Fintype F] [Finite E] in
theorem splitPointBox_top (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) (k : ℕ)
    (x : E) (hx : aeval x M ≠ 0) :
    ((splitPointBox F γ m hM k x hx).2.val).val =
      AdjoinRoot.mk (powerMod k) (1 - C x * X) :=
  wild_linear_label k x

/-- Full norm label in the split box is the actual relative ray label:
no use of norm surjectivity or replacement of M by its radical. -/
theorem splitPointBox_norm_eq_ray
    (hγ : Function.Injective γ) (hM : M = ∏ i, (X - C (γ i)) ^ (m i+1)) (k : ℕ)
    (x : E) (hx : aeval x M ≠ 0) :
    splitBoxNormBase F E m k (splitPointBox F γ m hM k x hx) =
      tameRayEquiv γ m hγ hM k (tameNormRay F M k x hx) := by
  apply Prod.ext
  · funext i
    apply Units.map_injective (f := (truncFiberIncl F E (m i)).toMonoidHom)
      (truncFiberIncl_injective F (m i))
    exact (wildUnitNormBase_spec F _).trans
      (tameNormRay_finite F γ m hγ hM k x hx i).symm
  · exact wildTopNormBase_linear F k x
      ((minpoly.monic (Algebra.IsIntegral.isIntegral x : IsIntegral F x)).pow _)
      (tameFrobenius_product F x).symm

end Relative

section Top

variable (K F : Type*) [Field K] [Field F] [Fintype K] [Fintype F]
  [Algebra K F] {E : Type*} [Field E] [Finite E] [Algebra F E]
  [Algebra K E] [IsScalarTower K F E]

/-- The absolute norm on the top coordinate, already proved before
introducing a norm on any finite quotient. -/
theorem tameNormRay_tower_snd (M : K[X]) (k : ℕ) (x : E)
    (hx : aeval x M ≠ 0)
    (hy : aeval x (M.map (algebraMap K F)) ≠ 0) :
    wildTopNormBase K F k (tameNormRay F (M.map (algebraMap K F)) k x hy).2 =
      (tameNormRay K M k x hx).2 := by
  let u := reverseUnit k (monic_X_sub_C x)
  have hF : wildTopNormBase F E k u = (tameNormRay F _ k x hy).2 :=
    wildTopNormBase_linear F k x
      ((minpoly.monic (Algebra.IsIntegral.isIntegral x : IsIntegral F x)).pow _)
      (tameFrobenius_product F x).symm
  have hK : wildTopNormBase K E k u = (tameNormRay K _ k x hx).2 :=
    wildTopNormBase_linear K k x
      ((minpoly.monic (Algebra.IsIntegral.isIntegral x : IsIntegral K x)).pow _)
      (tameFrobenius_product K x).symm
  rw [← hF, wildTopNormBase_tower, hK]

/-- Exact absolute top label read off directly from split-box norm; the
choice of finite split presentation has no effect at infinity. -/
theorem splitPointBox_abs_top {ι : Type*} [Fintype ι]
    {M : K[X]} (γ : ι → F) (m : ι → ℕ)
    (hMF : M.map (algebraMap K F) = ∏ i, (X - C (γ i)) ^ (m i+1)) (k : ℕ) (x : E)
    (hx : aeval x M ≠ 0) (hy : aeval x (M.map (algebraMap K F)) ≠ 0) :
    wildTopNormBase K F k
        (splitBoxNormBase F E m k (splitPointBox F γ m hMF k x hy)).2 =
      (tameNormRay K M k x hx).2 := by
  change wildTopNormBase K F k
      (wildTopNormBase F E k (reverseUnit k (monic_X_sub_C x))) = _
  rw [wildTopNormBase_tower]
  exact wildTopNormBase_linear K k x
    ((minpoly.monic (Algebra.IsIntegral.isIntegral x : IsIntegral K x)).pow _)
    (tameFrobenius_product K x).symm

end Top

section Absolute

variable (K F : Type*) [Field K] [Field F] [Fintype K] [Fintype F] [Algebra K F]

/-- The actual absolute norm of joint rays is multiplicative. The
finite part is the norm before splitting the modulus, so it includes
the base Frobenius permutation of centres. -/
def absoluteHayesRayNorm (M : K[X]) (k : ℕ) :
    Ray (M.map (algebraMap K F)) k →* Ray M k :=
  (Units.map (tameResidueNorm K F M)).prodMap (wildTopNormBase K F k)

variable {E : Type*} [Field E] [Finite E] [Algebra F E] [Algebra K E] [IsScalarTower K F E]

theorem absoluteHayesRayNorm_apply (M : K[X]) (k : ℕ) (x : E) (hx : aeval x M ≠ 0) :
    absoluteHayesRayNorm K F M k
        (tameNormRay F (M.map (algebraMap K F)) k x (by rwa [tameGood_tower])) =
      tameNormRay K M k x hx := by
  apply Prod.ext
  · exact tameNormRay_tower_fst K F M k x hx
  · exact tameNormRay_tower_snd K F M k x hx (by rwa [tameGood_tower])

variable {ι : Type*} [Fintype ι] {M : K[X]} (γ : ι → F) (m : ι → ℕ)

/-- CRT is inverted before N₀. This is a genuine map of groups, not a
choice of one representative point of each fibre. -/
def splitHayesPull (hγ : Function.Injective γ)
    (hMF : M.map (algebraMap K F) = ∏ i, (X - C (γ i)) ^ (m i+1)) (k : ℕ) :
    SplitFiberBox F m k →* Ray M k :=
  (absoluteHayesRayNorm K F M k).comp (tameRayEquiv γ m hγ hMF k).symm.toMonoidHom

theorem splitHayesPull_splitPointBox (hγ : Function.Injective γ)
    (hMF : M.map (algebraMap K F) = ∏ i, (X - C (γ i)) ^ (m i+1)) (k : ℕ) (x : E)
    (hx : aeval x M ≠ 0) :
    splitHayesPull K F γ m hγ hMF k
      (splitBoxNormBase F E m k
        (splitPointBox F γ m hMF k x (by rwa [tameGood_tower K F]))) =
      tameNormRay K M k x hx := by
  rw [splitPointBox_norm_eq_ray F γ m hγ hMF]
  change absoluteHayesRayNorm K F M k
    ((tameRayEquiv γ m hγ hMF k).symm (tameRayEquiv γ m hγ hMF k (tameNormRay F _ k x _))) = _
  rw [MulEquiv.symm_apply_apply]
  exact absoluteHayesRayNorm_apply K F M k x hx

end Absolute

section Count

variable {A ι : Type*} (F : Type*) [Field F] [Fintype F]
  {E : Type*} [Field E] [Finite E] [Algebra F E] {m : ι → ℕ} {k : ℕ}
  [Fintype (SplitFiberBox F m k)] [Fintype (SplitFiberBox E m k)]

open Char2Chowla.Part27a1 Part53RayPolynomial Part53RayEuler

/-- Transfer a uniform count of actual Lang twists to the split-group
denominator; allow empty fibres and count only twists based at good
points in the sample, without a norm-surjectivity assumption. -/
theorem splitHayes_count_of_lang (S : Finset A) (f : A → SplitFiberBox E m k)
    {B : ℝ} (hB : 0 ≤ B)
    (hcount : ∀ z ∈ S, (∑ x ∈ S, (univ.filter (fun y =>
      splitFiberSolution F (f x) (f z) y)).card : ℕ) ≤ B) :
    ∀ g, labelledFiberCard S (splitBoxNormBase F E m k ∘ f) g ≤
      B / (Fintype.card (SplitFiberBox F m k) : ℝ) := by
  intro g
  let H := S.filter (fun x => splitBoxNormBase F E m k (f x) = g)
  have hlabel : labelledFiberCard S (splitBoxNormBase F E m k ∘ f) g = (H.card : ℝ) := by
    unfold labelledFiberCard H
    apply congrArg (fun T : Finset A => (T.card : ℝ))
    ext x
    simp only [mem_filter, Function.comp_apply]
  rw [hlabel]
  have hJ : (0 : ℝ) < (Fintype.card (SplitFiberBox F m k) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := SplitFiberBox F m k))
  by_cases he : H.Nonempty
  · obtain ⟨z,hz⟩ := he
    obtain ⟨hz,hzg⟩ := mem_filter.mp hz
    apply (le_div_iff₀ hJ).mpr
    have hN := splitFiber_twist_exact F S f (f z)
    simp only [← splitBoxNormBase_eq_iff F, hzg] at hN
    change (H.card : ℝ) * (Fintype.card (SplitFiberBox F m k) : ℝ) ≤ B
    rw [mul_comm]
    exact (show (Fintype.card (SplitFiberBox F m k) : ℝ) * (H.card : ℝ) =
      ((∑ x ∈ S, (univ.filter (fun y =>
        splitFiberSolution F (f x) (f z) y)).card : ℕ) : ℝ) by exact_mod_cast hN).le.trans
      (hcount z hz)
  · have hz := Finset.not_nonempty_iff_eq_empty.mp he
    change (H.card : ℝ) ≤ _
    rw [hz, card_empty, Nat.cast_zero]
    exact div_nonneg hB hJ.le

end Count

section PointBridge

variable (K F : Type*) [Field K] [Field F] [Fintype K] [Fintype F] [Algebra K F]
  {E : Type*} [Field E] [Finite E] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
  {ι : Type*} [Fintype ι] {M : K[X]} (γ : ι → F) (m : ι → ℕ) {k : ℕ}
  [Fintype (SplitFiberBox F m k)] [Fintype (SplitFiberBox E m k)]

open Char2Chowla.Part27a1 Part53RayPolynomial Part53RayEuler

/-- For use with the complete sample of good extension-field points. The
input point bound is a Lang bound in the original split coordinates.
The pullback character is permitted to be principal. -/
theorem splitHayesData_of_lang (hγ : Function.Injective γ)
    (hMF : M.map (algebraMap K F) = ∏ i, (X - C (γ i)) ^ (m i+1))
    (χ : Ray M k →* ℂ) (j : ℕ) (S : Finset {x : E // aeval x M ≠ 0})
    (N err D : ℝ) (hB : 0 ≤ N+err)
    (f : {x : E // aeval x M ≠ 0} → SplitFiberBox E m k)
    (hf : ∀ x, f x = splitPointBox F γ m hMF k x.val (by
      rw [tameGood_tower K F]; exact x.property))
    (hcount : ∀ z ∈ S, ((∑ x ∈ S, (univ.filter (fun y =>
      splitFiberSolution F (f x) (f z) y)).card : ℕ) : ℝ) ≤ N+err)
    (htotal : N-D ≤ (S.card:ℝ))
    (htrace : ((rayWeight M k χ).trace j).re =
      ∑ x ∈ S, (χ (tameNormRay K M k x.val x.property)).re) :
    Nonempty (SplitFiberData (-((rayWeight M k χ).trace j).re) N err D) := by
  apply splitFiberData_of_split_ray_pullback χ j (splitHayesPull K F γ m hγ hMF k)
    S (splitBoxNormBase F E m k ∘ f) N err D
  · exact splitHayes_count_of_lang F S f hB hcount
  · exact htotal
  · convert htrace using 1
    refine sum_congr rfl fun x _ => ?_
    rw [Function.comp_apply, hf, splitHayesPull_splitPointBox K F γ m hγ hMF k x.val x.property]

end PointBridge

section FullSample

variable (K F E : Type*) [Field K] [Field F] [Field E]
  [Fintype K] [Fintype F] [Fintype E] [Algebra K F] [Algebra F E]
  [Algebra K E] [IsScalarTower K F E]
  {ι : Type*} [Fintype ι] {M : K[X]} (γ : ι → F) (m : ι → ℕ)
  {k : ℕ} [Fintype (SplitFiberBox E m k)] [Fintype (SplitFiberBox F m k)]

open Part53RayPolynomial Part53RayEuler

/-- No analytic arithmetic input here except the one required point
bound. The exact Euler trace, normalizing sample size, top/finite norm,
and split-to-original phase all come from the verified dictionaries. -/
theorem splitHayesGoodLang_data
    (hm : M.Monic) (hγ : Function.Injective γ)
    (hMF : M.map (algebraMap K F) = ∏ i, (X - C (γ i)) ^ (m i+1))
    (χ : Ray M k →* ℂ) {err : ℝ} (her : 0 ≤ err)
    (hcount :
      let f := fun x : {x : E // aeval x M ≠ 0} =>
        splitPointBox F γ m hMF k x.val (by rw [tameGood_tower K F]; exact x.property)
      ∀ z : {x : E // aeval x M ≠ 0}, ((∑ x : {x : E // aeval x M ≠ 0},
        (univ.filter (fun y => splitFiberSolution F (f x) (f z) y)).card : ℕ) : ℝ) ≤
          (Fintype.card E : ℝ)+err) :
    Nonempty (SplitFiberData
      (-((rayWeight M k χ).trace (Module.finrank K E)).re)
      (Fintype.card E) err M.natDegree) := by
  let f := fun x : {x : E // aeval x M ≠ 0} =>
    splitPointBox F γ m hMF k x.val (by rw [tameGood_tower K F]; exact x.property)
  refine splitHayesData_of_lang K F γ m hγ hMF χ (Module.finrank K E) univ
    (Fintype.card E) err M.natDegree (add_nonneg (Nat.cast_nonneg _) her) f
    (fun x => rfl) (fun z _ => hcount z) ?_ ?_
  · rw [card_univ, sub_le_iff_le_add]
    exact_mod_cast Nat.sub_le_iff_le_add.mp (tameGood_card_lower K E hm)
  · rw [tameNormRay_trace K E M k χ, Complex.re_sum]

end FullSample

end
end SuperPolyChar2.Part63
