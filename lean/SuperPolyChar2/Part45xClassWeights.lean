import SuperPolyChar2.Part39pFixedShiftClasses

/-! # Actual slope labels and the total weight of gcd and square-part classes

The long-side mask uses the residue of the reduced slope modulo its monic gcd
with the shift. Summing core normalizations over the square-part layers costs
a bounded geometric series, uniformly in their degree cutoff.
-/

namespace SuperPolyChar2.Part45x

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part29b
open Part32a Part36b2a
open scoped Classical

variable {K : Type*} [Field K]

private noncomputable def corePair {e : K[X]} (he : e.Monic) : K[X] × K[X] :=
  let H := exists_monic_sqfree_core_mul_sq he
  (H.choose, H.choose_spec.choose)

private theorem corePair_spec {e : K[X]} (he : e.Monic) :
    (corePair he).1.Monic ∧ Squarefree (corePair he).1 ∧ (corePair he).2.Monic ∧
    e = (corePair he).1 * (corePair he).2 ^ 2 :=
  (exists_monic_sqfree_core_mul_sq he).choose_spec.choose_spec

/-- The chosen label contains only the common divisor, square root and residue.
The squarefree core remains a free variable inside that label. -/
noncomputable def slopeLabel (h b : K[X]) (hb : b.Monic) : K[X] × K[X] × K[X] :=
  let g := monicGcdK b h
  let e := b /ₘ g
  let hem := (coprime_quotient_by_monicGcdK (b:=h) hb).2.1
  (g, (corePair hem).2, e %ₘ g)

/-- Every monic slope is assigned with its original common factor and a
squarefree core coprime to the reduced shift. -/
theorem label_spec {h b g R v : K[X]} (hb : b.Monic) (hl : slopeLabel h b hb = (g,R,v)) :
    g = monicGcdK b h ∧ g.Monic ∧ R.Monic ∧ v ∈ degreeLT K g.natDegree ∧
    h = g*(h /ₘ g) ∧ ∃ S : K[X], S.Monic ∧ Squarefree S ∧
      b /ₘ g = S*R^2 ∧ b = g*(S*R^2) ∧ IsCoprime (S*R^2) (h /ₘ g) ∧
      IsCoprime S (h /ₘ g) ∧ (S*R^2) %ₘ g = v := by
  classical
  obtain ⟨hgm,hem,hb',hh,hco⟩ := coprime_quotient_by_monicGcdK (b:=h) hb
  obtain ⟨hSm,hSs,hRm,he⟩ := corePair_spec hem
  dsimp only [slopeLabel, Prod.mk.injEq] at hl
  rcases hl with ⟨rfl,rfl,rfl⟩
  refine ⟨rfl,hgm,hRm,modByMonic_mem_degreeLTK hgm _,hh, (corePair hem).1,hSm,hSs,he,
    hb'.trans (congrArg (_ * ·) he), he ▸ hco, ?_, congrArg (· %ₘ _) he.symm⟩
  rw [he] at hco
  exact hco.of_mul_left_left

/-- Coprimality depends only on the residue of the short factor. -/
theorem class_coprime_iff {g e H v : K[X]} (hv : e %ₘ g = v) (a : K[X]) :
    IsCoprime g (e*a+H) ↔ IsCoprime g (v*a+H) := by
  have hd := dvd_sub_modByMonic_K e g
  rw [hv] at hd
  obtain ⟨w,hw⟩ := hd
  have heq : e*a+H = v*a+H+(w*a)*g := by linear_combination a*hw
  rw [heq]
  constructor
  · intro h
    have h' := h.add_mul_right_right (-(w*a))
    convert h' using 1; ring
  · exact fun h => h.add_mul_right_right _

noncomputable def mobiusClassWeight (α : K[X] → ℂ) (g H v a : K[X]) : ℂ :=
  if IsCoprime g (v*a+H) then α a * (muK g : ℂ) else 0

noncomputable def liouvilleClassWeight (α : K[X] → ℂ) (g a : K[X]) : ℂ :=
  α a * (lambdaK g : ℂ)

/-- Pointwise transport of the original Möbius summand into a fixed class. -/
theorem mobius_class_kernel {b h g H e v : K[X]} (hb : b=g*e) (hh : h=g*H)
    (hv : e %ₘ g=v) (α : K[X] → ℂ) (a : K[X]) :
    α a * (muK (b*a+h) : ℂ) = mobiusClassWeight α g H v a * (muK (e*a+H) : ℂ) := by
  classical
  rw [show b*a+h = g*(e*a+H) by rw [hb,hh];ring]
  unfold mobiusClassWeight
  by_cases hc : IsCoprime g (e*a+H)
  · rw [ite_eq_left ((class_coprime_iff hv a).mp hc),muK_mul_coprime hc, Int.cast_mul,mul_assoc]
  · have hzero := muK_of_not_squarefree (F:=g*(e*a+H)) (fun hs => hc
        (isRelPrime_iff_isCoprime.mp (squarefree_mul_iff.mp hs).1))
    rw [ite_eq_right (fun he => hc ((class_coprime_iff hv a).mpr he)),hzero,Int.cast_zero,
      mul_zero,zero_mul]

theorem liouville_class_kernel {b h g H e : K[X]} (hb : b=g*e) (hh : h=g*H)
    (α : K[X] → ℂ) (a : K[X]) :
    α a * (lambdaK (b*a+h) : ℂ) = liouvilleClassWeight α g a * (lambdaK (e*a+H) : ℂ) := by
  rw [show b*a+h = g*(e*a+H) by rw [hb,hh];ring,lambdaK_mul]
  simp only [liouvilleClassWeight,Int.cast_mul,mul_assoc]

private theorem int_norm_le {x : ℤ} (hx : |x|≤1) : ‖(x:ℂ)‖ ≤ 1 := by
  have he : ‖(x:ℂ)‖ = ((|x|:ℤ):ℝ) := by simp
  rw [he]
  exact_mod_cast hx

theorem class_weights_bounded (α : K[X] → ℂ) (hα : ∀ a, ‖α a‖ ≤ 1) (g H v a : K[X]) :
    ‖mobiusClassWeight α g H v a‖ ≤ 1 ∧ ‖liouvilleClassWeight α g a‖ ≤ 1 := by
  have bound (x : ℤ) (hx : |x|≤1) : ‖α a * (x:ℂ)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul (hα a) (int_norm_le hx) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  constructor
  · unfold mobiusClassWeight
    split_ifs
    · exact bound _ (abs_muK_le_one _)
    · simp
  · exact bound _ (Part34.abs_lamK_le_one _)

attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

/-- Exact total of the q^(-deg g - 2deg R) core prefactors over a containing
box of labels. The residue vector has exactly q^deg(g) possibilities. -/
theorem label_mass (K : Type*) [Field K] [Fintype K] (G J : ℕ) :
    (∑ d ∈ range (G+1), ∑ _g : MonicDegK K d, ∑ j ∈ range (J+1),
      ∑ _R : MonicDegK K j, ∑ _v : degreeLT K d, ((qK K : ℝ)^(d+2*j))⁻¹) =
    (∑ d ∈ range (G+1), (qK K : ℝ)^d) * ∑ j ∈ range (J+1), ((qK K : ℝ)⁻¹)^j := by
  classical
  set q := (qK K : ℝ)
  have hq : q ≠ 0 := by dsimp [q]; exact_mod_cast (Fintype.card_ne_zero (α:=K))
  simp only [sum_const, card_univ, card_monicDegK, card_degreeLTK, nsmul_eq_mul, Nat.cast_pow]
  rw [sum_mul]
  apply sum_congr rfl
  intro d _
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_add, two_mul, pow_add, inv_pow]
  field_simp
  dsimp [q]; ring

/-- The label mass is at most 4q^G independently of the square cutoff J. -/
theorem label_mass_le (K : Type*) [Field K] [Fintype K] (G J : ℕ) :
    (∑ d ∈ range (G+1), ∑ _g : MonicDegK K d, ∑ j ∈ range (J+1),
      ∑ _R : MonicDegK K j, ∑ _v : degreeLT K d, ((qK K : ℝ)^(d+2*j))⁻¹) ≤
    4 * (qK K : ℝ)^G := by
  rw [label_mass]
  set q := (qK K : ℝ)
  have hq : 2 ≤ q := by dsimp [q]; exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hpos : 0<q := by linarith
  have hg : (∑ d ∈ range (G+1), q^d) ≤ 2*q^G := by
    rw [geom_sum_eq (by linarith : q ≠ 1), div_le_iff₀ (by linarith), pow_succ]
    nlinarith [mul_nonneg (pow_nonneg hpos.le G) (by linarith : 0 ≤ q-2)]
  have hj : (∑ j ∈ range (J+1), q⁻¹^j) ≤ 2 := by
    rw [geom_sum_eq (by apply ne_of_lt; exact inv_lt_one_of_one_lt₀ (by linarith : 1<q)),
      div_le_iff_of_neg (by have := inv_lt_one_of_one_lt₀ (by linarith : 1<q); linarith)]
    have hhalf : q⁻¹ ≤ (2:ℝ)⁻¹ := inv_anti₀ (by norm_num) hq
    nlinarith [pow_nonneg (inv_nonneg.mpr hpos.le) (J+1)]
  calc
    _ ≤ (2*q^G)*2 := mul_le_mul hg hj (sum_nonneg (fun _ _ => pow_nonneg (inv_nonneg.mpr hpos.le) _))
      (by positivity)
    _ = _ := by ring

end SuperPolyChar2.Part45x
