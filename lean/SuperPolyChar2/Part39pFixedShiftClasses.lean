import SuperPolyChar2.Part37aCofactorBounds
import SuperPolyChar2.Part36aConductorSquaredBarrier
import SuperPolyChar2.Part39jDilatedWitnessFibre

/-! # Möbius values on a residue class modulo the square of a fixed shift -/

namespace SuperPolyChar2.Part39p

open Polynomial Char2Chowla.Part27a1 SuperPolyChar2.Part36a
open Finset Char2Chowla.Part27b1A SuperPolyChar2.Part32a SuperPolyChar2.Part39a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance fintypePart39pFixedShiftClasses1 (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n
noncomputable local instance fintypePart39pFixedShiftClasses2 (n : ℕ) : Fintype (degreeLT K n) := fintypeDegreeLTK K n

omit [Fintype K] [CharP K 2] in
private theorem mu_mul_with_gcd_indicator (g F : K[X]) :
    muK (g * F) = (if IsCoprime g F then muK g else 0) * muK F := by
  classical
  split_ifs with h
  · exact muK_mul_coprime h
  · rw [zero_mul]
    apply muK_of_not_squarefree
    intro hsq
    apply h
    have hr := (squarefree_mul_iff.mp hsq).1
    obtain ⟨v,hv⟩ := hr (EuclideanDomain.gcd_dvd_left g F) (EuclideanDomain.gcd_dvd_right g F)
    have hBez := EuclideanDomain.gcd_eq_gcd_ab g F
    rw [← hv] at hBez
    refine ⟨(↑v⁻¹ : K[X]) * EuclideanDomain.gcdA g F,
      (↑v⁻¹ : K[X]) * EuclideanDomain.gcdB g F, ?_⟩
    calc _ = (↑v⁻¹ : K[X]) * (g * EuclideanDomain.gcdA g F + F * EuclideanDomain.gcdB g F) := by ring
         _ = 1 := by rw [← hBez]; exact Units.inv_mul v

/-- Any common multiple of the row gcds can be used for taking residue
classes. In particular its degree need not depend on the degree of a shift. -/
theorem mobius_on_gcd_multiple_class {b g e h H S R W : K[X]} (t u : K[X])
    (hb : b = g*e) (hh : h = g*H) (he : e = S*R^2)
    (hs : Squarefree S) (hc : IsCoprime e H) (hgW : g ∣ W) :
    muK (b * (W^2*u+t) + h) =
      ((if IsCoprime g (e*t+H) then muK g else 0) * muK S) *
        muK ((W*S*R)^2 * u + S*(e*t+H)) := by
  classical
  obtain ⟨U,hU⟩ := hgW
  let Z := e * g * U^2 * u
  have hZ : e*(W^2*u+t)+H = e*t+H+Z*g := by dsimp [Z]; rw [hU]; ring
  have hiff : IsCoprime g (e*(W^2*u+t)+H) ↔ IsCoprime g (e*t+H) := by
    rw [hZ]
    constructor
    · intro hh'
      have hh'' := hh'.add_mul_right_right (-Z)
      convert hh'' using 1; ring
    · exact fun h' => h'.add_mul_right_right Z
  have hfac := (mobius_frob_freeze_identity_Fq he hs
    (show IsCoprime S H by rw [he] at hc; exact hc.of_mul_left_left) (W^2*u+t)).1
  rw [show b*(W^2*u+t)+h = g*(e*(W^2*u+t)+H) by rw [hb,hh]; ring,
      mu_mul_with_gcd_indicator, hiff, hfac]
  rw [show (S*R)^2 * (W^2*u+t) + S*H = (W*S*R)^2 * u + S*(e*t+H) by rw [he]; ring]
  ring

/-- On the class a = h²u+t the coprimality indicator is a constant. This
holds also when the original common factor is not squarefree. -/
theorem mobius_on_fixed_shift_class {b g e h H S R : K[X]} (t u : K[X])
    (hb : b = g*e) (hh : h = g*H) (he : e = S*R^2)
    (hs : Squarefree S) (hc : IsCoprime e H) :
    muK (b * (h^2*u+t) + h) =
      ((if IsCoprime g (e*t+H) then muK g else 0) * muK S) *
        muK ((h*S*R)^2 * u + S*(e*t+H)) :=
  mobius_on_gcd_multiple_class t u hb hh he hs hc ⟨H, hh⟩

/-- Transfer a weighted correlation estimate for the lifted dilated forms
to the original Möbius factors on the same class, for arbitrary tuple size. -/
theorem weighted_mobius_on_fixed_shift_class_le {X : Type*} [Fintype X] {k : ℕ}
    (v : X → K[X]) (w : X → ℝ) (h t : K[X]) (b g e H S R : Fin k → K[X])
    (hb : ∀ i, b i = g i*e i) (hh : ∀ i, h = g i*H i)
    (he : ∀ i, e i = S i*(R i)^2) (hs : ∀ i, Squarefree (S i))
    (hc : ∀ i, IsCoprime (e i) (H i)) {E : ℝ}
    (havg : |(∑ x, w x * ((∏ i, muK ((h*S i*R i)^2 * v x + S i*(e i*t+H i)) : ℤ):ℝ)) /
      (Fintype.card X : ℝ)| ≤ E) :
    |(∑ x, w x * ((∏ i, muK (b i * (h^2 * v x + t) + h) : ℤ) : ℝ)) /
      (Fintype.card X : ℝ)| ≤ E := by
  classical
  apply Part39j.weighted_product_le_of_class_factors w
    (fun i x => muK (b i*(h^2*v x+t)+h))
    (fun i x => muK ((h*S i*R i)^2*v x+S i*(e i*t+H i)))
    (fun i => (if IsCoprime (g i) (e i*t+H i) then muK (g i) else 0)*muK (S i)) E _ _ havg
  · intro i
    rw [abs_mul]
    split_ifs
    · exact (mul_le_mul (abs_muK_le_one _) (abs_muK_le_one _) (abs_nonneg _) (by decide)).trans_eq (one_mul _)
    · simp
  · intro i x
    exact mobius_on_fixed_shift_class t (v x) (hb i) (hh i) (he i) (hs i) (hc i)

omit [Fintype K] in
/-- The cleared two-slope determinant is independent of the residue
representative. It is nonzero for distinct nonzero slopes and shift. -/
theorem fixed_shift_cross_identity {b₁ b₂ g₁ g₂ e₁ e₂ h H₁ H₂ S₁ S₂ R₁ R₂ : K[X]}
    (t : K[X]) (hb₁ : b₁ = g₁*e₁) (hb₂ : b₂ = g₂*e₂)
    (hh₁ : h = g₁*H₁) (hh₂ : h = g₂*H₂)
    (he₁ : e₁ = S₁*R₁^2) (he₂ : e₂ = S₂*R₂^2) :
    g₁*g₂*((h*S₂*R₂)^2 * (S₁*(e₁*t+H₁)) + (h*S₁*R₁)^2 * (S₂*(e₂*t+H₂))) =
      h^3*S₁*S₂*(b₁+b₂) := by
  have hc₁ : (h*S₁*R₁)^2 = h^2*S₁*e₁ := by rw [he₁]; ring
  have hc₂ : (h*S₂*R₂)^2 = h^2*S₂*e₂ := by rw [he₂]; ring
  rw [hc₁,hc₂]
  calc _ = h^2*S₁*S₂*((g₁*H₁)*(g₂*e₂)+(g₂*H₂)*(g₁*e₁)) +
          (2:K[X])*(g₁*g₂*h^2*S₁*S₂*e₁*e₂*t) := by ring
       _ = _ := by rw [two_eq_zero_polyK, ← hh₁, ← hh₂, ← hb₂, ← hb₁]; ring

omit [CharP K 2] in
/-- The quotient is monic and independent of the remainder for a monic
polynomial of fixed degree. This includes a constant modulus. -/
theorem monic_mean_by_classes {D : K[X]} (hm : D.Monic) (n : ℕ) (f : K[X] → ℝ) :
    wAvg (fun F : MonicDegK K (n+D.natDegree) => f F.1) =
      wAvg (fun t : degreeLT K D.natDegree =>
        wAvg (fun G : MonicDegK K n => f (D*G.1+t.1))) := by
  classical
  let T := degreeLT K D.natDegree × MonicDegK K n
  let make (p : T) : MonicDegK K (n+D.natDegree) := by
    have hdeg : (D*p.2.1).natDegree = n+D.natDegree := by
      rw [Polynomial.natDegree_mul hm.ne_zero p.2.2.1.ne_zero, p.2.2.2, Nat.add_comm]
    have hlt : p.1.1.degree < (D*p.2.1).degree := by
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hm.ne_zero p.2.2.1.ne_zero), hdeg]
      exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp p.1.2)
        (by exact_mod_cast (by omega : D.natDegree ≤ n+D.natDegree))
    exact ⟨D*p.2.1+p.1.1, (hm.mul p.2.2.1).add_of_left hlt,
      (Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hlt)).trans hdeg⟩
  have hres (p : T) : (make p).1 %ₘ D = p.1.1 := by
    calc _ = p.1.1 %ₘ D := modByMonic_eq_of_dvd_sub_K hm ⟨p.2.1, by dsimp [make]; ring⟩
         _ = _ := modByMonic_eq_self_of_mem_degreeLTK hm p.1.2
  have hinj : Function.Injective make := by
    intro p q h
    have ht := congrArg (fun v : MonicDegK K (n+D.natDegree) => v.1 %ₘ D) h
    change (make p).1 %ₘ D = (make q).1 %ₘ D at ht
    rw [hres p,hres q] at ht
    apply Prod.ext (Subtype.ext ht)
    have he := congrArg Subtype.val h
    change D*p.2.1+p.1.1 = D*q.2.1+q.1.1 at he
    rw [ht] at he
    exact Subtype.ext (mul_left_cancel₀ hm.ne_zero (add_right_cancel he))
  have hcard : Fintype.card T = Fintype.card (MonicDegK K (n+D.natDegree)) := by
    dsimp only [T]
    rw [Fintype.card_prod, card_degreeLTK, card_monicDegK, card_monicDegK, pow_add, mul_comm]
  let e := Equiv.ofBijective make ((Fintype.bijective_iff_injective_and_card make).mpr ⟨hinj,hcard⟩)
  have he := e.sum_comp (fun F => f F.1)
  change (∑ p : T, f (D*p.2.1+p.1.1)) = _ at he
  unfold wAvg
  rw [← he, Fintype.sum_prod_type, ← Finset.sum_div, div_div, ← hcard, Fintype.card_prod, Nat.cast_mul, mul_comm]

omit [Fintype K] [CharP K 2] in
/-- Choose the coprime slopes and the squarefree core without losing the
large-square cutoff imposed on the original slope. -/
theorem fixed_shift_class_factors {b h : K[X]} (hb : b.Monic) (J : ℕ)
    (hkeep : ¬ ∃ z : K[X], z.Monic ∧ J < z.natDegree ∧ z^2 ∣ b) :
    ∃ g e H S R : K[X], g.Monic ∧ e.Monic ∧ b = g*e ∧ h = g*H ∧ IsCoprime e H ∧
      S.Monic ∧ Squarefree S ∧ R.Monic ∧ e = S*R^2 ∧ R.natDegree ≤ J := by
  obtain ⟨hgm,hem,hb',hh',hc⟩ := SuperPolyChar2.Part36b2a.coprime_quotient_by_monicGcdK (b := h) hb
  obtain ⟨S,R,hSm,hSf,hRm,he⟩ := SuperPolyChar2.Part36b2a.exists_monic_sqfree_core_mul_sq hem
  refine ⟨_,_,_,S,R,hgm,hem,hb',hh',hc,hSm,hSf,hRm,he,?_⟩
  by_contra! hgt
  apply hkeep ⟨R,hRm,hgt,?_⟩
  rw [hb',he]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

end SuperPolyChar2.Part39p
