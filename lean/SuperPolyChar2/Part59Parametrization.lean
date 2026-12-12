import SuperPolyChar2.Part46h1MarkedSwap

/-! # Part 59. Monic parametrization at fixed coprime cofactors

The equation is written as B C = Q Z + h. This convention also works away
from characteristic two. The inverse reads off the quotient of C by Q.
-/

namespace SuperPolyChar2.Part59

open Polynomial Finset Part46f Part46h1 Char2Chowla.Part27a1
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {B Q h C₀ Z₀ : K[X]}

/-- A reduced origin exists even when Q is constant. The strict degree bound
uses the degree of zero in the extended natural numbers. -/
theorem fixedOrigin_exists (hB : B.Monic) (hQ : Q.Monic)
    (hBQ : IsCoprime B Q) (hh : h.natDegree ≤ 2) :
    ∃ C₀ Z₀ : K[X], C₀.degree < Q.degree ∧
      Z₀.natDegree ≤ max (B.natDegree - 1) (2 - Q.natDegree) ∧
      B * C₀ = Q * Z₀ + h := by
  obtain ⟨u, v, huv⟩ := hBQ
  let r := (u * h) %ₘ Q
  let t := (u * h) /ₘ Q
  let z := -(B * t + v * h)
  have hr : r.degree < Q.degree := degree_modByMonic_lt _ hQ
  have hdiv : r + Q * t = u * h := modByMonic_add_div _ _
  have he : B * r = Q * z + h := by
    dsimp only [z]
    linear_combination B * hdiv + h * huv
  refine ⟨r, z, hr, ?_, he⟩
  by_cases hz : z = 0
  · simp [hz]
  have hb : (B * r).natDegree ≤ B.natDegree + Q.natDegree - 1 := by
    by_cases hzero : r = 0
    · simp [hzero]
    rw [natDegree_mul hB.ne_zero hzero]
    have := natDegree_lt_natDegree hzero hr
    omega
  have hs : B * r - h = Q * z := sub_eq_iff_eq_add.mpr he
  have hd := natDegree_sub_le (B * r) h
  rw [hs, natDegree_mul hQ.ne_zero hz] at hd
  omega

/-- The two coordinates of any solution differ from a given one by the
same polynomial parameter. The degree condition recovers it by division. -/
theorem fixedOrigin_recover (hQ : Q.Monic) (hBQ : IsCoprime B Q)
    (hc : C₀.degree < Q.degree) (he : B * C₀ = Q * Z₀ + h)
    {C Z : K[X]} (hp : B * C = Q * Z + h) :
    C₀ + Q * (C /ₘ Q) = C ∧ Z₀ + B * (C /ₘ Q) = Z := by
  have hd : B * (C - C₀) = Q * (Z - Z₀) := by
    rw [mul_sub, hp, he, add_sub_add_right_eq_sub, mul_sub]
  obtain ⟨v, hv⟩ := hBQ.symm.dvd_of_dvd_mul_left (show Q ∣ B * (C - C₀) from
    ⟨Z - Z₀, hd⟩)
  have hC : C₀ + Q * v = C := by rw [← hv, add_sub_cancel]
  have hZ : B * v = Z - Z₀ := by
    apply mul_left_cancel₀ hQ.ne_zero
    rw [← hd, hv, mul_left_comm]
  rw [(div_modByMonic_unique v C₀ hQ ⟨hC, hc⟩).1]
  exact ⟨hC, by rw [hZ, add_sub_cancel]⟩

/-- The reduced origin is unique, including the case Q = 1. -/
theorem fixedOrigin_unique (hQ : Q.Monic) (hBQ : IsCoprime B Q)
    (hc : C₀.degree < Q.degree) (he : B * C₀ = Q * Z₀ + h)
    {C Z : K[X]} (hC : C.degree < Q.degree) (hp : B * C = Q * Z + h) :
    C₀ = C ∧ Z₀ = Z := by
  have hv : C /ₘ Q = 0 := (div_modByMonic_unique 0 C hQ ⟨by simp, hC⟩).1
  simpa only [hv, mul_zero, add_zero] using fixedOrigin_recover hQ hBQ hc he hp

/-- If both cofactors avoid the shift, each coordinate is coprime to its
modulus and testing the first coordinate against the shift suffices. -/
theorem fixedPair_coprime (hBh : IsCoprime B h) (hQh : IsCoprime Q h)
    (he : B * C₀ = Q * Z₀ + h) :
    IsCoprime C₀ Q ∧ IsCoprime Z₀ B ∧ (IsCoprime C₀ h ↔ IsCoprime Z₀ h) := by
  have hc : IsCoprime (B * C₀) Q := by
    rw [he, IsCoprime.mul_add_left_left_iff]
    exact hQh.symm
  have hz : IsCoprime (Q * Z₀) B := by
    rw [← sub_eq_iff_eq_add.mpr he, IsCoprime.mul_sub_left_left_iff]
    exact hBh.symm
  have hi := IsCoprime.add_mul_left_left_iff (x := Q * Z₀) (y := h) (z := (1 : K[X]))
  rw [mul_one, ← he, IsCoprime.mul_left_iff, IsCoprime.mul_left_iff,
    and_iff_right hBh, and_iff_right hQh] at hi
  exact ⟨hc.of_mul_left_right, hz.of_mul_left_right, hi⟩

variable [Fintype K] {L : ℕ}

/-- Actual monic pairs satisfying the shifted factorization identity. -/
def fixedPairs (B Q h : K[X]) (L : ℕ) : Finset (K[X] × K[X]) :=
  (monics K (Q.natDegree + L) ×ˢ monics K (B.natDegree + L)).filter
    (fun p => B * p.1 = Q * p.2 + h)

theorem mem_fixedPairs {C Z : K[X]} :
    (C, Z) ∈ fixedPairs B Q h L ↔
      C ∈ monics K (Q.natDegree + L) ∧ Z ∈ monics K (B.natDegree + L) ∧
      B * C = Q * Z + h := by
  simp only [fixedPairs, mem_filter, mem_product, and_assoc]

private theorem monic_affine_mem {M A v : K[X]} (hM : M.Monic)
    (ha : A.natDegree < M.natDegree + L) (hv : v ∈ monics K L) :
    A + M * v ∈ monics K (M.natDegree + L) := by
  obtain ⟨hm, hd⟩ := mem_monic_layer.mp hv
  have ht : A.degree < (M * v).degree := by
    apply degree_lt_degree
    rwa [hM.natDegree_mul hm, hd]
  exact mem_monic_layer.mpr ⟨(hM.mul hm).add_of_right ht, by
    rw [natDegree_add_eq_right_of_degree_lt ht, hM.natDegree_mul hm, hd]⟩

/-- Both translated polynomials retain their prescribed monic leading terms. -/
theorem fixedPair_mem (hB : B.Monic) (hQ : Q.Monic)
    (hc : C₀.degree < Q.degree)
    (hz : Z₀.natDegree ≤ max (B.natDegree - 1) (2 - Q.natDegree))
    (he : B * C₀ = Q * Z₀ + h) (hL : 3 ≤ L) {v : K[X]} (hv : v ∈ monics K L) :
    (C₀ + Q * v, Z₀ + B * v) ∈ fixedPairs B Q h L := by
  have := natDegree_le_natDegree hc.le
  refine mem_fixedPairs.mpr ⟨monic_affine_mem hQ (by omega) hv,
    monic_affine_mem hB (by omega) hv, ?_⟩
  rw [mul_add, he, mul_add]
  ring

/-- Division recovers a monic polynomial of precisely the free degree. -/
theorem fixedPair_inverse (hQ : Q.Monic) (hBQ : IsCoprime B Q)
    (hc : C₀.degree < Q.degree) (he : B * C₀ = Q * Z₀ + h) (hL : 3 ≤ L)
    {p : K[X] × K[X]} (hp : p ∈ fixedPairs B Q h L) :
    p.1 /ₘ Q ∈ monics K L ∧
      (C₀ + Q * (p.1 /ₘ Q), Z₀ + B * (p.1 /ₘ Q)) = p := by
  rcases p with ⟨C, Z⟩
  obtain ⟨hma, _, heq⟩ := mem_fixedPairs.mp hp
  obtain ⟨hm, hd⟩ := mem_monic_layer.mp hma
  obtain ⟨hC, hZ⟩ := fixedOrigin_recover hQ hBQ hc he heq
  refine ⟨?_, Prod.ext hC hZ⟩
  have ht : C₀.natDegree < C.natDegree := by
    have := natDegree_le_natDegree hc.le
    omega
  have hs : C - C₀ = Q * (C /ₘ Q) := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact hC.symm
  have hv : (C /ₘ Q).Monic := by
    apply Monic.of_mul_monic_left hQ
    rw [← hs]
    exact hm.sub_of_left (degree_lt_degree ht)
  have hdv := natDegree_sub_eq_left_of_natDegree_lt ht
  rw [hs, hQ.natDegree_mul hv, hd] at hdv
  exact mem_monic_layer.mpr ⟨hv, Nat.add_left_cancel hdv⟩

/-- The inverse is the usual monic quotient in the first coordinate. -/
def fixedPairEquiv (hB : B.Monic) (hQ : Q.Monic) (hBQ : IsCoprime B Q)
    (hc : C₀.degree < Q.degree)
    (hz : Z₀.natDegree ≤ max (B.natDegree - 1) (2 - Q.natDegree))
    (he : B * C₀ = Q * Z₀ + h) (hL : 3 ≤ L) :
    ↥(monics K L) ≃ ↥(fixedPairs B Q h L) where
  toFun v := ⟨(C₀ + Q * v.1, Z₀ + B * v.1), fixedPair_mem hB hQ hc hz he hL v.2⟩
  invFun p := ⟨p.1.1 /ₘ Q, (fixedPair_inverse hQ hBQ hc he hL p.2).1⟩
  left_inv v := Subtype.ext (div_modByMonic_unique v.1 C₀ hQ ⟨rfl, hc⟩).1
  right_inv p := Subtype.ext (fixedPair_inverse hQ hBQ hc he hL p.2).2

/-- The full solution set, before any additional tests, has exactly q^L points. -/
theorem card_fixedPairs (hB : B.Monic) (hQ : Q.Monic) (hBQ : IsCoprime B Q)
    (hh : h.natDegree ≤ 2) (hL : 3 ≤ L) :
    (fixedPairs B Q h L).card = qK K ^ L := by
  obtain ⟨C₀, Z₀, hc, hz, he⟩ := fixedOrigin_exists hB hQ hBQ hh
  have hn := Fintype.card_congr (fixedPairEquiv hB hQ hBQ hc hz he hL)
  let _ : Fintype (MonicDegK K L) := fintypeMonicDegK K L
  rw [Fintype.card_coe, Fintype.card_coe, monics, card_image_of_injective _ Subtype.val_injective,
    card_univ, card_monicDegK] at hn
  exact hn.symm

variable {A : Type*} [AddCommMonoid A]

/-- Exact reindexing with arbitrary weights on the two monic coordinates. -/
theorem sum_fixedPairs (hB : B.Monic) (hQ : Q.Monic) (hBQ : IsCoprime B Q)
    (hc : C₀.degree < Q.degree)
    (hz : Z₀.natDegree ≤ max (B.natDegree - 1) (2 - Q.natDegree))
    (he : B * C₀ = Q * Z₀ + h) (hL : 3 ≤ L) (W : K[X] → K[X] → A) :
    (∑ p ∈ fixedPairs B Q h L, W p.1 p.2) =
      ∑ v ∈ monics K L, W (C₀ + Q * v) (Z₀ + B * v) := by
  rw [← sum_coe_sort (fixedPairs B Q h L) (fun p => W p.1 p.2),
    ← sum_coe_sort (monics K L) (fun v => W (C₀ + Q * v) (Z₀ + B * v))]
  exact (Fintype.sum_equiv (fixedPairEquiv hB hQ hBQ hc hz he hL) _ _ (fun _ => rfl)).symm

/-- The same reindexing in nested-sum form, before collecting the solutions. -/
theorem sum_fixedPairs_ite (hB : B.Monic) (hQ : Q.Monic) (hBQ : IsCoprime B Q)
    (hc : C₀.degree < Q.degree)
    (hz : Z₀.natDegree ≤ max (B.natDegree - 1) (2 - Q.natDegree))
    (he : B * C₀ = Q * Z₀ + h) (hL : 3 ≤ L) (W : K[X] → K[X] → A) :
    (∑ C ∈ monics K (Q.natDegree + L), ∑ Z ∈ monics K (B.natDegree + L),
      if B * C = Q * Z + h then W C Z else 0) =
      ∑ v ∈ monics K L, W (C₀ + Q * v) (Z₀ + B * v) := by
  rw [← sum_fixedPairs hB hQ hBQ hc hz he hL W, fixedPairs, sum_filter, sum_product]

/-- Two unit restrictions on the original coordinates give one restriction
on the translated parameter. The weight is otherwise arbitrary. -/
theorem sum_fixedPairs_unit (hB : B.Monic) (hQ : Q.Monic) (hBQ : IsCoprime B Q)
    (hBh : IsCoprime B h) (hQh : IsCoprime Q h) (hc : C₀.degree < Q.degree)
    (hz : Z₀.natDegree ≤ max (B.natDegree - 1) (2 - Q.natDegree))
    (he : B * C₀ = Q * Z₀ + h) (hL : 3 ≤ L) (W : K[X] → K[X] → A) :
    (∑ p ∈ fixedPairs B Q h L,
      if IsCoprime p.1 h ∧ IsCoprime p.2 h then W p.1 p.2 else 0) =
      ∑ v ∈ monics K L, if IsCoprime (C₀ + Q * v) h
        then W (C₀ + Q * v) (Z₀ + B * v) else 0 := by
  rw [← sum_fixedPairs hB hQ hBQ hc hz he hL
    (fun C Z => if IsCoprime C h then W C Z else 0)]
  refine sum_congr rfl ?_
  rintro ⟨C, Z⟩ hp
  have hi := (fixedPair_coprime hBh hQh (mem_fixedPairs.mp hp).2.2).2.2
  simp only [← hi, and_self]

end

end SuperPolyChar2.Part59
