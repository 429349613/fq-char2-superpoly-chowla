import SuperPolyChar2.Part63CompactLongAxis

/-!
# Large gcd removal on the full compact axis

Both the small factor s and the full determinant Δ remain in the
divisor budget. No assumption that Δ is coprime to Q is needed.
-/
namespace SuperPolyChar2.Part63

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Char2Chowla.Part27b2CS Char2Chowla.Part29b Part36b1b
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

variable {K : Type*} [Field K] [Fintype K] {m k v : ℕ} {s Q Δ c g : K[X]}

omit [Fintype K] in
/-- The scalar used when normalizing the modulus is actually a unit.
The constant c is required to be coprime to Q, not to s or Δ. -/
theorem compact_axis_large_gcd_support (hs : s.Monic) (hQ : Q.Monic)
    (hΔ : Δ ≠ 0) (hc : IsCoprime c Q) (U : K[X]) :
    monicGcdK (s*Q*U+c) (s*Q*Δ*C (s*Q*Δ).leadingCoeff⁻¹) ∣ s*Δ := by
  let H := s*Q*Δ*C (s*Q*Δ).leadingCoeff⁻¹
  let G := monicGcdK (s*Q*U+c) H
  have hD : s*Q*Δ ≠ 0 := mul_ne_zero (hs.mul hQ).ne_zero hΔ
  have hH : H.Monic := monic_mul_leadingCoeff_inv hD
  have hg : G ∣ s*Q*U+c := monicGcdK_dvd_left (Or.inr hH.ne_zero)
  have hc' : IsCoprime (s*Q*U+c) Q := by
    rw [show s*Q*U+c = c+Q*(s*U) by ring]
    exact hc.add_mul_left_left (s*U)
  have hcop := hc'.of_isCoprime_of_dvd_left hg
  have hnorm : H*C (s*Q*Δ).leadingCoeff = Q*(s*Δ) := by
    unfold H
    rw [mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hD), C_1, mul_one]
    ring
  apply hcop.dvd_of_dvd_mul_left
  rw [← hnorm]
  exact (monicGcdK_dvd_right (Or.inr hH.ne_zero)).trans (dvd_mul_right _ _)

/-- Exact AP loss from allowing the common factor with s. If the reduced
modulus exceeds the sample degree, at most one monic U survives. -/
theorem compact_axis_gcd_ap_bound (k : ℕ) (hs : s.Monic)
    (hg : g.Monic) (hc : IsCoprime c Q)
    (hv : s.natDegree + v ≤ g.natDegree) :
    ((univ : Finset (MonicDegK K k)).filter fun U => g ∣ s*Q*U.val+c).card ≤
      qK K ^ (k-v) := by
  let S := (univ : Finset (MonicDegK K k)).filter fun U => g ∣ s*Q*U.val+c
  by_cases hS : S.Nonempty
  · obtain ⟨U₀,hU₀⟩ := hS
    have h0 : g ∣ s*Q*U₀.val+c := (mem_filter.mp hU₀).2
    have hq : IsCoprime g Q := by
      have he : IsCoprime (s*Q*U₀.val+c) Q := by
        rw [show s*Q*U₀.val+c = c+Q*(s*U₀.val) by ring]
        exact hc.add_mul_left_left _
      exact he.of_isCoprime_of_dvd_left h0
    let t := monicGcdK g s
    let g' := g /ₘ t
    let s' := s /ₘ t
    obtain ⟨ht,hg',ha,hb,hcop⟩ := Part36b2a.coprime_quotient_by_monicGcdK (b := s) hg
    have hv' : v ≤ g'.natDegree := by
      have hd : g.natDegree = t.natDegree + g'.natDegree :=
        (congrArg natDegree ha).trans (ht.natDegree_mul hg')
      have ht' : t.natDegree ≤ s.natDegree :=
        natDegree_le_of_dvd (monicGcdK_dvd_right (Or.inr hs.ne_zero)) hs.ne_zero
      omega
    have hsub : S ⊆ ((univ : Finset (MonicDegK K k)).filter
        fun U => g' ∣ 1*U.val + (-U₀.val)) := by
      intro U hU
      have hd : g ∣ s*Q*U.val+c := (mem_filter.mp hU).2
      have hd' : g ∣ Q*(s*(U.val-U₀.val)) := by
        rw [show Q*(s*(U.val-U₀.val)) = (s*Q*U.val+c)-(s*Q*U₀.val+c) by ring]
        exact dvd_sub hd h0
      have hmul : t*g' ∣ t*(s'*(U.val-U₀.val)) := by
        rw [← mul_assoc, ← ha, ← hb]
        exact hq.dvd_of_dvd_mul_left hd'
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [one_mul, ← sub_eq_add_neg]
      exact hcop.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left ht.ne_zero).mp hmul)
    refine (card_le_card hsub).trans ?_
    have hq1 : 1 ≤ qK K := Fintype.card_pos
    by_cases hlen : g'.natDegree ≤ k
    · rw [Part33a.card_monicDegK_ap_dvd hg' isCoprime_one_left hlen]
      exact Nat.pow_le_pow_right hq1 (Nat.sub_le_sub_left hv' k)
    · exact (Part33a.card_monicDegK_ap_dvd_le_one hg' isCoprime_one_left
        (le_of_not_ge hlen)).trans (Nat.one_le_pow _ _ hq1)
  · change S.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hS, card_empty]
    exact Nat.zero_le _

/-- The exact large-gcd exception set on the unpruned monic sample. -/
def compactAxisGcdBad (s Q Δ c : K[X]) (m k : ℕ) : Finset (MonicDegK K k) :=
  univ.filter (fun U =>
    m < 4 * (monicGcdK (s*Q*U.val+c) (s*Q*Δ*C (s*Q*Δ).leadingCoeff⁻¹)).natDegree)

/-- A uniform bound for the *whole* large-gcd exception set. The right
side is valid even if k is less than m/8; then no saving is asserted. -/
theorem compact_axis_gcd_bad_bound (k : ℕ) (hs : s.Monic) (hQ : Q.Monic)
    (hΔ : Δ ≠ 0) (hc : IsCoprime c Q) (hb : 8*s.natDegree ≤ m) :
    (compactAxisGcdBad s Q Δ c m k).card ≤
      (monicDivisorsK (s*Δ)).card * qK K ^ (k-m/8) := by
  let A := (monicDivisorsK (s*Δ)).filter fun g => m < 4*g.natDegree
  let B := fun g : K[X] => (univ : Finset (MonicDegK K k)).filter fun U => g ∣ s*Q*U.val+c
  have hS : compactAxisGcdBad s Q Δ c m k ⊆ A.biUnion B := by
    intro U hU
    let H := s*Q*Δ*C (s*Q*Δ).leadingCoeff⁻¹
    let g := monicGcdK (s*Q*U.val+c) H
    have hH : H.Monic := monic_mul_leadingCoeff_inv (mul_ne_zero (hs.mul hQ).ne_zero hΔ)
    refine mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨?_, (mem_filter.mp hU).2⟩,
      mem_filter.mpr ⟨mem_univ _,monicGcdK_dvd_left (Or.inr hH.ne_zero)⟩⟩
    exact (mem_monicDivisorsK (mul_ne_zero hs.ne_zero hΔ)).mpr
      ⟨monicGcdK_monic _ _,compact_axis_large_gcd_support hs hQ hΔ hc U.val⟩
  refine (card_le_card hS).trans (card_biUnion_le.trans ?_)
  have hB (g : K[X]) (hg : g ∈ A) : (B g).card ≤ qK K ^ (k-m/8) := by
    obtain ⟨ha,hd⟩ := mem_filter.mp hg
    have hgm := ((mem_monicDivisorsK (mul_ne_zero hs.ne_zero hΔ)).mp ha).1
    exact compact_axis_gcd_ap_bound k hs hgm hc (by omega)
  refine (sum_le_sum hB).trans ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_filter_le _ _)

/-- The event at the representative of a row propagates to every z,
even when the common divisor has prime powers. Thus the q^m lifts are
all counted, rather than only the single representative. -/
theorem compact_axis_gcd_bad_rows {I : Type*} [Fintype I]
    (row : I × degreeLT K m ≃ MonicDegK K k)
    (hrow : ∀ i z, (row (i,z)).val = (row (i,0)).val + Δ*z.val)
    (hs : s.Monic) (hQ : Q.Monic) (hΔ : Δ ≠ 0) (hc : IsCoprime c Q)
    (hb : 8*s.natDegree ≤ m) (hk : m/8 ≤ k) :
    ((univ : Finset I).filter fun i =>
      m < 4*(monicGcdK (s*Q*(row (i,0)).val+c) (s*Q*Δ*C (s*Q*Δ).leadingCoeff⁻¹)).natDegree).card *
        qK K^(m/8) ≤ (monicDivisorsK (s*Δ)).card * Fintype.card I := by
  let H := s*Q*Δ*C (s*Q*Δ).leadingCoeff⁻¹
  have hH : H.Monic := monic_mul_leadingCoeff_inv (mul_ne_zero (hs.mul hQ).ne_zero hΔ)
  let A := (univ : Finset I).filter fun i =>
    m < 4*(monicGcdK (s*Q*(row (i,0)).val+c) H).natDegree
  have hsub : (A ×ˢ (univ : Finset (degreeLT K m))).image row ⊆
      compactAxisGcdBad s Q Δ c m k := by
    intro U hU
    obtain ⟨⟨i,z⟩,hiz,rfl⟩ := mem_image.mp hU
    let g := monicGcdK (s*Q*(row (i,0)).val+c) H
    have hg : m < 4*g.natDegree := (mem_filter.mp (mem_product.mp hiz).1).2
    have hg' : g ∣ s*Q*(row (i,z)).val+c := by
      have hbase : g ∣ s*Q*(row (i,0)).val+c := monicGcdK_dvd_left (Or.inr hH.ne_zero)
      have hdir : g ∣ s*Δ := compact_axis_large_gcd_support hs hQ hΔ hc _
      rw [hrow, show s*Q*((row (i,0)).val+Δ*z.val)+c =
          (s*Q*(row (i,0)).val+c)+(s*Δ)*(Q*z.val) by ring]
      exact dvd_add hbase (hdir.trans (dvd_mul_right _ _))
    have hd : g ∣ monicGcdK (s*Q*(row (i,z)).val+c) H :=
      dvd_monicGcdK (Or.inr hH.ne_zero) hg' (monicGcdK_dvd_right (Or.inr hH.ne_zero))
    exact mem_filter.mpr ⟨mem_univ _, hg.trans_le
      (Nat.mul_le_mul_left 4 (natDegree_le_of_dvd hd (monicGcdK_monic _ _).ne_zero))⟩
  have hcard := (card_le_card hsub).trans (compact_axis_gcd_bad_bound k hs hQ hΔ hc hb)
  rw [card_image_of_injective _ row.injective, card_product, card_univ, card_degreeLTK] at hcard
  have hr : Fintype.card I * qK K^m = qK K^k := by
    have h := Fintype.card_congr row
    rwa [Fintype.card_prod, card_degreeLTK, card_monicDegK] at h
  have h := Nat.mul_le_mul_right (qK K^(m/8)) hcard
  rw [Nat.mul_assoc (monicDivisorsK (s*Δ)).card, ← pow_add, Nat.sub_add_cancel hk,
    ← hr, ← Nat.mul_assoc (monicDivisorsK (s*Δ)).card, mul_right_comm A.card] at h
  exact Nat.le_of_mul_le_mul_right h (pow_pos (Fintype.card_pos (α := K)) _)

section Actual

variable [CharP K 2] {r : ℕ} {h M : K[X]}

/-- The actual compact-axis label bound. The required coprimality of
the affine intercept is derived from the true lift equation and the
squarefree modulus identity, not included as an extra assumption. -/
theorem compact_axis_gcd_bad_labels (row : CompactAxisRows K r k m)
    {Δ : degreeLT K r} (b : RayAxis Δ.val r)
    (hrow : ∀ i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hs : s.Monic) (hQ : Q.Monic) (hΔ : Δ.val ≠ 0) (hb : 8*s.natDegree ≤ m)
    (hk : m/8 ≤ k) (hM : M.Monic) (hc : IsCoprime (s^2*Q) M)
    (hsq : Squarefree Q) (hπ : IsCoprime Q b.val.1) (hh : IsCoprime Q h) :
    ((univ : Finset (degreeLT K (r-1))).filter fun i =>
      m < 4*(compactAxisGcd s Q h row Δ (b,M,i)).natDegree).card * qK K^(m/8) ≤
      (monicDivisorsK (s*Δ.val)).card * qK K^(r-1) := by
  have he : M*(compactAxisLift (s^2*Q) h M).2 = s^2*Q*(compactAxisLift (s^2*Q) h M).1+h := by
    simpa only [mul_zero,add_zero,zero_add] using (compact_axis_lift_gate hM hc h 0).1.symm
  have hunit : IsCoprime (Part32a.axisD (b.val.1*Q) (compactAxisLift (s^2*Q) h M).2) Q := by
    simpa only [longConductor,mul_zero,zero_add] using
      (longConductor_coprime 0 he hsq hπ hh).symm
  have ht := compact_axis_gcd_bad_rows (row Δ b) hrow hs hQ hΔ hunit hb hk
  rw [card_degreeLTK] at ht
  exact ht

end Actual

/-- Uniform pointwise cap, including repeated witness degrees.
For linear witness layers B is bounded independently of the sample size. -/
theorem compact_axis_divisor_mass {J L B : ℕ} {ρ : Fin J → ℕ} {F : K[X]}
    (hF : IsMonicOfDegree F L) (hρ : ∀ i, 0 < ρ i)
    (hB : ∀ i, L / ρ i ≤ B) (D : K[X]) :
    ‖axisDivisorCount ρ D F‖ ≤ (B:ℝ)^J := by
  let S := (axisTuples ρ D).filter fun p => (∏ i, p i) ∣ F
  let A := fun i => (monicIrredFinsetK K (ρ i)).filter fun P => P ∣ F
  have hSA : S ⊆ Fintype.piFinset A := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_filter.mpr ⟨(mem_filter.mp (Fintype.mem_piFinset.mp h1 i)).1,
      (dvd_prod_of_mem p (mem_univ i)).trans h2⟩
  have hA (i : Fin J) : (A i).card ≤ B := by
    refine (Part33a.card_irred_dvd_le hF.monic.ne_zero (hρ i)).trans ?_
    rw [hF.natDegree_eq]
    exact hB i
  have hS : S.card ≤ B^J := by
    refine (card_le_card hSA).trans ?_
    rw [Fintype.card_piFinset]
    simpa using (Finset.prod_le_prod (s := univ) (f := fun i => (A i).card)
      (g := fun _ => B) (fun i _ => hA i))
  rw [axisDivisorCount, sum_boole, Complex.norm_natCast]
  exact_mod_cast hS

/-- The reference density uses the full ambient box in the denominator. -/
theorem compact_axis_density_le_one {J : ℕ} (ρ : Fin J → ℕ) (D : K[X]) :
    compactWitnessDensity ρ D ≤ 1 := by
  have hq : 0 < (qK K : ℝ) := by exact_mod_cast (Fintype.card_pos (α := K))
  have h (i : Fin J) :
      ((monicIrredFinsetK K (ρ i)).filter (fun P => ¬ P ∣ D)).card ≤ qK K^(ρ i) := by
    refine (card_filter_le _ _).trans ?_
    unfold monicIrredFinsetK
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    rw [card_univ, card_monicDegK]
  have hd : (axisTuples ρ D).card ≤ qK K^(∑ i, ρ i) := by
    rw [axisTuples, Fintype.card_piFinset, ← prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun i _ => h i)
  rw [compactWitnessDensity, div_le_one (pow_pos hq _)]
  exact_mod_cast hd

end
end SuperPolyChar2.Part63
