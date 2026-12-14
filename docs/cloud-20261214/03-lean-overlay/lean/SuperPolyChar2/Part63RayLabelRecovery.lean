import SuperPolyChar2.Part63AxisFibers
import SuperPolyChar2.Part63RayPlancherel
import SuperPolyChar2.Part63AxisDeterminant
import SuperPolyChar2.Part63ConductorCongruence
import SuperPolyChar2.Part53HayesPhase

/-!
# Ray data recover the matched axis label

The full determinant is retained, even when it is not monic. The finite
modulus can use its monic associate: a scalar is absorbed inside the short
box, not discarded from the determinant recording the second axis.
-/

namespace SuperPolyChar2.Part63
open Polynomial Char2Chowla.Part27a1 SuperPolyChar2.Part32a
open SuperPolyChar2.Part53HayesUnits

variable {K : Type*} [Field K]

/-- The finite component need not be a unit for recovery. The top
component is exactly the project's truncated multiplicative reversal. -/
noncomputable def axisRayData (R : K[X]) (δ : ℕ) {L : ℕ} (P : MonicDegK K L) :
    AdjoinRoot R × oneUnits (K := K) δ :=
  (AdjoinRoot.mk R P.val, reverseUnit δ P.property.1)

/-- The kernel at the exact matched length. This includes zero depth,
zero box length and constant nonzero modulus. -/
theorem axisRayData_eq_iff {R : K[X]} {L m δ : ℕ}
    (hR : R ≠ 0) (hlen : L = R.natDegree + m + δ) (P P' : MonicDegK K L) :
    axisRayData R δ P = axisRayData R δ P' ↔
      ∃ z : degreeLT K m, P.val - P'.val = R * z.val := by
  constructor
  · intro h
    obtain ⟨hfin, hhi⟩ := Prod.mk.inj h
    obtain ⟨z,hz⟩ := AdjoinRoot.mk_eq_mk.mp hfin
    have he : AdjoinRoot.mk (powerMod (K := K) δ) P.val.reverse =
        AdjoinRoot.mk (powerMod (K := K) δ) P'.val.reverse := by
      rw [← reverseUnit_coe δ P.property.1, ← reverseUnit_coe δ P'.property.1, hhi]
    refine ⟨⟨z,?_⟩,hz⟩
    by_cases hz₀ : z = 0
    · simp [hz₀]
    apply mem_degreeLTK_of_natDegree_lt
    by_contra! hbad
    let j := (R * z).natDegree
    have hj : j = R.natDegree + z.natDegree := natDegree_mul hR hz₀
    have hc : P.val.coeff j = P'.val.coeff j := by
      by_cases hjL : j ≤ L
      · have hw := Part53HayesPhase.coeff_eq_of_trunc he (show L-j ≤ δ by omega)
        rwa [coeff_reverse, coeff_reverse, P.property.2, P'.property.2,
          revAt_le (Nat.sub_le L j), Nat.sub_sub_self hjL] at hw
      · rw [coeff_eq_zero_of_natDegree_lt (show P.val.natDegree < j by
          rw [P.property.2]; omega), coeff_eq_zero_of_natDegree_lt
          (show P'.val.natDegree < j by rw [P'.property.2]; omega)]
    have hc₀ : (R*z).coeff j = 0 := by rw [← hz, coeff_sub, hc, sub_self]
    exact (leadingCoeff_ne_zero.mpr (mul_ne_zero hR hz₀)) ((coeff_natDegree).symm.trans hc₀)
  · rintro ⟨z,hz⟩
    apply Prod.ext
    · exact AdjoinRoot.mk_eq_mk.mpr ⟨z.val,hz⟩
    · apply Subtype.ext
      apply Units.ext
      change (((reverseUnit δ P.property.1).val : (Trunc K δ)ˣ) : Trunc K δ) =
        (((reverseUnit δ P'.property.1).val : (Trunc K δ)ˣ) : Trunc K δ)
      rw [reverseUnit_coe, reverseUnit_coe, AdjoinRoot.mk_eq_mk]
      apply X_pow_dvd_iff.mpr
      intro i hi
      rw [coeff_sub, coeff_reverse, coeff_reverse, P.property.2, P'.property.2,
        revAt_le (show i ≤ L by omega), ← coeff_sub, hz]
      by_cases hz₀ : z.val = 0
      · simp [hz₀]
      apply coeff_eq_zero_of_natDegree_lt
      have hlt := natDegree_lt_of_mem_degreeLTK z.property hz₀
      rw [natDegree_mul hR hz₀]
      omega

variable [Fintype K] [CharP K 2]

/-- The finite and reversed components recover the full coset after
dividing the conductor by g. The scalar c accounts for normalization. -/
theorem longConductor_coset_of_ray {π s Q e g R Δ U U' : K[X]} {c : K}
    {L m δ : ℕ} {P P' : MonicDegK K L}
    (hs : s * Q ≠ 0) (hR : R ≠ 0) (hlen : L = R.natDegree + m + δ)
    (hmod : g * R = s * Q * Δ * C c)
    (hc : longConductor π s Q e U = g * P.val)
    (hc' : longConductor π s Q e U' = g * P'.val)
    (hray : axisRayData R δ P = axisRayData R δ P') :
    ∃ z : degreeLT K m, U - U' = Δ * z.val := by
  obtain ⟨z,hz⟩ := (axisRayData_eq_iff hR hlen P P').mp hray
  refine ⟨c • z,?_⟩
  change U - U' = Δ * (c • z.val)
  rw [Polynomial.smul_eq_C_mul]
  apply mul_left_cancel₀ hs
  calc
    s * Q * (U - U') =
        longConductor π s Q e U - longConductor π s Q e U' := by
          unfold longConductor
          ring
    _ = g * R * z.val := by rw [hc,hc',← mul_sub,hz,mul_assoc]
    _ = s * Q * (Δ * (C c * z.val)) := by rw [hmod]; ring

/-- Ordered axes in a single full determinant bucket. -/
abbrev RayAxis (Δ : K[X]) (r : ℕ) :=
  {b : K[X] × K[X] // IsMonicOfDegree b.1 r ∧ Irreducible b.1 ∧
    IsMonicOfDegree b.2 r ∧ axisDet b.1 b.2 = Δ}

/-- At a fixed actual determinant (not just its monic associate),
the first axis recovers the second. -/
theorem rayAxis_fst_injective (Δ : K[X]) (r : ℕ) :
    Function.Injective (fun b : RayAxis Δ r => b.val.1) := by
  rintro ⟨⟨p,t⟩,hp,hi,ht,hd⟩ ⟨⟨p',t'⟩,_,_,ht',hd'⟩ heq
  change p = p' at heq
  subst p'
  have hdet : axisD p t = axisD p t' := by
    rw [axisD_eq, axisD_eq]
    exact hd.trans hd'.symm
  exact Subtype.ext (Prod.ext rfl (axis_eq_of_axisD_eq hp hi ht ht' hdet))

section ActualLabels

variable {Γ : Type*} {r k l L m δ : ℕ} {s Q h g R Δ : K[X]} {c : K}

/-- The index is the ordered axis pair, the short modulus, and the
actual matched row label. A row comes from the bijection of
Part63AxisFibers.axisD_matched_projections. -/
abbrev RayLabel (Δ : K[X]) (r : ℕ) (Γ : Type*) := RayAxis Δ r × K[X] × Γ

/-- Actual matched rows with the translation rule used below. Their
origins and both free coordinates are those of the joint monic sample. -/
theorem rayLabel_rows {n : ℕ}
    (hd : Δ ≠ 0) (hr : 0 < r) (hm : r + 2*m = n + 1) (hk : r + n = 2*k+1) :
    ∃ row : RayAxis Δ r → (degreeLT K (r-1) × degreeLT K m ≃ MonicDegK K k),
    ∃ E : RayAxis Δ r →
          (degreeLT K (r-1) × degreeLT K m × degreeLT K m ≃ MonicDegK K n),
      (∀ b i u v, axisD b.val.1 (E b (i,u,v)).val = (row b (i,u)).val) ∧
      (∀ b i z, (row b (i,z)).val = (row b (i,0)).val + Δ * z.val) := by
  classical
  have hex (b : RayAxis Δ r) :
      ∃ row : degreeLT K (r-1) × degreeLT K m ≃ MonicDegK K k,
      ∃ E : degreeLT K (r-1) × degreeLT K m × degreeLT K m ≃ MonicDegK K n,
        (∀ i u v, axisD b.val.1 (E (i,u,v)).val = (row (i,u)).val) ∧
        (∀ i z, (row (i,z)).val = (row (i,0)).val + Δ * z.val) := by
    obtain ⟨hp,hi,ht,hΔ⟩ := b.property
    have hn : axisDet b.val.1 b.val.2 ≠ 0 := by rw [hΔ]; exact hd
    obtain ⟨base,E,hE⟩ := axisD_matched_product hp ht hn hr hm
    obtain ⟨row,hrow⟩ := axisD_matched_row_equiv (t := b.val.2) hp hi.squarefree
      hr hm hk base E (fun i u v => (hE i u v).1)
    refine ⟨row,E,?_,?_⟩
    · intro i u v
      exact (hE i u v).2.1.trans (hrow i u).symm
    · intro i z
      rw [hrow,hrow,hΔ]
      simp
  choose row E h using hex
  exact ⟨row,E,fun b => (h b).1,fun b => (h b).2⟩

/-- One full determinant bucket and one joint ray class. This is a
cardinality estimate for a set of triples, with no assumption that the
projection to (π,M) is injective. The same row must be used for a fixed
ordered axis pair. No choice of M-dependent row is made. -/
theorem rayLabel_bucket_card_le
    (row : RayAxis Δ r → (Γ × degreeLT K m ≃ MonicDegK K k))
    (hrow : ∀ b i z, (row b (i,z)).val = (row b (i,0)).val + Δ * z.val)
    (a e : K[X] → K[X]) (S : Finset (RayLabel Δ r Γ))
    (Y : (↥S) → MonicDegK K L) (w : AdjoinRoot R × oneUnits (K := K) δ)
    (hs : s * Q ≠ 0) (hR : R ≠ 0) (hlen : L = R.natDegree + m + δ)
    (hmod : g * R = s * Q * Δ * C c)
    (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hm : ∀ i : ↥S, IsMonicOfDegree i.val.2.1 l)
    (hc : ∀ i : ↥S, IsCoprime i.val.1.val.1 i.val.2.1)
    (hlift : ∀ i : ↥S, i.val.2.1 * e i.val.2.1 = s^2 * Q * a i.val.2.1 + h)
    (hdiv : ∀ i : ↥S, longConductor i.val.1.val.1 s Q (e i.val.2.1)
      (row i.val.1 (i.val.2.2,0)).val = g * (Y i).val)
    (hray : ∀ i : ↥S, axisRayData R δ (Y i) = w) :
    S.card ≤ Fintype.card K ^ (r + l - Q.natDegree) := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨x,hx⟩ := hS
    let i₀ : ↥S := ⟨x,hx⟩
    let π (i : ↥S) := i.val.1.val.1
    let M (i : ↥S) := i.val.2.1
    let U (i : ↥S) := (row i.val.1 (i.val.2.2,0)).val
    have hclass (i : ↥S) :
        Q ∣ longConductor (π i) s Q (e (M i)) (U i) -
          longConductor (π i₀) s Q (e (M i₀)) (U i₀) := by
      obtain ⟨z,hz⟩ := (axisRayData_eq_iff hR hlen (Y i) (Y i₀)).mp
        ((hray i).trans (hray i₀).symm)
      refine ⟨s * Δ * C c * z.val, ?_⟩
      dsimp only [π,M,U]
      rw [hdiv i, hdiv i₀, ← mul_sub, hz, ← mul_assoc, hmod]
      ring
    have hinj : Function.Injective (fun i => (π i, M i)) := by
      intro i j hij
      obtain ⟨hp, hM⟩ := Prod.mk.inj hij
      have hax : i.val.1 = j.val.1 := rayAxis_fst_injective Δ r hp
      have hi : longConductor (π i) s Q (e (M i)) (U i) = g * (Y i).val := hdiv i
      have hj : longConductor (π j) s Q (e (M j)) (U j) = g * (Y j).val := hdiv j
      rw [← hp, ← hM] at hj
      obtain ⟨z,hz⟩ := longConductor_coset_of_ray hs hR hlen hmod hi hj
        ((hray i).trans (hray j).symm)
      have hroweq : row i.val.1 (i.val.2.2,0) = row i.val.1 (j.val.2.2,z) := by
        apply Subtype.ext
        dsimp only [U] at hz
        rw [← hax] at hz
        rw [hrow i.val.1 j.val.2.2 z, add_comm]
        exact sub_eq_iff_eq_add.mp hz
      have htag := (Prod.mk.inj ((row i.val.1).injective hroweq)).1
      exact Subtype.ext (Prod.ext hax (Prod.ext hM htag))
    have hc₁ := longConductor_multiplicity_le π M (e ∘ M) (a ∘ M) U i₀
      (fun i => i.val.1.property.1) hm (hc i₀) hsq hh hlift hclass hinj
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hc₁
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

/-- Bessel after the arithmetic recovery, for actual finite-unit and
Hayes-unit labels. The hypotheses only specify values on S; no bound
on any fiber cardinality of label is assumed. -/
theorem rayLabel_bessel
    [Fintype ((AdjoinRoot R)ˣ × oneUnits (K := K) δ)]
    (row : RayAxis Δ r → (Γ × degreeLT K m ≃ MonicDegK K k))
    (hrow : ∀ b i z, (row b (i,z)).val = (row b (i,0)).val + Δ * z.val)
    (a e : K[X] → K[X]) (S : Finset (RayLabel Δ r Γ))
    (label : RayLabel Δ r Γ → (AdjoinRoot R)ˣ × oneUnits (K := K) δ)
    (hs : s * Q ≠ 0) (hR : R ≠ 0) (hlen : L = R.natDegree + m + δ)
    (hmod : g * R = s * Q * Δ * C c)
    (hsq : Squarefree Q) (hh : IsCoprime Q h)
    (hm : ∀ i ∈ S, IsMonicOfDegree i.2.1 l)
    (hc : ∀ i ∈ S, IsCoprime i.1.val.1 i.2.1)
    (hlift : ∀ i ∈ S, i.2.1 * e i.2.1 = s^2 * Q * a i.2.1 + h)
    (hlabel : ∀ i ∈ S, ∃ P : MonicDegK K L,
      longConductor i.1.val.1 s Q (e i.2.1) (row i.1 (i.2.2,0)).val = g * P.val ∧
      axisRayData R δ P = ((label i).1.val,(label i).2))
    (I : Finset (RayChar ((AdjoinRoot R)ˣ × oneUnits (K := K) δ)))
    (A B : RayChar ((AdjoinRoot R)ˣ × oneUnits (K := K) δ) → ℂ) (U : ℝ)
    (hA : ∀ χ ∈ I, ‖A χ‖ ≤ U) :
    (∑ i ∈ S, ‖∑ χ ∈ I, (A χ * B χ) * charVal χ (label i)‖^2) ≤
      ((Fintype.card K ^ (r + l - Q.natDegree) : ℕ) : ℝ) *
        ((Fintype.card ((AdjoinRoot R)ˣ × oneUnits (K := K) δ) : ℝ) *
          (U^2 * ∑ χ ∈ I, ‖B χ‖^2)) := by
  classical
  refine ray_bucket_bessel S label I A B _ U ?_ hA
  intro y
  suffices ∀ T : Finset (RayLabel Δ r Γ), (∀ i ∈ T, i ∈ S ∧ label i = y) →
      T.card ≤ Fintype.card K ^ (r + l - Q.natDegree) from
    this _ (fun i hi => (@Finset.mem_filter _ (fun a => label a = y)
      (fun _ => Classical.propDecidable _) S i).mp hi)
  intro T hT
  have hmemb (i : ↥T) := hT i.val i.property
  choose Y hY using fun i : ↥T => hlabel i.val (hmemb i).1
  refine rayLabel_bucket_card_le row hrow a e T Y (y.1.val, y.2)
    hs hR hlen hmod hsq hh (fun i => hm i.val (hmemb i).1)
    (fun i => hc i.val (hmemb i).1) (fun i => hlift i.val (hmemb i).1)
    (fun i => (hY i).1) ?_
  intro i
  rw [(hY i).2, (hmemb i).2]

end ActualLabels

end SuperPolyChar2.Part63
