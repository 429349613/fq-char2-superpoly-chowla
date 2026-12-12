import SuperPolyChar2.Part58BExceptionSmallSquares

/-! # From genuine reduced quadruples to the small-square parameter budget

The representative is the unique remainder of a modulo d, independently
of the selected solution. The quotient is monic of exactly the required
degree, and c is recovered by exact division. Thus no multiplicity is
introduced in passing from quadruples to common parameters.
-/
namespace SuperPolyChar2.Part58BExceptionSmallRows

open Polynomial Finset Filter Char2Chowla.Part27a1
open Part58BExceptions Part58BExceptionWronskian Part58BExceptionSmallSquares
open scoped Classical Topology
noncomputable section

local notation "𝔽" => ZMod 2
private abbrev R := 𝔽[X]

/-- On admissible pairs the residue is unique; the fallback is immaterial. -/
def base (h b d : R) : R :=
  if hs : ∃ z : R, d ∣ z*b+h then hs.choose %ₘ d else 0

theorem base_eq_remainder {a b c d h : R} (hd : d.Monic) (cop : IsCoprime b d)
    (he : a*b+h = c*d) : base h b d = a %ₘ d := by
  have ha : d ∣ a*b+h := ⟨c, he.trans (mul_comm _ _)⟩
  have hs : ∃ z : R, d ∣ z*b+h := ⟨a, ha⟩
  rw [base, dite_eq_left hs]
  apply Part32a.modByMonic_eq_of_dvd_sub_K hd
  apply cop.symm.dvd_of_dvd_mul_left
  rw [show b * (hs.choose - a) = (hs.choose*b+h) - (a*b+h) by ring]
  exact dvd_sub hs.choose_spec ha

theorem canonical_parameter {a b c d h : R} {j m : ℕ}
    (ha : a ∈ layer 𝔽 true (j+m)) (hd : d ∈ layer 𝔽 true j)
    (cop : IsCoprime b d) (he : a*b+h = c*d) :
    d ∣ base h b d * b + h ∧ a /ₘ d ∈ layer 𝔽 true m ∧
      base h b d + d * (a /ₘ d) = a ∧ (a*b+h) /ₘ d = c := by
  obtain ⟨hm, hdeg⟩ := mem_top.mp hd
  obtain ⟨am, adeg⟩ := mem_top.mp ha
  have hr := base_eq_remainder hm cop he
  have hu : base h b d + d * (a /ₘ d) = a := by rw [hr, modByMonic_add_div]
  have nz : a /ₘ d ≠ 0 := by
    intro hz
    have lt := (divByMonic_eq_zero_iff hm).mp hz
    rw [degree_eq_natDegree am.ne_zero, degree_eq_natDegree hm.ne_zero, adeg, hdeg] at lt
    exact (not_lt_of_ge (Nat.le_add_right _ _)) (WithBot.coe_lt_coe.mp lt)
  have mon : (a /ₘ d).Monic := by
    have h2 : ∀ v : 𝔽, v = 0 ∨ v = 1 := by decide
    exact (h2 _).resolve_left (leadingCoeff_ne_zero.mpr nz)
  refine ⟨⟨c - (a /ₘ d)*b, ?_⟩, mem_top.mpr ⟨mon, ?_⟩, hu, ?_⟩
  · linear_combination hu * b + he
  · rw [natDegree_divByMonic _ hm, adeg, hdeg, Nat.add_sub_cancel_left]
  · rw [he, mul_comm c d, mul_divByMonic_cancel_left _ hm]

/-- Comparison for an arbitrary subset of actual reduced rows. In
particular it is not necessary to assume d is coprime to the shift. -/
theorem rows_le_parameter_mass {h : R} {i j m B T ℓ : ℕ} (S : Finset (R × R × R × R))
    (hs : ∀ a b c d, (a,b,c,d) ∈ S →
      a ∈ layer 𝔽 true (j+m) ∧ b ∈ layer 𝔽 true i ∧ d ∈ layer 𝔽 true j ∧
      IsCoprime b d ∧ a*b+h = c*d ∧ (sqfullPartK d).natDegree ≤ B ∧
      smallRepeated T ℓ (W d a)) :
    S.card ≤ smallSquareMass h (base h) i j m B T ℓ := by
  let C : Finset ((b : R) × ((_d : R) × R)) :=
    (layer 𝔽 true i).sigma (fun b =>
      ((layer 𝔽 true j).filter (fun d => (sqfullPartK d).natDegree ≤ B ∧
        d ∣ base h b d * b + h)).sigma (fun d =>
          (layer 𝔽 true m).filter (fun u => smallRepeated T ℓ (W d (base h b d + d*u)))))
  let decode : ((b : R) × ((_d : R) × R)) → R × R × R × R :=
    fun ⟨b,d,u⟩ =>
      let a := base h b d + d*u
      (a,b,(a*b+h) /ₘ d,d)
  have hc : C.card = smallSquareMass h (base h) i j m B T ℓ := by
    simp only [C, card_sigma, smallSquareMass]
  rw [← hc]
  refine le_trans (card_le_card ?_) (card_image_le (s := C) (f := decode))
  rintro ⟨a,b,c,d⟩ hrow
  obtain ⟨ha, hb, hd, cop, he, hB, hq⟩ := hs a b c d hrow
  obtain ⟨hshift, hm, hu, hc'⟩ := canonical_parameter ha hd cop he
  refine mem_image.mpr ⟨⟨b,d,a /ₘ d⟩, mem_sigma.mpr ⟨hb,
    mem_sigma.mpr ⟨mem_filter.mpr ⟨hd,hB,hshift⟩, mem_filter.mpr ⟨hm,?_⟩⟩⟩, ?_⟩
  · simpa only [hu] using hq
  · simp only [decode, hu, hc']

/-- All reduced ordered quadruples with a heavy first Wronskian but no
repeated prime of that Wronskian above the cutoff. No ordering of i,j,
coprimality with h or upper bound on j is required. -/
def rows (h : R) (n i j : ℕ) : Finset (R × R × R × R) :=
  let T := (n-i-j+1999)/2000
  if 1000 * (i+j) ≤ 969*n then
    ((layer 𝔽 true (n-i)) ×ˢ (layer 𝔽 true i) ×ˢ (layer 𝔽 true (n-j)) ×ˢ
      (layer 𝔽 true j)).filter fun (a,b,c,d) =>
        a*b+h = c*d ∧ IsCoprime b d ∧ (sqfullPartK d).natDegree ≤ T/4 ∧
          smallRepeated T ((3*n+999)/1000) (W d a)
  else ∅

theorem rows_le_complementary (h : R) (n i j : ℕ) :
    ((rows h n i j).card : ℝ) ≤ complementaryMass h (base h) n i j := by
  unfold rows complementaryMass
  dsimp only
  split_ifs with hr
  · apply Nat.cast_le.mpr
    apply rows_le_parameter_mass
    intro a b c d hrow
    obtain ⟨hmem, he, cop, hB, hq⟩ := mem_filter.mp hrow
    simp only [mem_product] at hmem
    rw [show j + (n-i-j) = n-i by omega]
    exact ⟨hmem.1, hmem.2.1, hmem.2.2.2, cop, he, hB, hq⟩
  · simp

/-- Unconditional negligible ij-weighted absolute mass on the actual
reduced quadruples, not just an abstract parameter layer. -/
theorem weighted_small_rows {h : R} (hh : h ≠ 0) :
    Tendsto (fun n : ℕ => blockMass (fun N i j => ((rows h N i j).card : ℝ)) n / (2 : ℝ)^n)
      atTop (𝓝 0) := by
  apply weighted_exception_budget (C := 8 * (2 : ℝ)^h.natDegree)
    (ρ := (2 : ℝ)^(-31/8000000 : ℝ)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)) 0
  · exact fun _ _ _ => Nat.cast_nonneg _
  · filter_upwards [eventually_ge_atTop (400 : ℕ)] with n hn
    intro i _ j _
    simp only [pow_zero, mul_one]
    exact (div_le_div_of_nonneg_right (rows_le_complementary h n i j)
      (by positivity : (0 : ℝ) ≤ 2^n)).trans (complementary_mass_decay hh (base h) hn i j)

end
end SuperPolyChar2.Part58BExceptionSmallRows

#print axioms SuperPolyChar2.Part58BExceptionSmallRows.base_eq_remainder
#print axioms SuperPolyChar2.Part58BExceptionSmallRows.canonical_parameter
#print axioms SuperPolyChar2.Part58BExceptionSmallRows.rows_le_parameter_mass
#print axioms SuperPolyChar2.Part58BExceptionSmallRows.rows_le_complementary
#print axioms SuperPolyChar2.Part58BExceptionSmallRows.weighted_small_rows
