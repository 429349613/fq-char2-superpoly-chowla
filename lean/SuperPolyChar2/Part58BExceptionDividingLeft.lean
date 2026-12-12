import SuperPolyChar2.Part58BExceptionSmallRows
import SuperPolyChar2.Part58BExceptionCommonScreens

/-! # Large repeated divisors of the first Wronskian which also divide b

For a fixed degree, the cost of summing the witness P is exactly paid
by the restriction P | b. The argument counts genuine quadruples and
does not even require the witness to be irreducible.
-/
namespace SuperPolyChar2.Part58BExceptionDividingLeft

open Polynomial Finset Filter Char2Chowla.Part27a1
open Part58BExceptions Part58BExceptionWronskian Part58BExceptionSmallRows
open scoped Classical Topology
noncomputable section

local notation "𝔽" => ZMod 2
private abbrev R := 𝔽[X]
private abbrev Row := R × R × R × R

private theorem shrink_coprime {b d P : R} (cop : IsCoprime b d) (hp : P ∣ b) :
    IsCoprime P d := by
  obtain ⟨u, v, h⟩ := cop
  obtain ⟨z, rfl⟩ := hp
  exact ⟨u*z, v, by linear_combination h⟩

/-- Exact fixed-witness inequality before summing P. -/
theorem fixed_witness {h P : R} (hp : P.Monic) {i j m : ℕ} (S : Finset Row)
    (hs : ∀ a b c d, (a,b,c,d) ∈ S →
      a ∈ layer 𝔽 true (j+m) ∧ b ∈ layer 𝔽 true i ∧ d ∈ layer 𝔽 true j ∧
      IsCoprime b d ∧ a*b+h = c*d ∧ P ∣ b ∧ P^2 ∣ W d a) :
    S.card ≤ 2 ^ (i-P.natDegree) * (2 ^ j * 2 ^ (m - min (2*P.natDegree) (m/2))) := by
  let B := (layer 𝔽 true i).filter (fun b => P ∣ b)
  let D := (layer 𝔽 true j).filter (fun d => IsCoprime P d)
  let C : Finset ((b : R) × ((_d : R) × R)) :=
    B.sigma (fun b => D.sigma (fun d =>
      (layer 𝔽 true m).filter (fun u => P^2 ∣ W d (base h b d + d*u))))
  let decode : ((b : R) × ((_d : R) × R)) → Row :=
    fun ⟨b,d,u⟩ =>
      let a := base h b d + d*u
      (a,b,(a*b+h) /ₘ d,d)
  have sub : S ⊆ C.image decode := by
    rintro ⟨a,b,c,d⟩ hrow
    obtain ⟨ha, hb, hd, cop, he, hB, hq⟩ := hs a b c d hrow
    obtain ⟨_, hm, hu, hc⟩ := canonical_parameter ha hd cop he
    refine mem_image.mpr ⟨⟨b,d,a /ₘ d⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨hb,hB⟩,
      mem_sigma.mpr ⟨mem_filter.mpr ⟨hd,shrink_coprime cop hB⟩,
        mem_filter.mpr ⟨hm,?_⟩⟩⟩, ?_⟩
    · simpa only [hu] using hq
    · simp only [decode, hu, hc]
  have hb : B.card ≤ 2 ^ (i-P.natDegree) := by
    simpa only [B, add_zero, qK, ZMod.card] using layer_residue_le hp 0 true i
  have hd : D.card ≤ 2 ^ j := by
    have H : (layer 𝔽 true j).card = 2 ^ j := by simp [card_layer, qK, ZMod.card]
    exact (card_le_card (filter_subset _ _)).trans H.le
  refine ((card_le_card sub).trans card_image_le).trans ?_
  simp only [C, card_sigma]
  calc
    _ ≤ ∑ _ ∈ B, ∑ _ ∈ D, 2 ^ (m - min (2*P.natDegree) (m/2)) := by
      apply sum_le_sum
      intro b _
      apply sum_le_sum
      intro d hd'
      simpa only [qK, ZMod.card] using common_large_square_card
        (m := m) (a₀ := base h b d) true hp (mem_filter.mp hd').2
    _ ≤ _ := by
      simp only [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul hb (Nat.mul_le_mul_right _ hd)

/-- No factor 2^ℓ remains in the fixed-degree incidence bound. -/
theorem degree_witness {h : R} {i j m ℓ : ℕ} (S : Finset Row)
    (hs : ∀ a b c d, (a,b,c,d) ∈ S →
      a ∈ layer 𝔽 true (j+m) ∧ b ∈ layer 𝔽 true i ∧ d ∈ layer 𝔽 true j ∧
      IsCoprime b d ∧ a*b+h = c*d ∧
      ∃ P ∈ layer 𝔽 true ℓ, P ∣ b ∧ P^2 ∣ W d a) :
    S.card ≤ 2 ^ (i+j+m - min (2*ℓ) (m/2)) := by
  let A (P : R) := S.filter fun (a,b,_,d) => P ∣ b ∧ P^2 ∣ W d a
  have sub : S ⊆ (layer 𝔽 true ℓ).biUnion A := by
    rintro ⟨a,b,c,d⟩ hx
    obtain ⟨_,_,_,_,_,P,hP,h⟩ := hs a b c d hx
    exact mem_biUnion.mpr ⟨P,hP,mem_filter.mpr ⟨hx,h⟩⟩
  by_cases hn : S.Nonempty
  · obtain ⟨⟨a,b,c,d⟩,hx⟩ := hn
    obtain ⟨_,hb,_,_,_,P,hP,hpb,_⟩ := hs a b c d hx
    have hi := natDegree_le_of_dvd hpb (mem_top.mp hb).1.ne_zero
    rw [(mem_top.mp hP).2, (mem_top.mp hb).2] at hi
    refine ((card_le_card sub).trans card_biUnion_le).trans ?_
    calc
      _ ≤ ∑ _ ∈ layer 𝔽 true ℓ, 2 ^ (i-ℓ) * (2 ^ j * 2 ^ (m - min (2*ℓ) (m/2))) := by
        apply sum_le_sum
        intro Q hQ
        obtain ⟨hm,hd⟩ := mem_top.mp hQ
        rw [← hd]
        apply fixed_witness (h := h) hm
        intro a b c d hrow
        obtain ⟨hx',hdiv⟩ := mem_filter.mp hrow
        obtain ⟨ha,hb',hd',hc,he,_⟩ := hs a b c d hx'
        exact ⟨ha,hb',hd',hc,he,hdiv⟩
      _ = _ := by
        rw [sum_const, smul_eq_mul, card_layer]
        simp only [qK, ZMod.card, ← pow_add]
        congr 1
        omega
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact Nat.zero_le _

/-- The actual complementary-degree quadruples for one witness degree. -/
def leftRows (h : R) (n i j ℓ : ℕ) : Finset Row :=
  if 1000*(i+j) ≤ 969*n ∧ (3*n+999)/1000 < ℓ then
    ((layer 𝔽 true (n-i)) ×ˢ (layer 𝔽 true i) ×ˢ (layer 𝔽 true (n-j)) ×ˢ
      (layer 𝔽 true j)).filter fun (a,b,c,d) =>
        a*b+h = c*d ∧ IsCoprime b d ∧
          ∃ P ∈ layer 𝔽 true ℓ, P ∣ b ∧ P^2 ∣ W d a
  else ∅

theorem left_rows_decay (h : R) {n : ℕ} (hn : 400 ≤ n) (i j ℓ : ℕ) :
    ((leftRows h n i j ℓ).card : ℝ) / (2 : ℝ)^n ≤ ((2 : ℝ)^(-3/500 : ℝ))^n := by
  unfold leftRows
  split_ifs with hr
  · let m := n-i-j
    have hm : i+j+m = n := by unfold m; omega
    have he := degree_witness (h := h) (i := i) (j := j) (m := m) (ℓ := ℓ)
      (leftRows h n i j ℓ) (by
        intro a b c d hrow
        rw [leftRows, ite_eq_left hr] at hrow
        obtain ⟨hmem, he, cop, hq⟩ := mem_filter.mp hrow
        simp only [mem_product] at hmem
        rw [show j + m = n-i by omega]
        exact ⟨hmem.1,hmem.2.1,hmem.2.2.2,cop,he,hq⟩)
    rw [leftRows, ite_eq_left hr, hm] at he
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2^n)).mpr
    apply (Nat.cast_le (α := ℝ) |>.mpr he).trans
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (n - min (2*ℓ) (m/2)),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hg : 500 * ((n - min (2*ℓ) (m/2) : ℕ) : ℝ) ≤ 497 * (n : ℝ) := by
      exact_mod_cast (show 500 * (n - min (2*ℓ) (m/2)) ≤ 497*n by unfold m; omega)
    linarith
  · rw [card_empty, Nat.cast_zero, zero_div]
    positivity

/-- A degree union rather than a sum: each quadruple is charged only once. -/
def leftMass (h : R) (n i j : ℕ) : ℝ :=
  (((range (n+1)).biUnion (leftRows h n i j)).card : ℝ)

theorem weighted_left_screen (h : R) :
    Tendsto (fun n : ℕ => blockMass (leftMass h) n / (2 : ℝ)^n) atTop (𝓝 0) := by
  apply weighted_exception_budget (C := 1)
    (ρ := (2 : ℝ)^(-3/500 : ℝ)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)) 1
  · intro n i j; exact Nat.cast_nonneg _
  · filter_upwards [eventually_ge_atTop (400 : ℕ)] with n hn
    intro i _ j _
    unfold leftMass
    apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le)
      (by positivity : (0 : ℝ) ≤ 2^n)).trans
    rw [Nat.cast_sum, sum_div]
    apply (sum_le_sum fun ℓ _ => left_rows_decay h hn i j ℓ).trans
    simp

end
end SuperPolyChar2.Part58BExceptionDividingLeft

#print axioms SuperPolyChar2.Part58BExceptionDividingLeft.fixed_witness
#print axioms SuperPolyChar2.Part58BExceptionDividingLeft.degree_witness
#print axioms SuperPolyChar2.Part58BExceptionDividingLeft.left_rows_decay
#print axioms SuperPolyChar2.Part58BExceptionDividingLeft.weighted_left_screen
