import SuperPolyChar2.Part51LambdaTail
import SuperPolyChar2.Part36b2bLiouvilleOffDiag
import SuperPolyChar2.FrobRankNullityObstruction

set_option autoImplicit false

open scoped Classical

namespace SuperPolyChar2.Part51LambdaTransfer
open Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27a3A SuperPolyChar2.Part51
  SuperPolyChar2.Part51LambdaTail

variable {K : Type*} [Field K] [CharP K 2]

/-- Coefficients of the square quotient on one class modulo `S²`.
Here the exponent index j starts at zero. -/
noncomputable def squareQuotientCoefficients {d : ℕ} (S : K[X]) (c : Fin d → K[X]) : Fin d → K[X] :=
  fun j => c j * S ^ (2 ^ ((j : ℕ) + 1) - 1)

/-- Passing to a square-divisor class and dividing by the square does not
change the linear coefficient. -/
theorem linearized_square_quotient_class {d : ℕ} (Q A B B₀ S F₀ H : K[X])
    (c : Fin d → K[X]) (h₀ : linearized Q A B c F₀ = S^2 * B₀) :
    linearized Q A B c (F₀ + S^2 * H) =
      S^2 * linearized Q A B₀ (squareQuotientCoefficients S c) H := by
  classical
  rw [linearized_translate, h₀]
  unfold linearized
  have hsum :
      (∑ j : Fin d, (c j * frobIter (j : ℕ) (S ^ 2 * H)) ^ 2) =
        S^2 * ∑ j : Fin d, (squareQuotientCoefficients S c j * frobIter (j : ℕ) H) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hl : S * S ^ (2 ^ ((j : ℕ) + 1) - 1) = S ^ (2 ^ ((j : ℕ) + 1)) := by
      rw [← pow_succ']
      congr 1
      have hh : 0 < (2 : ℕ) ^ ((j : ℕ) + 1) := pow_pos (by decide) _
      omega
    have hpow : frobIter (j : ℕ) (S^2) = S ^ (2 ^ ((j : ℕ) + 1)) := by
      rw [frobIter_eq_pow, ← pow_mul, Nat.pow_succ', Nat.mul_comm]
    rw [frobIter_mul, hpow, ← hl]
    unfold squareQuotientCoefficients
    ring
  rw [hsum]
  ring

omit [CharP K 2] in
theorem squareQuotientCoefficients_degree_le {d : ℕ} (S : K[X])
    (c : Fin d → K[X]) (j : Fin d) :
    (squareQuotientCoefficients S c j).natDegree ≤ (c j).natDegree + (2^d - 1)*S.natDegree := by
  unfold squareQuotientCoefficients
  apply (natDegree_mul_le (p := c j)).trans
  rw [natDegree_pow]
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right
      (Nat.pow_le_pow_right (by decide) (by have := j.isLt; omega)) _)) _

/-- Normalized cost of including the zero odd-coordinate fibre. -/
theorem zero_odd_fiber_mass_le [Fintype K] {d n : ℕ} (A B : K[X])
    (c : Fin d → K[X]) (hA : A ≠ 0) :
    (Nat.card {F : MonicDegK K n // split1K (linearized 1 A B c F.val) = 0} : ℝ) /
      (qK K : ℝ)^n ≤ (1 / (qK K : ℝ))^(n/2) := by
  classical
  let : Fintype (MonicDegK K n) := fintypeMonicDegK K n
  have h := monic_odd_fiber_card (n := n) A B 0 c hA
  rw [Nat.card_eq_fintype_card]
  have hq : 0 < (qK K : ℝ) := qK_cast_pos
  calc
    _ ≤ (qK K : ℝ)^((n+1)/2) / (qK K : ℝ)^n :=
      div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
    _ = _ := by
      have hn : (n+1)/2 + n/2 = n := by omega
      have he : (qK K : ℝ)^n = (qK K : ℝ)^((n+1)/2) * (qK K : ℝ)^(n/2) := by
        rw [← pow_add, hn]
      rw [he]
      rw [div_pow, one_pow]
      field_simp


omit [Field K] [CharP K 2] in
private theorem wide_shell_envelope {q r : ℝ} (hq : 1 ≤ q) (hr : 0 ≤ r)
    {n m a : ℕ} (hm : m ≤ n/2+a) :
    r^m * q^m * q^(n-2*m) / q^n ≤ q^(2*a) * (r/q)^m := by
  have hq' : 0 < q := by linarith
  have he : m + (n-2*m) + m ≤ n + 2*a := by omega
  have hp : q^(m+(n-2*m)+m) ≤ q^(n+2*a) := pow_le_pow_right₀ hq he
  simp only [pow_add] at hp
  rw [div_pow, ← mul_div_assoc]
  apply (div_le_div_iff₀ (pow_pos hq' _) (pow_pos hq' _)).2
  have hh := mul_le_mul_of_nonneg_left hp (pow_nonneg hr m)
  convert hh using 1 <;> ring

omit [Field K] [CharP K 2] in
private theorem sum_Icc_geometric_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (H N : ℕ) :
    ∑ m ∈ Finset.Icc H N, ρ^m ≤ ρ^H / (1-ρ) := by
  have hs := summable_geometric_of_lt_one hρ hρ'
  calc
    _ = ∑ m ∈ Finset.Icc H N, ρ^H * ρ^(m-H) := by
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hm).1]
    _ = ρ^H * ∑ m ∈ Finset.Icc H N, ρ^(m-H) := by rw [Finset.mul_sum]
    _ ≤ ρ^H * ∑' j : ℕ, ρ^j := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hρ _)
      have hi : Set.InjOn (fun m : ℕ => m-H) ↑(Finset.Icc H N) := by
        intro x hx y hy he
        have hx' := (Finset.mem_Icc.mp hx).1
        have hy' := (Finset.mem_Icc.mp hy).1
        dsimp at he
        omega
      rw [← Finset.sum_image hi]
      exact hs.sum_le_tsum _ (fun j _ => pow_nonneg hρ j)
    _ = _ := by rw [tsum_geometric_of_lt_one hρ hρ', div_eq_mul_inv]

/-- The ordinary and boundary square-divisor shells are jointly
geometrically small. The boundary correction depends only on the number
of extra degrees, not on the input degree or the short cutoff. -/
theorem squareShellTail_le [Fintype K] {d : ℕ} (r : ℝ)
    (hr : 1 < r) (hrq : r < qK K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q A B : K[X]) (c : Fin d → K[X]) (n H a : ℕ), A ≠ 0 →
      ∑ m ∈ Finset.Icc H (n/2+a), squareDivisorShellMass Q A B c n m ≤
      C * (badPrimeRootFactor A : ℝ) * (qK K : ℝ)^(2*a) *
        ((r/qK K)^H / (1-r/qK K)) := by
  obtain ⟨C₀, hC⟩ := squareDivisorShellMass_le (K := K) (d := d) r hr
  let C := max C₀ 0
  have hC₀ : C₀ ≤ C := le_max_left _ _
  have hCn : 0 ≤ C := le_max_right _ _
  refine ⟨C, hCn, ?_⟩
  intro Q A B c n H a hA
  have hq := qK_cast_pos (K := K)
  have hq₁ : (1 : ℝ) ≤ qK K := by linarith
  have hr₀ : 0 ≤ r := by linarith
  have hρ : 0 ≤ r/(qK K : ℝ) := div_nonneg hr₀ hq.le
  have hρ' : r/(qK K : ℝ) < 1 := (div_lt_one hq).mpr hrq
  calc
    _ ≤ ∑ m ∈ Finset.Icc H (n/2+a), (C * (badPrimeRootFactor A : ℝ) *
        (qK K : ℝ)^(2*a)) * (r/qK K)^m := by
      apply Finset.sum_le_sum
      intro m hm
      have hm' := (Finset.mem_Icc.mp hm).2
      have h := hC Q A B c n m hA
      have h₁ : squareDivisorShellMass Q A B c n m ≤
          C₀ * (badPrimeRootFactor A : ℝ) * (r^m * (qK K : ℝ)^m *
          (qK K : ℝ)^(n-2*m) / (qK K : ℝ)^n) := by convert h using 1; ring
      calc
        _ ≤ C * (badPrimeRootFactor A : ℝ) * (r^m * (qK K : ℝ)^m *
            (qK K : ℝ)^(n-2*m) / (qK K : ℝ)^n) := h₁.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₀ (by positivity))
            (by positivity))
        _ ≤ C * (badPrimeRootFactor A : ℝ) *
            ((qK K : ℝ)^(2*a) * (r/qK K)^m) := mul_le_mul_of_nonneg_left
          (wide_shell_envelope hq₁ hr₀ hm') (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_Icc_geometric_le hρ hρ' _ _) (by positivity)


open UniqueFactorizationMonoid SuperPolyChar2.FrobObstruction

/-- Every nonzero value has a monic square factor with squarefree
quotient, including values whose leading coefficient is not one. -/
theorem exists_monic_squarefree_quotient [Fintype K] {V : K[X]} (hV : V ≠ 0) :
    ∃ S U : K[X], S.Monic ∧ Squarefree U ∧ V = S^2 * U := by
  classical
  obtain ⟨W, R, hW, hWsf, hR, hVeq⟩ := exists_sqfree_core_mul_sq hV
  let M := normUnit R
  let N := ((M⁻¹ : (K[X])ˣ) : K[X])
  have hMN : (M : K[X])*N = 1 := Units.mul_inv M
  have hSn : (normalize R).Monic := Polynomial.monic_normalize hR
  refine ⟨normalize R, W*N^2, hSn, ?_, ?_⟩
  · have hU : Associated W (W*N^2) := by
      refine ⟨M⁻¹ ^ 2, ?_⟩
      simp [N]
    exact hU.squarefree_iff.mp hWsf
  · rw [hVeq, normalize_apply]
    change W*R^2 = (R*(M : K[X]))^2*(W*N^2)
    calc
      _ = W*R^2 * ((M : K[X])*N)^2 := by rw [hMN, one_pow, mul_one]
      _ = _ := by ring

omit [CharP K 2] in
/-- If the quotients are squarefree, two monic square divisors of the
same value are equal. This makes square peeling a signed, not absolute,
identity. -/
theorem monic_squarefree_quotient_unique {S₁ S₂ U₁ U₂ : K[X]}
    (hS₁ : S₁.Monic) (hS₂ : S₂.Monic) (hU₁ : Squarefree U₁) (hU₂ : Squarefree U₂)
    (h : S₁^2*U₁ = S₂^2*U₂) : S₁ = S₂ := by
  classical
  apply Polynomial.eq_of_monic_of_associated hS₁ hS₂
  apply (associated_iff_normalizedFactors_eq_normalizedFactors hS₁.ne_zero hS₂.ne_zero).2
  refine Multiset.ext.mpr (fun P => ?_)
  have h₁ := (Multiset.nodup_iff_count_le_one.mp
    ((squarefree_iff_nodup_normalizedFactors hU₁.ne_zero).mp hU₁)) P
  have h₂ := (Multiset.nodup_iff_count_le_one.mp
    ((squarefree_iff_nodup_normalizedFactors hU₂.ne_zero).mp hU₂)) P
  have he := congrArg (fun x : K[X] => (normalizedFactors x).count P) h
  change (normalizedFactors (S₁^2*U₁)).count P = (normalizedFactors (S₂^2*U₂)).count P at he
  rw [normalizedFactors_mul (pow_ne_zero 2 hS₁.ne_zero) hU₁.ne_zero,
    normalizedFactors_mul (pow_ne_zero 2 hS₂.ne_zero) hU₂.ne_zero,
    pow_two S₁, pow_two S₂, normalizedFactors_mul hS₁.ne_zero hS₁.ne_zero,
    normalizedFactors_mul hS₂.ne_zero hS₂.ne_zero] at he
  simp only [Multiset.count_add] at he
  omega


/-- The signed contribution of one monic square divisor. -/
noncomputable def squarePeelMu [Fintype K] (V S : K[X]) : ℤ := by
  classical
  exact if h : S^2 ∣ V then muK (Classical.choose h) else 0

omit [CharP K 2] in
theorem squarePeelMu_of_eq [Fintype K] {V S U : K[X]} (hS : S ≠ 0)
    (h : V = S^2 * U) : squarePeelMu V S = muK U := by
  classical
  let hd : S^2 ∣ V := ⟨U, h⟩
  unfold squarePeelMu
  rw [dite_eq_left hd]
  have hc : Classical.choose hd = U :=
    mul_left_cancel₀ (pow_ne_zero _ hS) ((Classical.choose_spec hd).symm.trans h)
  rw [hc]

omit [CharP K 2] in
/-- Exact signed square peeling, with no error and no squarefree
restriction on the value. The enumeration need only contain its
canonical monic square divisor. -/
theorem liouville_eq_sum_squarePeelMu [Fintype K] {V S₀ U₀ : K[X]}
    (W : Finset K[X]) (hW : ∀ S ∈ W, S.Monic) (h₀ : S₀ ∈ W)
    (hU₀ : Squarefree U₀) (hV : V = S₀^2*U₀) :
    lambdaK V = ∑ S ∈ W, squarePeelMu V S := by
  classical
  have hS₀ := hW _ h₀
  rw [Finset.sum_eq_single_of_mem S₀ h₀, squarePeelMu_of_eq hS₀.ne_zero hV]
  · rw [hV, liouville_square_strip _ _ hS₀.ne_zero hU₀]
  · intro S hs hne
    by_cases hd : S^2 ∣ V
    · let U := Classical.choose hd
      have hu : V = S^2*U := Classical.choose_spec hd
      have hnot : ¬ Squarefree U := fun hh =>
        hne (monic_squarefree_quotient_unique (hW _ hs) hS₀ hh hU₀ (hu.symm.trans hV))
      rw [squarePeelMu_of_eq (hW _ hs).ne_zero hu]
      simp [muK, hnot]
    · simp [squarePeelMu, hd]


/-- On an individual residue class, the signed square contribution is
ordinary Möbius for the transformed coefficients. -/
theorem squarePeelMu_on_class [Fintype K] {d : ℕ} (Q A B B₀ S F₀ H : K[X])
    (c : Fin d → K[X]) (hS : S ≠ 0) (h₀ : linearized Q A B c F₀ = S^2*B₀) :
    squarePeelMu (linearized Q A B c (F₀+S^2*H)) S =
      muK (linearized Q A B₀ (squareQuotientCoefficients S c) H) :=
  squarePeelMu_of_eq hS (linearized_square_quotient_class _ _ _ _ _ _ _ _ h₀)

omit [CharP K 2] in
theorem abs_squarePeelMu_le_indicator [Fintype K] (V S : K[X]) :
    |(squarePeelMu V S : ℝ)| ≤ if S^2 ∣ V then 1 else 0 := by
  classical
  by_cases hd : S^2 ∣ V
  · simp only [squarePeelMu, dite_eq_left hd, ite_eq_left hd]
    exact_mod_cast abs_muK_le_one (Classical.choose hd)
  · simp [squarePeelMu, hd]

omit [CharP K 2] in
/-- Conditional finite transfer: short Möbius contributions stay signed
within each square divisor, whereas only the tail uses absolute values.
The hypothesis on the short sums is not inferred from the tail. -/
theorem finite_liouville_split_bound [Fintype K] {ι : Type*}
    (I : Finset ι) (Wshort Wtail : Finset K[X]) (V : ι → K[X])
    (hd : Disjoint Wshort Wtail)
    (hmon : ∀ S ∈ Wshort ∪ Wtail, S.Monic)
    (hcap : ∀ i ∈ I, ∃ S ∈ Wshort ∪ Wtail, ∃ U, Squarefree U ∧ V i = S^2*U) :
    |∑ i ∈ I, (lambdaK (V i) : ℝ)| ≤
      (∑ S ∈ Wshort, |∑ i ∈ I, (squarePeelMu (V i) S : ℝ)|) +
      ∑ S ∈ Wtail, ∑ i ∈ I, if S^2 ∣ V i then (1 : ℝ) else 0 := by
  classical
  have he : ∑ i ∈ I, (lambdaK (V i) : ℝ) =
      ∑ i ∈ I, ∑ S ∈ Wshort ∪ Wtail, (squarePeelMu (V i) S : ℝ) := by
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨S, hs, U, hu, he⟩ := hcap i hi
    exact_mod_cast liouville_eq_sum_squarePeelMu _ hmon hs hu he
  rw [he, Finset.sum_comm, Finset.sum_union hd]
  refine (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun S _ => ?_))
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i _ => abs_squarePeelMu_le_indicator (V i) S))


omit [CharP K 2] in
/-- Multiplying the value by its fixed leading boundary makes the
additive part a square. This identity is for Liouville and does not
discard any congruence classes of the original value. -/
theorem liouville_remove_leading_boundary [Fintype K] {d : ℕ}
    (Q A B F : K[X]) (c : Fin d → K[X]) (hQ : Q ≠ 0) :
    lambdaK (linearized Q A B c F) =
      lambdaK Q * lambdaK (linearized 1 (Q*A) (Q*B) (fun j => Q*c j) F) := by
  classical
  have he : Q * linearized Q A B c F =
      linearized 1 (Q*A) (Q*B) (fun j => Q*c j) F := by
    unfold linearized
    have hs : (∑ j : Fin d, (Q*c j*frobIter (j : ℕ) F)^2) =
        Q^2 * ∑ j : Fin d, (c j*frobIter (j : ℕ) F)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hs]
    ring
  rw [liouville_boundary_transfer _ _ hQ, he]

/-- For a nonzero odd coordinate it suffices to sum through the
ordinary range plus a fixed-width strip, regardless of the additive
polynomial's degree. -/
theorem exists_bounded_monic_squarefree_quotient [Fintype K] {d n : ℕ}
    (A B : K[X]) (F : MonicDegK K n) (c : Fin d → K[X])
    (hD : split1K (A*F.val+B) ≠ 0) :
    ∃ S U : K[X], S.Monic ∧ Squarefree U ∧ linearized 1 A B c F.val = S^2 * U ∧
      S.natDegree ≤ n/2 + max A.natDegree B.natDegree := by
  have hV : linearized 1 A B c F.val ≠ 0 := by
    intro hz
    apply hD
    rw [← odd_linearized A B c F.val, hz]
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using (split1_sq (0 : K[X]))
  obtain ⟨S,U,hS,hU,hVeq⟩ := exists_monic_squarefree_quotient hV
  have hd : S^2 ∣ linearized 1 A B c F.val := ⟨U,hVeq⟩
  have h := square_divisor_degree_strip c hD hd
  rw [F.property.2] at h
  refine ⟨S,U,hS,hU,hVeq,?_⟩
  rcases le_total (A.natDegree+n) B.natDegree with h'|h'
  · rw [max_eq_right h'] at h
    have hh := le_max_right A.natDegree B.natDegree
    omega
  · rw [max_eq_left h'] at h
    have hh := le_max_left A.natDegree B.natDegree
    omega


/-- The zero-odd-coordinate fiber may be added or removed from a
bounded signed short sum at a cost uniform over the summand. -/
theorem zero_odd_addback_normalized_le [Fintype K] {d n : ℕ} (A B : K[X])
    (c : Fin d → K[X]) (hA : A ≠ 0) (f : MonicDegK K n → ℝ)
    (hf : ∀ F, |f F| ≤ 1) :
    |(∑ F ∈ @Finset.univ _ (fintypeMonicDegK K n), f F) -
      ∑ F ∈ (@Finset.univ _ (fintypeMonicDegK K n)).filter
      (fun F : MonicDegK K n => split1K (linearized 1 A B c F.val) ≠ 0), f F| /
        (qK K : ℝ)^n ≤ (1/(qK K : ℝ))^(n/2) := by
  classical
  let : Fintype (MonicDegK K n) := fintypeMonicDegK K n
  let D (F : MonicDegK K n) : Prop := split1K (linearized 1 A B c F.val) = 0
  let I := Finset.univ.filter D
  let J := Finset.univ.filter (fun F => ¬D F)
  change |(∑ F, f F) - ∑ F ∈ J, f F| / (qK K : ℝ)^n ≤ _
  have hs : (∑ F ∈ I, f F) + ∑ F ∈ J, f F = ∑ F, f F :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  rw [← hs, add_sub_cancel_right]
  have hb : |∑ F ∈ I, f F| ≤ (I.card : ℝ) := by
    calc
      _ ≤ ∑ F ∈ I, |f F| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _F ∈ I, (1 : ℝ) := Finset.sum_le_sum (fun F _ => hf F)
      _ = _ := by simp
  have hI : I.card = Nat.card {F : MonicDegK K n // D F} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hI] at hb
  exact (div_le_div_of_nonneg_right hb (by positivity)).trans
    (zero_odd_fiber_mass_le (n := n) A B c hA)

end SuperPolyChar2.Part51LambdaTransfer
