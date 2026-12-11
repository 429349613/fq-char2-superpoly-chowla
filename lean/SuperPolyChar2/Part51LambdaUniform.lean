import SuperPolyChar2.Part51Main
import SuperPolyChar2.Part51LambdaAsymptotic
import SuperPolyChar2.Part34a1SquareDivisorReduction

/-! # Uniform square-root multiplicities for Liouville Type I -/

namespace SuperPolyChar2.Part51LambdaUniform

open scoped Classical
open Polynomial SuperPolyChar2.Part51 SuperPolyChar2.Part51LambdaTail
open SuperPolyChar2.Part51LambdaTransfer SuperPolyChar2.Part51LambdaAsymptotic
open SuperPolyChar2.Part51BoundaryTransfer SuperPolyChar2.Part51TypeITransfer
open SuperPolyChar2.Part34 SuperPolyChar2.Part51Schedule
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B
open Char2Chowla.Part1 Char2Chowla.Part29b Char2Chowla.Part27a3A

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Multiplying the linear coefficient by a modulus does not increase the
root weight when primes of that modulus never occur in any value. -/
theorem square_rootBox_le_fixed_linear {d : ℕ} {S Q A B M : K[X]}
    (c : Fin d → K[X]) (hS : S.Monic) (hA : A ≠ 0) (hM : M ≠ 0)
    (havoid : ∀ P : K[X], Prime P → P ∣ M → ∀ F : K[X],
      ¬ P ∣ linearized Q (A*M) B c F) :
    Nat.card (ValueRootBox Q (A*M) B c (S^2)) ≤
      (2 ^ d) ^ (irredSuppK S).card * badPrimeRootFactor A := by

  classical
  let U := irredSuppK S
  let M' (P : K[X]) := P ^ (multK S P * 2)
  let W (P : K[X]) := qK K ^ ((2 * multK A P + 1) * P.natDegree)
  have hm : ∀ P ∈ U, (M' P).Monic := fun P hP => (monic_of_mem_irredSuppK hP).pow _
  have hp (P : K[X]) (hP : P ∈ U) : Prime P := prime_of_mem_irredSuppK hP
  have hpS (P : K[X]) (hP : P ∈ U) : P ∣ S := ((mem_irredSuppK_iff hS.ne_zero).mp hP).2.2
  have hc : ∀ P ∈ U, ∀ R ∈ U, P ≠ R → IsCoprime (M' P) (M' R) := by
    intro P hP R hR hne
    have h : IsCoprime P R := (hp P hP).irreducible.coprime_iff_not_dvd.mpr (fun hd =>
      hne (eq_of_monic_of_associated (monic_of_mem_irredSuppK hP) (monic_of_mem_irredSuppK hR)
        ((hp P hP).irreducible.associated_of_dvd (hp R hR).irreducible hd)))
    exact h.pow_left.pow_right
  have hprod : S^2 = ∏ P ∈ U, M' P := by
    conv_lhs => rw [monic_eq_prod_irredSuppK hS]
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun P _ => (pow_mul P _ 2).symm)
  have hqpos : 0 < qK K := by
    change 0 < Fintype.card K
    exact Fintype.card_pos
  rw [hprod]
  calc
    _ ≤ ∏ P ∈ U, Nat.card (ValueRootBox Q (A*M) B c (M' P)) :=
      valueRootBox_coprime_prod_le Q (A*M) B c U M' hm hc
    _ ≤ ∏ P ∈ U, 2^d * (if P ∣ A then W P else 1) := by
      refine Finset.prod_le_prod (fun P hP => ?_)
      by_cases hPM : P ∣ M
      · let _ : IsEmpty (ValueRootBox Q (A*M) B c (M' P)) := ⟨fun x =>
          havoid P (hp P hP) hPM x.val
            ((dvd_pow_self P (by
              have := multK_pos_of_mem_irredSuppK hP
              omega : multK S P * 2 ≠ 0)).trans x.property.2)⟩
        simp
      have hmult : multK (A*M) P = multK A P := by
        rw [multK_mul hA hM]
        have hp0 : multK M P = 0 := by
          have hh := dvd_iff_multK_pos (monic_of_mem_irredSuppK hP) (hp P hP) hM
          exact Nat.eq_zero_of_not_pos (fun h => hPM (hh.mpr h))
        rw [hp0,add_zero]

      by_cases hPA : P ∣ A
      · rw [ite_eq_left hPA]
        exact (by
          have h := valueRootBox_prime_pow_le (Q := Q) (B := B) (k := multK S P * 2) c (monic_of_mem_irredSuppK hP) (hp P hP) (mul_ne_zero hA hM)
          rw [hmult] at h
          exact h.trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)))

      · rw [ite_eq_right hPA, mul_one]
        have hpos : 0 < multK S P :=
          (dvd_iff_multK_pos (monic_of_mem_irredSuppK hP) (hp P hP) hS.ne_zero).mp (hpS P hP)
        simpa only [M', ValueRootBox, natDegree_pow] using
          hensel_good_root_class_card c (monic_of_mem_irredSuppK hP) (hp P hP) (fun h => (hp P hP).dvd_mul.mp h |>.elim hPA hPM)
            (Nat.mul_pos hpos (by decide : 0 < 2))
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.prod_filter]
      apply Nat.mul_le_mul_left
      apply Finset.prod_le_prod_of_subset_of_one_le
      · intro P hP
        rcases Finset.mem_filter.mp hP with ⟨hpU, hpA⟩
        exact (mem_irredSuppK_iff hA).mpr
          ⟨monic_of_mem_irredSuppK hpU, (hp P hpU).irreducible, hpA⟩
      · intro P _ _
        exact Nat.one_le_pow _ _ hqpos


set_option maxHeartbeats 400000 in
/-- Root bounds in the monic layer for every square divisor, with the
same fixed correction and the exact transition at degree n. -/
theorem monic_square_dvd_card_le_fixed {d n : ℕ} {S Q A B M : K[X]}
    (c : Fin d → K[X]) (hS : S.Monic) (hA : A ≠ 0) (hM : M ≠ 0)
    (havoid : ∀ P : K[X], Prime P → P ∣ M → ∀ F : K[X],
      ¬ P ∣ linearized Q (A*M) B c F) :
    Nat.card {F : MonicDegK K n // S^2 ∣ linearized Q (A*M) B c F.val} ≤
      (2 ^ d) ^ (irredSuppK S).card * badPrimeRootFactor A *
        qK K ^ (n - 2*S.natDegree) := by
  have h := monic_value_dvd_card_le (n := n) Q (A*M) B (S^2) c (hS.pow _)
  calc
    _ ≤ Nat.card (ValueRootBox Q (A*M) B c (S^2)) *
        qK K ^ (n - (S^2).natDegree) := h
    _ ≤ ((2 ^ d) ^ (irredSuppK S).card * badPrimeRootFactor A) *
        qK K ^ (n - (S^2).natDegree) :=
      Nat.mul_le_mul_right _ (square_rootBox_le_fixed_linear c hS hA hM havoid)
    _ = _ := by rw [natDegree_pow]


/-- A single exponential envelope controls every shell, uniformly in the
coefficient polynomials Q and B. Only the fixed linear coefficient
appears in the bad-prime factor. -/
theorem squareDivisorShellMass_le_fixed {d : ℕ} (r : ℝ) (hr : 1 < r) :
    ∃ C : ℝ, ∀ (Q A B M : K[X]) (c : Fin d → K[X]) (n m : ℕ), A ≠ 0 → M ≠ 0 →
      (∀ P : K[X], Prime P → P ∣ M → ∀ F : K[X], ¬ P ∣ linearized Q (A*M) B c F) →
      squareDivisorShellMass Q (A*M) B c n m ≤
      C * (badPrimeRootFactor A : ℝ) * r^m *
        (qK K : ℝ)^m * (qK K : ℝ)^(n-2*m) / (qK K : ℝ)^n := by
  obtain ⟨C, hC⟩ := factor_weight_le_exp (K := K) (C := (2 : ℝ)^d)
    (by exact one_le_pow₀ (by norm_num)) hr
  refine ⟨C, ?_⟩
  classical
  intro Q A B M c n m hA hM havoid
  let : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  unfold squareDivisorShellMass
  calc
    _ ≤ ∑ _S : MonicDegK K m,
        C * r^m * (badPrimeRootFactor A : ℝ) *
          (qK K : ℝ)^(n-2*m) / (qK K : ℝ)^n := by
      apply Finset.sum_le_sum
      intro S _
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hroot := monic_square_dvd_card_le_fixed (Q := Q) (B := B) (n := n) c S.property.1 hA hM havoid
      rw [S.property.2] at hroot
      have hC' := hC _ S.property.1
      rw [S.property.2] at hC'
      have hroot' : (Nat.card {F : MonicDegK K n // S.val^2 ∣ linearized Q (A*M) B c F.val} : ℝ) ≤
          ((2 : ℝ)^d) ^ (irredSuppK S.val).card * (badPrimeRootFactor A : ℝ) *
            (qK K : ℝ)^(n-2*m) := by exact_mod_cast hroot
      exact hroot'.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC' (by positivity)) (by positivity))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, Nat.cast_pow]
      ring

omit [Fintype K] in
private theorem linearized_square_shift_dvd_at {d : ℕ} (Q A B S F H : K[X])
    (c : Fin d → K[X]) :
    S^2 ∣ linearized Q A B c (F+S^2*H)-linearized Q A B c F := by
  obtain ⟨U,hU⟩ : S^2 ∣ linearized Q A (0:K[X]) c (S^2*H) := by
    refine ⟨linearized Q A 0 (squareQuotientCoefficients S c) H, ?_⟩
    have h0 : linearized Q A (0:K[X]) c 0 = S^2*(0:K[X]) := by
      simp [linearized, frobIter_eq_pow]
    simpa using linearized_square_quotient_class Q A 0 0 S 0 H c h0
  refine ⟨U,?_⟩
  rw [← hU]
  unfold linearized
  simp only [mul_add, add_zero, frobIter_eq_pow]
  have hpow (j : Fin d) :
      (F+S^2*H)^(2^(j:ℕ)) = F^(2^(j:ℕ))+(S^2*H)^(2^(j:ℕ)) :=
    add_pow_char_pow _ _ 2 _
  simp only [hpow,mul_add,add_pow_char _ _ 2,Finset.sum_add_distrib]
  ring

/-- The short signed peel separates exactly into residue classes, and only
the actual square-root classes contribute to its absolute bound. -/
theorem short_peel_normalized_bound_at {d n : ℕ} (Q A B S : K[X]) (c : Fin d → K[X])
    (hS : S.Monic) (hn : 2*S.natDegree ≤ n) (b : ℝ)
    (hMu : ∀ F₀ B₀ : K[X], F₀.degree < ((S^2).natDegree : WithBot ℕ) →
      linearized Q A B c F₀ = S^2*B₀ →
      |monicAvg (n-2*S.natDegree) (fun H => (muK
        (linearized Q A B₀ (squareQuotientCoefficients S c) H) : ℝ))| ≤ b) :
    |monicAvg n (fun F => (squarePeelMu (linearized Q A B c F) S : ℝ))| ≤
      b * (Nat.card (ValueRootBox Q A B c (S^2)) : ℝ) / (qK K : ℝ)^(2*S.natDegree) := by
  classical
  let R := (S^2).natDegree
  have hR : R = 2*S.natDegree := natDegree_pow S 2
  let : Fintype (degreeLT K R) := fintypeDegreeLTK K R
  let k := n-R
  let : Fintype (MonicDegK K n) := fintypeMonicDegK K n
  let : Fintype (MonicDegK K k) := fintypeMonicDegK K k
  have hRn : R ≤ n := hR ▸ hn
  let w (F : K[X]) : ℝ := squarePeelMu (linearized Q A B c F) S
  let J := (Finset.univ : Finset (degreeLT K R)).filter (fun F₀ => S^2 ∣ linearized Q A B c F₀.val)
  let t (F₀ : degreeLT K R) : ℝ := ∑ H : MonicDegK K k, w (F₀.val+S^2*H.val)
  have hsum : (∑ F : MonicDegK K n, w F.val) = ∑ F₀ : degreeLT K R, t F₀ :=
    sum_monic_classes (hS.pow 2) hRn w
  have hcut : (∑ F₀ : degreeLT K R, t F₀) = ∑ F₀ ∈ J, t F₀ := by
    symm
    apply Finset.sum_filter_of_ne
    intro F₀ _ hne
    by_contra hbad
    apply hne
    apply Finset.sum_eq_zero
    intro H _
    have hdiv : ¬ S^2 ∣ linearized Q A B c (F₀.val+S^2*H.val) := fun h =>
      hbad (by simpa using dvd_sub h (linearized_square_shift_dvd_at Q A B S F₀.val H.val c))
    simp [w,squarePeelMu,hdiv]
  have ht (F₀ : degreeLT K R) (hJ : F₀ ∈ J) : |t F₀| ≤ b*(qK K : ℝ)^k := by
    obtain ⟨B₀,hB₀⟩ := (Finset.mem_filter.mp hJ).2
    have hpieces : t F₀ = ∑ H : MonicDegK K k, (muK
        (linearized Q A B₀ (squareQuotientCoefficients S c) H.val) : ℝ) := by
      apply Finset.sum_congr rfl
      intro H _
      dsimp only [w]
      exact_mod_cast squarePeelMu_on_class Q A B B₀ S F₀.val H.val c hS.ne_zero hB₀
    have h := hMu F₀.val B₀ (mem_degreeLT.mp F₀.property) hB₀
    rw [← hR] at h
    have hq' : 0 < (qK K : ℝ)^k := pow_pos qK_cast_pos _
    rw [monicAvg,abs_div,abs_of_pos hq',← hpieces] at h
    exact (div_le_iff₀ hq').mp h
  have hJ : J.card = Nat.card (ValueRootBox Q A B c (S^2)) := by
    let e : {x : degreeLT K R // x∈J} ≃ ValueRootBox Q A B c (S^2) :=
      { toFun := fun x => ⟨x.val.val,x.val.property,(Finset.mem_filter.mp x.property).2⟩
        invFun := fun x => ⟨⟨x.val,x.property.1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  have hM : |∑ F : MonicDegK K n, w F.val| ≤
      (Nat.card (ValueRootBox Q A B c (S^2)) : ℝ)*(b*(qK K : ℝ)^k) := by
    rw [hsum,hcut]
    calc
      _ ≤ ∑ F₀ ∈ J, |t F₀| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ J, b*(qK K : ℝ)^k := Finset.sum_le_sum (fun F₀ h => ht F₀ h)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hJ]
  have hq : 0 < (qK K : ℝ) := qK_cast_pos
  have hp : (qK K : ℝ)^n = (qK K : ℝ)^k*(qK K : ℝ)^(2*S.natDegree) := by
    rw [← pow_add]
    congr 1
    dsimp [k]
    omega
  rw [monicAvg,abs_div,abs_of_pos (pow_pos hq _)]
  change |∑ F : MonicDegK K n, w F.val| / (qK K : ℝ)^n ≤ _
  refine (div_le_div_of_nonneg_right hM (pow_nonneg hq.le _)).trans_eq ?_
  rw [hp]
  field_simp

omit [Fintype K] [CharP K 2] in
private theorem leading_mul_linearized {d : ℕ} (Q A B F : K[X]) (c : Fin d → K[X]) :
    Q * linearized Q A B c F =
      linearized 1 (Q*A) (Q*B) (fun j => Q*c j) F := by
  classical
  unfold linearized
  have hs : (∑ j : Fin d, (Q*c j*frobIter (j : ℕ) F)^2) =
      Q^2 * ∑ j : Fin d, (c j*frobIter (j : ℕ) F)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs]
  ring

private theorem exists_bounded_peel_at {d n : ℕ} (Q A B : K[X])
    (F : MonicDegK K n) (c : Fin d → K[X])
    (hD : split1K (Q * linearized Q A B c F.val) ≠ 0) :
    ∃ S U : K[X], S.Monic ∧ Squarefree U ∧ linearized Q A B c F.val = S^2 * U ∧
      S.natDegree ≤ n/2 + max (Q*A).natDegree (Q*B).natDegree := by
  have hD' : split1K ((Q*A)*F.val+(Q*B)) ≠ 0 := by
    rwa [leading_mul_linearized, odd_linearized] at hD
  have hV : linearized Q A B c F.val ≠ 0 := by
    intro hz
    apply hD
    rw [hz, mul_zero]
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using (split1_sq (0 : K[X]))
  obtain ⟨S,U,hS,hU,hVeq⟩ := exists_monic_squarefree_quotient hV
  have hd : S^2 ∣ linearized 1 (Q*A) (Q*B) (fun j => Q*c j) F.val := by
    rw [← leading_mul_linearized, hVeq]
    exact ⟨Q*U, by ring⟩
  have h := square_divisor_degree_strip (fun j => Q*c j) hD' hd
  rw [F.property.2] at h
  refine ⟨S,U,hS,hU,hVeq,?_⟩
  rcases le_total ((Q*A).natDegree+n) (Q*B).natDegree with h'|h'
  · rw [max_eq_right h'] at h
    have hh := le_max_right (Q*A).natDegree (Q*B).natDegree
    omega
  · rw [max_eq_left h'] at h
    have hh := le_max_left (Q*A).natDegree (Q*B).natDegree
    omega


private theorem abs_finite_peel_le_one (W : Finset K[X]) (V : K[X])
    (hW : ∀ S ∈ W, S.Monic) :
    |∑ S ∈ W, (squarePeelMu V S : ℝ)| ≤ 1 := by
  classical
  by_cases hV : V=0
  · subst V
    have hz (S : K[X]) (hS : S ∈ W) : squarePeelMu 0 S=0 := by
      rw [squarePeelMu_of_eq (hW S hS).ne_zero (show (0:K[X])=S^2*0 by simp)]
      simp [muK]
    rw [Finset.sum_eq_zero (fun S hS => by rw [hz S hS,Int.cast_zero]),abs_zero]
    norm_num
  · obtain ⟨S,U,hS,hU,he⟩ := exists_monic_squarefree_quotient hV
    by_cases hmem : S∈W
    · have hsum := liouville_eq_sum_squarePeelMu W hW hmem hU he
      have hsum' : (lambdaK V : ℝ) = ∑ S ∈ W, (squarePeelMu V S : ℝ) := by exact_mod_cast hsum
      rw [← hsum']
      simp [lambdaK,hV,abs_pow]
    · have hz (T : K[X]) (hT : T∈W) : squarePeelMu V T=0 := by
        by_cases hdiv : T^2 ∣ V
        · obtain ⟨U',hU'⟩ := hdiv
          rw [squarePeelMu_of_eq (hW T hT).ne_zero hU']
          have hn : ¬ Squarefree U' := fun hh => hmem
            ((monic_squarefree_quotient_unique hS (hW T hT) hU hh (he.symm.trans hU')).symm ▸ hT)
          simp [muK,hn]
        · simp [squarePeelMu,hdiv]
      rw [Finset.sum_eq_zero (fun S hS => by rw [hz S hS,Int.cast_zero]),abs_zero]
      norm_num

private noncomputable def squareShell (m : ℕ) : Finset K[X] :=
  letI := fintypeMonicDegK K m
  (Finset.univ : Finset (MonicDegK K m)).image Subtype.val

omit [CharP K 2] in
private theorem mem_squareShell {S : K[X]} {m : ℕ} :
    S ∈ squareShell m ↔ S.Monic ∧ S.natDegree=m := by
  classical
  let : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  unfold squareShell
  constructor
  · intro hs
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hs
    exact s.property
  · intro hs
    exact Finset.mem_image.mpr ⟨(⟨S,hs⟩ : MonicDegK K m),Finset.mem_univ _,rfl⟩

private noncomputable def squareBox (L : Finset ℕ) : Finset K[X] :=
  L.biUnion squareShell

omit [CharP K 2] in
private theorem mem_squareBox {S : K[X]} {L : Finset ℕ} :
    S ∈ squareBox L ↔ S.Monic ∧ S.natDegree ∈ L := by
  classical
  simp only [squareBox, Finset.mem_biUnion,mem_squareShell]
  exact ⟨fun ⟨m,hm,hs,hsm⟩ => ⟨hs,hsm ▸ hm⟩,fun ⟨hm,hn⟩ => ⟨_,hn,hm,rfl⟩⟩

omit [CharP K 2] in
private theorem squareBox_sum (L : Finset ℕ) (f : K[X] → ℝ) :
    (∑ S ∈ squareBox L, f S) =
      ∑ m ∈ L, (letI := fintypeMonicDegK K m; ∑ S : MonicDegK K m, f S.val) := by
  classical
  unfold squareBox
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro m _
    let : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    unfold squareShell
    rw [Finset.sum_image (s := (Finset.univ : Finset (MonicDegK K m)))]
    exact fun _ _ _ _ h => Subtype.ext h
  · intro m _ j _ hmj
    refine Finset.disjoint_left.mpr fun S hm hj => hmj ?_
    exact ((mem_squareShell.mp hm).2.symm.trans (mem_squareShell.mp hj).2)

/-- The signed short part can be extended to all inputs. The cost of the
degenerate fibre is at most twice its mass, not its mass times the number
of candidate divisors. The remaining error is the actual tail shells. -/
theorem lambda_short_split_normalized_at {d n H : ℕ} (Q A B : K[X]) (c : Fin d → K[X])
    (hA : Q*A ≠ 0) :
    |monicAvg n (fun F => (lambdaK (linearized Q A B c F) : ℝ))| ≤
      (∑ S ∈ squareBox (Finset.range H),
        |monicAvg n (fun F => (squarePeelMu (linearized Q A B c F) S : ℝ))|) +
      (∑ m ∈ Finset.Icc H (n/2+max (Q*A).natDegree (Q*B).natDegree),
        squareDivisorShellMass Q A B c n m) + 2*(1/(qK K : ℝ))^(n/2) := by
  classical
  let : Fintype (MonicDegK K n) := fintypeMonicDegK K n
  let V (F : MonicDegK K n) := linearized Q A B c F.val
  let Short := squareBox (K:=K) (Finset.range H)
  let Tail := squareBox (K:=K) (Finset.Icc H (n/2+max (Q*A).natDegree (Q*B).natDegree))
  let f (F : MonicDegK K n) : ℝ := lambdaK (V F)
  let w (F : MonicDegK K n) (S : K[X]) : ℝ := squarePeelMu (V F) S
  let g (F : MonicDegK K n) : ℝ := ∑ S ∈ Short, w F S
  let T (F : MonicDegK K n) : ℝ := ∑ S ∈ Tail, if S^2 ∣ V F then 1 else 0
  let E (F : MonicDegK K n) : ℝ := if split1K (Q * V F)=0 then 2 else 0
  have hd : Disjoint Short Tail := by
    apply Finset.disjoint_left.mpr
    intro S hs ht
    have h₁ := Finset.mem_range.mp (mem_squareBox.mp hs).2
    have h₂ := (Finset.mem_Icc.mp (mem_squareBox.mp ht).2).1
    omega
  have hshort (S : K[X]) (hs : S∈Short) : S.Monic := (mem_squareBox.mp hs).1
  have htail (S : K[X]) (hs : S∈Tail) : S.Monic := (mem_squareBox.mp hs).1
  have hfg (F : MonicDegK K n) : |f F - g F| ≤ T F+E F := by
    by_cases hz : split1K (Q * V F)=0
    · have hf : |f F| ≤ 1 := by dsimp [f]; unfold lambdaK; split_ifs <;> simp [abs_pow]
      have hg : |g F| ≤ 1 := abs_finite_peel_le_one Short (V F) hshort
      have ht : 0 ≤ T F := Finset.sum_nonneg (fun S _ => by split <;> norm_num)
      have h := (abs_sub _ _).trans (add_le_add hf hg)
      simp only [E,ite_eq_left hz]
      linarith
    · obtain ⟨S,U,hS,hU,hV,hdeg⟩ := exists_bounded_peel_at Q A B F c hz
      have hs : S∈Short∪Tail := by
        by_cases hh : S.natDegree<H
        · exact Finset.mem_union_left _ (mem_squareBox.mpr ⟨hS,Finset.mem_range.mpr hh⟩)
        · exact Finset.mem_union_right _ (mem_squareBox.mpr ⟨hS,Finset.mem_Icc.mpr ⟨by omega,hdeg⟩⟩)
      have he := liouville_eq_sum_squarePeelMu (Short∪Tail)
        (fun S hs => (Finset.mem_union.mp hs).elim (hshort S) (htail S)) hs hU hV
      have he' : f F=∑ S ∈ Short∪Tail, w F S := by dsimp [f,w,V]; exact_mod_cast he
      rw [he',Finset.sum_union hd,← show g F=(∑ S∈Short,w F S) by rfl,add_sub_cancel_left,
        show E F=0 by simp [E,hz],add_zero]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun S _ => abs_squarePeelMu_le_indicator (V F) S))
  have hsum : |∑ F : MonicDegK K n, f F| ≤
      (∑ S ∈ Short, |∑ F : MonicDegK K n, w F S|)+
      (∑ F : MonicDegK K n, T F)+(∑ F : MonicDegK K n, E F) := by
    have he : (∑ F : MonicDegK K n, f F) = (∑ F : MonicDegK K n, g F) +
      (∑ F : MonicDegK K n, (f F-g F)) := by rw [Finset.sum_sub_distrib]; ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [add_assoc]
    apply add_le_add
    · dsimp only [g]
      rw [Finset.sum_comm]
      exact Finset.abs_sum_le_sum_abs _ _
    · exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun F _ => hfg F)).trans_eq
          (Finset.sum_add_distrib))
  have hq : 0 < (qK K : ℝ)^n := pow_pos qK_cast_pos _
  have htailEq : (∑ F : MonicDegK K n, T F)/(qK K : ℝ)^n =
      ∑ m ∈ Finset.Icc H (n/2+max (Q*A).natDegree (Q*B).natDegree), squareDivisorShellMass Q A B c n m := by
    dsimp only [T]
    rw [Finset.sum_comm,Finset.sum_div,squareBox_sum]
    apply Finset.sum_congr rfl
    intro m _
    unfold squareDivisorShellMass
    apply Finset.sum_congr rfl
    intro S _
    congr 1
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_ite]
    simp [V]
  have hE : (∑ F : MonicDegK K n, E F)/(qK K : ℝ)^n ≤ 2*(1/(qK K : ℝ))^(n/2) := by
    dsimp only [E]
    rw [Finset.sum_ite,Finset.sum_const,Finset.sum_const_zero,add_zero,nsmul_eq_mul]
    rw [← Fintype.card_subtype]
    have he := zero_odd_fiber_mass_le (n:=n) (Q*A) (Q*B) (fun j => Q*c j) hA
    rw [Nat.card_eq_fintype_card] at he
    simp only [← leading_mul_linearized] at he
    rw [mul_comm, mul_div_assoc]
    simpa only [V] using mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 2 by norm_num)
  simp only [monicAvg,abs_div,abs_of_pos hq]
  change |∑ F : MonicDegK K n, f F|/(qK K : ℝ)^n ≤ _
  apply (div_le_div_of_nonneg_right hsum hq.le).trans
  rw [add_div,add_div,Finset.sum_div,htailEq]
  exact add_le_add_right hE _

/-- A single fixed Euler factor controls all short signed residue sums. -/
theorem lambda_normalized_euler_tail_fixed {d n H : ℕ} (Q A B M : K[X]) (c : Fin d → K[X])
    (hQ : Q ≠ 0) (hA : A ≠ 0) (hM : M ≠ 0)
    (havoid : ∀ P : K[X], Prime P → P ∣ M → ∀ F : K[X], ¬ P ∣ linearized Q (A*M) B c F)
    (hH : 2*H ≤ n) (b : ℝ) (hb : 0 ≤ b)
    (hMu : ∀ S F₀ B₀ : K[X], S.Monic → S.natDegree < H →
      F₀.degree < ((S^2).natDegree : WithBot ℕ) → linearized Q (A*M) B c F₀ = S^2*B₀ →
      |monicAvg (n-2*S.natDegree) (fun H => (muK
        (linearized Q (A*M) B₀ (squareQuotientCoefficients S c) H) : ℝ))| ≤ b) :
    |monicAvg n (fun F => (lambdaK (linearized Q (A*M) B c F) : ℝ))| ≤
      b * (badPrimeRootFactor A : ℝ) * (∑' m, squareEulerLayer (K:=K) ((2:ℝ)^d) m) +
      (∑ m ∈ Finset.Icc H (n/2+max (Q*(A*M)).natDegree (Q*B).natDegree),
        squareDivisorShellMass Q (A*M) B c n m) + 2*(1/(qK K : ℝ))^(n/2) := by
  have hsum := lambda_short_split_normalized_at (H:=H) (n:=n) Q (A*M) B c (mul_ne_zero hQ (mul_ne_zero hA hM))
  apply hsum.trans
  apply add_le_add_left
  apply add_le_add_left
  calc
    _ ≤ ∑ S ∈ squareBox (Finset.range H),
          b * (badPrimeRootFactor A : ℝ) * ((2:ℝ)^d)^(irredSuppK S).card /
            (qK K : ℝ)^(2*S.natDegree) := by
      apply Finset.sum_le_sum
      intro S hS
      obtain ⟨hm,h⟩ := mem_squareBox.mp hS
      have h' := Finset.mem_range.mp h
      have hbS := short_peel_normalized_bound_at Q (A*M) B S c hm (by omega) b
        (fun F₀ B₀ hF₀ hB₀ => hMu S F₀ B₀ hm h' hF₀ hB₀)
      have hcount := square_rootBox_le_fixed_linear c hm hA hM havoid
      have hcount' : (Nat.card (ValueRootBox Q (A*M) B c (S^2)) : ℝ) ≤
          (badPrimeRootFactor A : ℝ) * ((2:ℝ)^d)^(irredSuppK S).card := by
        rw [mul_comm (badPrimeRootFactor A : ℝ)]; exact_mod_cast hcount
      exact hbS.trans (by
        rw [mul_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcount' hb) (by positivity))
    _ = b*(badPrimeRootFactor A : ℝ) * ∑ m ∈ Finset.range H, squareEulerLayer (K:=K) ((2:ℝ)^d) m := by
      rw [squareBox_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      unfold squareEulerLayer
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      rw [S.property.2,mul_comm 2 m,pow_mul,mul_div_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (summable_squareEulerLayer (K:=K) (C:=(2:ℝ)^d) (one_le_pow₀ (by norm_num))).sum_le_tsum _
        (fun i _ => by unfold squareEulerLayer; exact Finset.sum_nonneg (fun _ _ => by positivity))

omit [Fintype K] [CharP K 2] [Field K] in
private theorem geo_Icc {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (H N : ℕ) :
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

/-- The strip inflation is paid only beyond the ordinary square-root range.
Thus an order-logarithmic cutoff still works when the strip width varies. -/
theorem squareShellTail_le_fixed {d : ℕ} (r : ℝ)
    (hr : 1 < r) (hrq : r < qK K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q A B M : K[X]) (c : Fin d → K[X]) (n H a : ℕ),
      A ≠ 0 → M ≠ 0 →
      (∀ P : K[X], Prime P → P ∣ M → ∀ F : K[X], ¬ P ∣ linearized Q (A*M) B c F) →
      ∑ m ∈ Finset.Icc H (n/2+a), squareDivisorShellMass Q (A*M) B c n m ≤
        C * (badPrimeRootFactor A : ℝ) *
          ((r/qK K)^H + (qK K : ℝ)^(2*a)*(r/qK K)^(n/2))/(1-r/qK K) := by
  obtain ⟨C₀,hC₀⟩ := squareDivisorShellMass_le_fixed (K:=K) (d:=d) r hr
  let C := max 0 C₀
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨C,hC,?_⟩
  intro Q A B M c n H a hA hM havoid
  let q : ℝ := qK K
  let ρ : ℝ := r/q
  have hq : 0 < q := qK_cast_pos
  have hq₁ : 1 ≤ q := by linarith
  have hρ : 0 ≤ ρ := div_nonneg (by linarith) hq.le
  have hρ' : ρ < 1 := (div_lt_one hq).mpr hrq
  let W : ℝ := C*(badPrimeRootFactor A : ℝ)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let L := Finset.Icc H (n/2+a)
  let f (m : ℕ) := squareDivisorShellMass Q (A*M) B c n m
  have henv (m b : ℕ) (hm : m ≤ n/2+b) : f m ≤ W * q^(2*b)*ρ^m := by
    have h := hC₀ Q A B M c n m hA hM havoid
    have he : m + (n-2*m) + m ≤ n+2*b := by omega
    have hp : q^(m+(n-2*m)+m) ≤ q^(n+2*b) := pow_le_pow_right₀ hq₁ he
    simp only [pow_add] at hp
    have hh : r^m*q^m*q^(n-2*m)/q^n ≤ q^(2*b)*ρ^m := by
      dsimp [ρ]
      rw [div_pow, ← mul_div_assoc]
      apply (div_le_div_iff₀ (pow_pos hq _) (pow_pos hq _)).2
      have hh := mul_le_mul_of_nonneg_left hp (pow_nonneg (by linarith : 0 ≤ r) m)
      convert hh using 1 <;> ring
    calc
      _ ≤ C₀*(badPrimeRootFactor A : ℝ)*(r^m*q^m*q^(n-2*m)/q^n) := by
        convert h using 1; ring
      _ ≤ W*(r^m*q^m*q^(n-2*m)/q^n) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (le_max_right 0 C₀) (by positivity)
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh hW
  have hsplit := Finset.sum_filter_add_sum_filter_not L (fun m => m ≤ n/2) f
  have hsmall : (∑ m ∈ L.filter (fun m => m ≤ n/2), f m) ≤ W*(ρ^H/(1-ρ)) := by
    calc
      _ ≤ ∑ m ∈ L.filter (fun m => m ≤ n/2), W*ρ^m := by
        apply Finset.sum_le_sum
        intro m hm
        simpa only [Nat.mul_zero, pow_zero, mul_one] using
          henv m 0 (by simpa only [add_zero] using (Finset.mem_filter.mp hm).2)
      _ ≤ ∑ m ∈ Finset.Icc H (n/2), W*ρ^m := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          obtain ⟨hmL,hmU⟩ := Finset.mem_filter.mp hm
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmL).1,hmU⟩
        · intros; positivity
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (geo_Icc hρ hρ' _ _) hW
  have hwide : (∑ m ∈ L.filter (fun m => ¬ m ≤ n/2), f m) ≤
      W*q^(2*a)*(ρ^(n/2)/(1-ρ)) := by
    calc
      _ ≤ ∑ m ∈ L.filter (fun m => ¬ m ≤ n/2), W*q^(2*a)*ρ^m := by
        apply Finset.sum_le_sum
        intro m hm
        exact henv m a (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      _ ≤ ∑ m ∈ Finset.Icc (n/2) (n/2+a), W*q^(2*a)*ρ^m := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          obtain ⟨hmL,hmU⟩ := Finset.mem_filter.mp hm
          exact Finset.mem_Icc.mpr ⟨le_of_lt (Nat.lt_of_not_ge hmU),(Finset.mem_Icc.mp hmL).2⟩
        · intros; positivity
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (geo_Icc hρ hρ' _ _) (by positivity)
  calc
    _ ≤ W*(ρ^H/(1-ρ)) + W*q^(2*a)*(ρ^(n/2)/(1-ρ)) := by
      change ∑ m ∈ L, f m ≤ _
      rw [← hsplit]
      exact add_le_add hsmall hwide
    _ = _ := by dsimp [W,q,ρ]; ring


omit [Fintype K] [CharP K 2] in
private theorem explicit_fixed_factor {d : ℕ} (Q A J M₀ B₀ : K[X]) (c : Fin d → K[X]) :
    let c' (j : Fin d) := c j * J^(2^(j:ℕ)-1) * M₀^(2^(j:ℕ))
    (∀ j, M₀ ∣ c' j) ∧ ∀ H : K[X],
      linearized Q A (J*B₀) c (J*M₀*H) =
        J * linearized (Q*J) (A*M₀) B₀ c' H := by
  dsimp
  constructor
  · intro j
    have hh : 2^(j:ℕ) ≠ 0 := pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)
    exact dvd_mul_of_dvd_right (dvd_pow_self _ hh) _
  · intro H
    rw [typeI_substitution]
    unfold linearized
    have hs : (∑ j : Fin d, (c j * frobIter (j : ℕ) (J*M₀) * frobIter (j : ℕ) H)^2) =
        J^2 * ∑ j : Fin d, (c j * J^(2^(j:ℕ)-1) * M₀^(2^(j:ℕ)) * frobIter (j : ℕ) H)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hFrob : frobIter (j:ℕ) (J*M₀) = J^(2^(j:ℕ)) * M₀^(2^(j:ℕ)) := by
        rw [frobIter_eq_pow,mul_pow]
      have he : 2^(j:ℕ)-1+1 = 2^(j:ℕ) := by
        have hh : 0 < 2^(j:ℕ) := pow_pos (by decide : 0 < (2:ℕ)) _
        omega
      have hJex : J^(2^(j:ℕ)) = J^(2^(j:ℕ)-1)*J := by
        rw [← pow_succ,he]
      rw [hFrob,hJex]
      ring
    rw [hs]
    ring

omit [CharP K 2] in
/-- Explicit residual Type I family with height at most linear in the
progression modulus. The prime avoidance goes together with this height
bound, rather than requiring a different existential witness. -/
theorem typeI_residual_data {d n h : ℕ} (Q A B M : K[X]) (c : Fin d → K[X])
    (hh : HeightLE Q A B c h) (hQ : Q.Monic) (hM : M.Monic) (hMn : M.natDegree ≤ n) :
    ∃ Q' B' M' : K[X], ∃ c' : Fin d → K[X], Q'.Monic ∧ M'.Monic ∧
      HeightLE Q' (A*M') B' c' (h+2^d*M.natDegree) ∧
      (∀ j, c j ≠ 0 → c' j ≠ 0) ∧
      (∀ P : K[X], Prime P → P ∣ M' → ∀ F : K[X], ¬ P ∣ linearized Q' (A*M') B' c' F) ∧
      |multipleAvg M n (fun F => (lambdaK (linearized Q A B c F):ℝ))| =
        |monicAvg (n-M.natDegree) (fun H => (lambdaK (linearized Q' (A*M') B' c' H):ℝ))| := by
  let J := monicGcdK M B
  obtain ⟨hJ,hM',hMe,hBe,hcop⟩ :=
    SuperPolyChar2.Part36b2a.coprime_quotient_by_monicGcdK (a:=M) (b:=B) hM
  let M' := M /ₘ J
  let B' := B /ₘ J
  let c' (j : Fin d) := c j * J^(2^(j:ℕ)-1) * M'^(2^(j:ℕ))
  obtain ⟨hd,hformula⟩ := explicit_fixed_factor Q A J M' B' c
  have hm : M.natDegree = J.natDegree + M'.natDegree := by
    rw [hMe]
    exact natDegree_mul hJ.ne_zero hM'.ne_zero
  have hb : B'.natDegree ≤ B.natDegree := by
    by_cases hz : B'=0
    · simp [hz]
    · rw [hBe,natDegree_mul hJ.ne_zero hz]
      omega
  obtain ⟨hq,ha,hb₀,hc⟩ := hh
  have hpow : 1 ≤ (2:ℕ)^d := Nat.one_le_of_lt (pow_pos (by decide) _)
  have hmD : M.natDegree ≤ 2^d*M.natDegree := by
    simpa only [one_mul] using Nat.mul_le_mul_right M.natDegree hpow
  refine ⟨Q*J,B',M',c',hQ.mul hJ,hM',?_,?_,?_,?_⟩
  · refine ⟨natDegree_mul_le.trans (by omega),natDegree_mul_le.trans (by omega),by omega,?_⟩
    intro j
    have hj : (2:ℕ)^(j:ℕ) ≤ 2^d := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt j.isLt)
    have hdeg : (c' j).natDegree ≤ (c j).natDegree +
        (2^(j:ℕ)-1)*J.natDegree + 2^(j:ℕ)*M'.natDegree := by
      exact natDegree_mul_le.trans (Nat.add_le_add
        (natDegree_mul_le.trans (by rw [natDegree_pow])) (by rw [natDegree_pow]))
    refine hdeg.trans ?_
    have hJm := Nat.mul_le_mul_right J.natDegree (Nat.sub_le (2^(j:ℕ)) 1 |>.trans hj)
    have hMm := Nat.mul_le_mul_right M'.natDegree hj
    rw [hm,Nat.mul_add]
    have := hc j
    omega
  · intro j hj
    exact mul_ne_zero (mul_ne_zero hj (pow_ne_zero _ hJ.ne_zero)) (pow_ne_zero _ hM'.ne_zero)
  · exact fun P hp hdiv H => typeI_removed_factor_residue Q A J M' B' P H c' hd hcop hp hdiv
  · rw [multipleAvg_eq_monicAvg hM hMn]
    have hlam (H : K[X]) : lambdaK (linearized Q A B c (M*H)) =
        lambdaK J*lambdaK (linearized (Q*J) (A*M') B' c' H) := by
      convert congrArg lambdaK (hformula H) using 1
      · rw [← hMe,← hBe]
      · rw [lambdaK_mul]
    have hj0 : J ≠ 0 := hJ.ne_zero
    have hj : |(lambdaK J:ℝ)|=1 := by simp [lambdaK,hj0,abs_pow]
    unfold monicAvg
    simp only [hlam,Int.cast_mul,← Finset.mul_sum]
    rw [mul_div_assoc,abs_mul,hj,one_mul]


/-- A square in the leading factor is absorbed into every additive
coefficient before invoking the squarefree Möbius bound. -/
theorem mobius_bound_monic_leading {d h n : ℕ} {Q A B : K[X]} {c : Fin (d+1) → K[X]}
    {C : ℝ} (hMu : HeightUniformEstimate K d (fun P => (muK P : ℝ)) C)
    (hh : HeightLE Q A B c h) (hQ : Q.Monic) (hA : A ≠ 0) (hc : c (Fin.last d) ≠ 0)
    (hn : 0 < n) :
    |monicAvg n (fun F => (muK (linearized Q A B c F) : ℝ))| ≤
      C * ((↑(2*h) : ℝ)+1+decayScale n)/n := by
  obtain ⟨U,R,hU,hR,hQe⟩ := exists_monic_squarefree_quotient hQ.ne_zero
  have hRm : R.Monic := by
    have hm : (U^2*R).Monic := hQe ▸ hQ
    exact (hU.pow 2).of_mul_monic_left hm
  have hdeg : Q.natDegree = 2*U.natDegree+R.natDegree := by
    rw [hQe,natDegree_mul (pow_ne_zero _ hU.ne_zero) hR.ne_zero,natDegree_pow]
  let c' (j : Fin (d+1)) := U*c j
  have hne : c' (Fin.last d) ≠ 0 := mul_ne_zero hU.ne_zero hc
  have hh' : HeightLE R A B c' (2*h) := by
    obtain ⟨hq,ha,hb,hc⟩ := hh
    refine ⟨by omega,by omega,by omega,?_⟩
    intro j
    have := hc j
    exact natDegree_mul_le.trans (by omega)
  have he (F : K[X]) : linearized Q A B c F = linearized R A B c' F := by
    rw [hQe]
    unfold linearized
    have hs : (∑ j : Fin (d+1), (c' j*frobIter (j:ℕ) F)^2) =
        U^2 * ∑ j : Fin (d+1), (c j*frobIter (j:ℕ) F)^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by dsimp [c']; ring)
    rw [hs]
    ring
  simpa only [← he] using hMu R A B c' (2*h) n hh' hRm hR hA hne hn

omit [Fintype K] [CharP K 2] in
private theorem square_height_at {d h H : ℕ} (Q A B S F₀ U : K[X]) (c : Fin d → K[X])
    (hh : HeightLE Q A B c h) (hS : S.Monic) (hSH : S.natDegree < H)
    (hr : F₀.degree < ((S^2).natDegree : WithBot ℕ))
    (he : linearized Q A B c F₀ = S^2*U) :
    HeightLE Q A U (squareQuotientCoefficients S c) (3*h+2^(d+2)*H) := by
  obtain ⟨hq,ha,hb,hc⟩ := hh
  have hF : F₀.natDegree ≤ 2*H := by
    by_cases hz : F₀=0
    · simp [hz]
    · rw [degree_eq_natDegree hz,natDegree_pow] at hr
      have hh : F₀.natDegree < 2*S.natDegree := by exact_mod_cast hr
      omega
  have hbound : (linearized Q A B c F₀).natDegree ≤ 3*h+2^(d+2)*H := by
    unfold linearized
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · have hsum : (∑ j : Fin d, (c j * frobIter (j:ℕ) F₀)^2).natDegree ≤
            2*h+2^(d+2)*H := by
          apply natDegree_sum_le_of_forall_le
          intro j _
          rw [natDegree_pow,frobIter_eq_pow]
          have hp : 2^(j:ℕ) ≤ (2:ℕ)^d := Nat.pow_le_pow_right (by decide) (le_of_lt j.isLt)
          have ht := natDegree_mul_le_of_le (p:=c j) (q:=F₀^(2^(j:ℕ))) (hc j)
            (natDegree_pow_le_of_le _ hF)
          exact (Nat.mul_le_mul_left _ ht).trans (by rw [pow_add]; norm_num; nlinarith)
        exact natDegree_mul_le.trans ((Nat.add_le_add hq hsum).trans (by omega))
      · have hx := natDegree_mul_le_of_le (p:=A) (q:=F₀) ha hF
        have hp : 2 ≤ (2:ℕ)^(d+2) := by
          simpa only [pow_one] using Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 1≤d+2)
        exact hx.trans (by nlinarith)
    · exact hb.trans (by omega)
  refine ⟨by omega,by omega,?_,?_⟩
  · by_cases hz : U=0
    · simp [hz]
    · rw [he,natDegree_mul (pow_ne_zero _ hS.ne_zero) hz] at hbound
      omega
  · intro j
    have hp : (2:ℕ)^d ≤ 2^(d+2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hx := squareQuotientCoefficients_degree_le S c j
    refine hx.trans ?_
    have ht := Nat.mul_le_mul (Nat.sub_le (2^d) 1 |>.trans hp) (by omega : S.natDegree≤H)
    exact (Nat.add_le_add (hc j) ht).trans (by omega)


open Filter

set_option maxHeartbeats 1800000 in
/-- Height-uniform Möbius input yields one Type I Liouville constant for
all monic progression moduli. Small moduli use the short Möbius peel;
large moduli use the trivial bound. -/
theorem uniform_typeI_lambda_of_mu {d h : ℕ} {Q A B : K[X]} {c : Fin (d+1) → K[X]}
    (hh : HeightLE Q A B c h) (hQ : Q.Monic) (hA : A ≠ 0)
    (hc : c (Fin.last d) ≠ 0) {Cmu : ℝ} (hCm : 0 ≤ Cmu)
    (hMu : HeightUniformEstimate K d (fun F => (muK F : ℝ)) Cmu) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (M : K[X]), M.Monic →
      |multipleAvg M n (fun F => (lambdaK (linearized Q A B c F) : ℝ))| ≤
        C * targetRate M.natDegree n := by
  let q : ℝ := qK K
  have hq : 1 < q := by
    change (1:ℝ)<(Fintype.card K:ℝ)
    exact_mod_cast (Fintype.one_lt_card (α:=K))
  let r := Real.sqrt q
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r^2=q := Real.sq_sqrt (by linarith)
  have hr : 1 < r := by nlinarith
  have hrq : r < q := by nlinarith
  have hqeq : r/q = r⁻¹ := by
    rw [← hrr]
    field_simp
  let ρ := r/q
  have hρ0 : 0 ≤ ρ := div_nonneg hr0 (by linarith)
  have hρ1 : ρ < 1 := (div_lt_one (by linarith)).mpr hrq
  have hlogr := Real.log_pos hr
  obtain ⟨Ctail,hCt,htail⟩ := squareShellTail_le_fixed (K:=K) (d:=d+1) r hr hrq
  let p : ℕ := 2^(d+1)
  have hp : 1 ≤ p := by dsimp [p]; exact Nat.one_le_of_lt (pow_pos (by decide) _)
  let R : ℝ := 2*(2/Real.log r+1)
  have hRp : 0 ≤ R := by dsimp [R]; positivity
  let P : ℝ := 6*h+6*p+2*2^(d+3)*R+2
  have hP : 0 ≤ P := by dsimp [P]; positivity
  let E : ℝ := (badPrimeRootFactor A : ℝ)*(∑' m, squareEulerLayer (K:=K) ((2:ℝ)^(d+1)) m)
  have hE : 0 ≤ E := by
    apply mul_nonneg (Nat.cast_nonneg _)
    exact tsum_nonneg (fun i => by unfold squareEulerLayer; exact Finset.sum_nonneg (fun _ _ => by positivity))
  let T := Ctail*(badPrimeRootFactor A : ℝ)/(1-ρ)
  have hT : 0 ≤ T := div_nonneg (by positivity) (sub_nonneg.mpr hρ1.le)
  let C := 128*(p:ℝ)+((2*Cmu*P)*E+2*T+2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n:ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop _
  filter_upwards [eventually_cutoff_slack (C:=0) (by norm_num) hr,hlog,
    eventually_ge_atTop (2:ℕ),eventually_ge_atTop (128*h)] with n hcut hln hn hhn
  intro M hM
  let m := M.natDegree
  have hn' : (0:ℝ) < n := by positivity
  have hrpos := targetRate_nonneg m n
  have hCbig : 128*(p:ℝ) ≤ C := le_add_of_nonneg_right (by positivity)
  by_cases hMn : m ≤ n
  · by_cases hsmall : 128*p*m ≤ n
    · obtain ⟨Q',B',M',c',hQ',hM',hh',hcc,havoid,he⟩ :=
        typeI_residual_data Q A B M c hh hQ hM hMn
      rw [he]
      let n' := n-m
      let u := h+p*m
      let a := max (Q'*(A*M')).natDegree (Q'*B').natDegree
      let H := tailCutoff r n
      change HeightLE Q' (A*M') B' c' u at hh'
      have hsmul : 128*(p*m) ≤ n := by simpa only [Nat.mul_assoc] using hsmall
      have hm' : 128*m ≤ n := by
        have hpm : m ≤ p*m := by simpa only [one_mul] using Nat.mul_le_mul_right m hp
        omega
      have hH₀ : 16*H ≤ n := by
        have h : (16*H:ℝ) ≤ n := by linarith only [hcut.1]
        exact_mod_cast h
      have hu : 64*u ≤ n := by dsimp [u]; omega
      have ha : a ≤ 2*u := by
        refine max_le ?_ ?_
        · exact natDegree_mul_le.trans (by have := hh'.1; have := hh'.2.1; omega)
        · exact natDegree_mul_le.trans (by have := hh'.1; have := hh'.2.2.1; omega)
      have hslack : 4*a+H ≤ n'/2 := by dsimp [n']; omega
      have hH : (H:ℝ) ≤ R*decayScale n := by
        have hl : Real.log ((n:ℝ)+1) ≤ Real.log (n:ℝ)+1 := by
          have h := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/(n:ℝ) by positivity)
          rw [Real.log_div (by positivity) (by positivity)] at h
          have hfrac : ((n:ℝ)+1)/(n:ℝ) ≤ 2 := (div_le_iff₀ hn').mpr (by
            have hbn : (2:ℝ) ≤ n := by exact_mod_cast hn
            linarith)
          linarith
        have hli : Real.log (n:ℝ) ≤ decayScale n := by
          unfold decayScale
          apply Real.le_sqrt_of_sq_le
          have hlogn := Real.log_le_sub_one_of_pos hn'
          nlinarith only [mul_le_mul_of_nonneg_left
            (show Real.log (n:ℝ) ≤ n by linarith) (show 0 ≤ Real.log (n:ℝ) by linarith)]
        have ht := (tailCutoff_bounds hr n).1
        have hhl : Real.log ((n:ℝ)+1) ≤ 2*decayScale n := by linarith
        have hs1 := one_le_decayScale hn
        dsimp [R]
        dsimp [H]
        nlinarith only [show (2:ℝ)/Real.log r ≥ 0 by positivity,
          mul_le_mul_of_nonneg_left hhl (show 0 ≤ 2/Real.log r by positivity),hs1,
          show (tailCutoff r n:ℝ) < (2/Real.log r)*Real.log ((n:ℝ)+1)+1 by
            convert ht using 1; ring]
      have hshort : ∀ S F₀ U : K[X], S.Monic → S.natDegree < H →
          F₀.degree < ((S^2).natDegree : WithBot ℕ) →
          linearized Q' (A*M') B' c' F₀ = S^2*U →
          |monicAvg (n'-2*S.natDegree) (fun F => (muK
            (linearized Q' (A*M') U (squareQuotientCoefficients S c') F) : ℝ))| ≤
            (2*Cmu*P)*targetRate m n := by
        intro S F₀ U hS hSH hF hvalue
        let k := n'-2*S.natDegree
        have hk : 0 < k := by dsimp [k,n']; omega
        have hkn : k ≤ n := by dsimp [k,n']; omega
        have hnk : n ≤ 2*k := by dsimp [k,n']; omega
        have hk' : (0:ℝ) < k := by positivity
        have hn2k : (n:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast hnk
        let v := 3*u+2^((d+1)+2)*H
        have hhS : HeightLE Q' (A*M') U (squareQuotientCoefficients S c') v :=
          square_height_at Q' (A*M') B' S F₀ U c' hh' hS hSH hF hvalue
        have hcS : squareQuotientCoefficients S c' (Fin.last d) ≠ 0 :=
          mul_ne_zero (hcc _ hc) (pow_ne_zero _ hS.ne_zero)
        have hb := mobius_bound_monic_leading hMu hhS hQ' (mul_ne_zero hA hM'.ne_zero) hcS hk
        have hsm := decayScale_mono (Nat.one_le_of_lt hk) hkn
        have h1 := one_le_decayScale hn
        have hmr : 0 ≤ (m:ℝ) := by positivity
        have hN : ((↑(2*v) : ℝ)+1+decayScale k) ≤ P*(m+decayScale n) := by
          dsimp [P,v,u]
          push_cast
          have hHR := mul_le_mul_of_nonneg_left hH (show (0:ℝ) ≤ 2*2^(d+3) by positivity)
          have hA₁ := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ m+decayScale n by linarith)
            (show (0:ℝ) ≤ 6*h by positivity)
          have hA₂ := mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ m+decayScale n by linarith)
            (show (0:ℝ) ≤ 6*p by positivity)
          have hA₃ := mul_le_mul_of_nonneg_left (show decayScale n ≤ m+decayScale n by linarith)
            (show (0:ℝ) ≤ 2*2^(d+3)*R by positivity)
          have hA₄ : 1+decayScale k ≤ 2*(m+decayScale n) := by linarith
          have he : d+1+2=d+3 := by omega
          rw [he]
          nlinarith only [hHR,hA₁,hA₂,hA₃,hA₄]
        refine hb.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN hCm) hk'.le).trans ?_)
        change _ ≤ (2*Cmu*P)*((↑m+decayScale n)/n)
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ hk' hn').2
        have hN0 : 0 ≤ Cmu*P*(m+decayScale n) := by positivity
        calc
          _ ≤ (Cmu*P*(m+decayScale n))*(2*k) := by
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hn2k hN0
          _ = _ := by ring
      have hfull := lambda_normalized_euler_tail_fixed (n:=n') (H:=H) Q' A B' M' c'
        hQ'.ne_zero hA hM'.ne_zero havoid (by dsimp [n']; omega)
        ((2*Cmu*P)*targetRate m n) (by positivity) hshort
      refine hfull.trans ?_
      have hwide : q^(2*a)*ρ^(n'/2) ≤ ρ^H := by
        have hpow : q^(2*a)*ρ^(4*a)=1 := by
          have hh : q*ρ^2=1 := by dsimp [ρ]; rw [hqeq,← hrr]; field_simp
          have hf : 4*a=2*(2*a) := by omega
          rw [hf,pow_mul ρ 2 (2*a),← mul_pow,hh,one_pow]
        calc
          _ ≤ q^(2*a)*ρ^(4*a+H) := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hρ0 hρ1.le hslack) (by positivity)
          _ = ρ^H := by rw [pow_add,← mul_assoc,hpow,one_mul]
      have hR : ρ^H ≤ ((n:ℝ)+1)⁻¹^2 := by
        dsimp [ρ,H]
        rw [hqeq,inv_pow]
        exact (tailCutoff_bounds hr n).2
      have hRt : ((n:ℝ)+1)⁻¹^2 ≤ targetRate m n := by
        refine le_trans ?_ (targetRate_ge_inv hn hln)
        rw [inv_pow]
        exact inv_anti₀ hn' (by nlinarith)
      have hZ : (1/q)^(n'/2) ≤ targetRate m n := by
        have hi : 1/q ≤ ρ := by
          dsimp [ρ]
          exact div_le_div_of_nonneg_right hr.le (by positivity)
        calc
          _ ≤ ρ^(n'/2) := pow_le_pow_left₀ (by positivity) hi _
          _ ≤ ρ^H := pow_le_pow_of_le_one hρ0 hρ1.le (by omega)
          _ ≤ _ := hR.trans hRt
      have htail' := htail Q' A B' M' c' n' H a hA hM'.ne_zero havoid
      have htail'' :
          (∑ j ∈ Finset.Icc H (n'/2+a), squareDivisorShellMass Q' (A*M') B' c' n' j) ≤
            2*T*targetRate m n := by
        refine htail'.trans ?_
        change Ctail*(badPrimeRootFactor A:ℝ)*(ρ^H+q^(2*a)*ρ^(n'/2))/(1-ρ) ≤ _
        have h := mul_le_mul_of_nonneg_left
          (add_le_add (hR.trans hRt) (hwide.trans (hR.trans hRt))) hT
        convert h using 1 <;> dsimp [T] <;> ring
      change (2*Cmu*P)*targetRate m n*(badPrimeRootFactor A:ℝ)*
        (∑' j, squareEulerLayer (K:=K) ((2:ℝ)^(d+1)) j) + _ + _ ≤ _
      calc
        _ ≤ (2*Cmu*P)*targetRate m n*E + 2*T*targetRate m n + 2*targetRate m n := by
          have hE' : (2*Cmu*P)*targetRate m n*(badPrimeRootFactor A:ℝ)*
            (∑' j, squareEulerLayer (K:=K) ((2:ℝ)^(d+1)) j) =
              (2*Cmu*P)*targetRate m n*E := by dsimp [E]; ring
          rw [hE']
          exact add_le_add (add_le_add_right htail'' _) (mul_le_mul_of_nonneg_left hZ (by norm_num))
        _ ≤ _ := by
          dsimp [C]
          nlinarith only [mul_nonneg (show 0 ≤ 128*(p:ℝ) by positivity) hrpos]
    · rw [multipleAvg_eq_monicAvg hM hMn]
      refine (abs_monicAvg_le_one _ _ (fun H => abs_lambdaK_real_le_one _)).trans ?_
      change 1 ≤ C*((↑m+decayScale n)/n)
      rw [← mul_div_assoc,le_div_iff₀ hn',one_mul]
      have hlarge : (n:ℝ) ≤ 128*(p:ℝ)*(m:ℝ) := by
        exact_mod_cast (show n ≤ 128*p*m by omega)
      have hs1 := one_le_decayScale hn
      have hm0 : (0:ℝ) ≤ m := by positivity
      exact hlarge.trans ((mul_le_mul_of_nonneg_left
        (show (m:ℝ) ≤ m+decayScale n from le_add_of_nonneg_right (by linarith)) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hCbig (by linarith)))
  · unfold multipleAvg
    rw [card_monic_multiples M n hM,ite_eq_right hMn,Nat.cast_zero,div_zero,abs_zero]
    exact mul_nonneg hC hrpos


/-- Unconditional uniform Type I cancellation for the actual Liouville
function, with no squarefreeness restriction on the progression modulus. -/
theorem uniform_typeI_lambda {d h : ℕ} {Q A B : K[X]} {c : Fin (d+1) → K[X]}
    (hh : HeightLE Q A B c h) (hQ : Q.Monic) (hA : A ≠ 0) (hc : c (Fin.last d) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (M : K[X]), M.Monic →
      |multipleAvg M n (fun F => (lambdaK (linearized Q A B c F) : ℝ))| ≤
        C * targetRate M.natDegree n := by
  obtain ⟨C,hC,hMu⟩ := SuperPolyChar2.Part51Main.height_uniform_mu (K:=K) d
  exact uniform_typeI_lambda_of_mu hh hQ hA hc hC hMu


end SuperPolyChar2.Part51LambdaUniform
