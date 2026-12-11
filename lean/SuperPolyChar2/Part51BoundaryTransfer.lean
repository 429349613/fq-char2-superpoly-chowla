import SuperPolyChar2.Part51
import SuperPolyChar2.Part36b2a1GeneralOffDiagSteps

/-! # Exact boundary-class transfer for linearized polynomial families -/

namespace SuperPolyChar2.Part51BoundaryTransfer

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A Char2Chowla.Part27b1 Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C Char2Chowla.Part29b Char2Chowla.Part29c1
open SuperPolyChar2.Part32b
open SuperPolyChar2.Part32a SuperPolyChar2.Part36a SuperPolyChar2.Part51
open scoped Classical
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
/-- Every monic layer above the modulus degree is the product of the
full remainder box and the corresponding monic quotient layer. -/
noncomputable def monicResidueEquiv {n : ℕ} {M : K[X]} (hm : M.Monic) (hn : M.natDegree≤n) :
    MonicDegK K n ≃ (degreeLT K M.natDegree) × MonicDegK K (n-M.natDegree) where
  toFun F := ⟨⟨F.1 %ₘ M, modByMonic_mem_degreeLTK hm _⟩, ⟨F.1 /ₘ M, by
      refine ⟨?_, (natDegree_divByMonic _ hm).trans (by rw [F.2.2])⟩
      have h := leadingCoeff_divByMonic_of_monic (p:=F.1) hm (by
        rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree F.2.1.ne_zero,F.2.2]
        exact_mod_cast hn)
      simpa [Monic,F.2.1.leadingCoeff] using h⟩⟩
  invFun x := ⟨x.1.1+M*x.2.1, by
    have hp := hm.mul x.2.2.1
    have hd : (M*x.2.1).natDegree=n := by
      rw [natDegree_mul hm.ne_zero x.2.2.1.ne_zero,x.2.2.2,Nat.add_sub_cancel' hn]
    have hl : x.1.1.degree < (M*x.2.1).degree := by
      have hx := mem_degreeLT.mp x.1.2
      rw [degree_eq_natDegree hp.ne_zero,hd]
      exact hx.trans_le (by exact_mod_cast hn)
    refine ⟨by simpa [add_comm] using hp.add_of_left hl, ?_⟩
    by_cases hz : x.1.1=0
    · simp [hz,hd]
    · rw [add_comm,natDegree_add_eq_left_of_natDegree_lt]
      · exact hd
      · rw [degree_eq_natDegree hz, degree_eq_natDegree hp.ne_zero] at hl
        exact_mod_cast hl⟩
  left_inv F := Subtype.ext (modByMonic_add_div _ _)
  right_inv x := by
    have hz : x.1.1 /ₘ M = 0 := (divByMonic_eq_zero_iff hm).mpr
      ((mem_degreeLT.mp x.1.2).trans_eq (degree_eq_natDegree hm.ne_zero).symm)
    have hdiv : (x.1.1+M*x.2.1) /ₘ M = x.2.1 := by
      rw [add_divByMonic,hz,zero_add,mul_divByMonic_cancel_left _ hm]
    have hmod : (x.1.1+M*x.2.1) %ₘ M = x.1.1 := by
      have h := modByMonic_add_div (x.1.1+M*x.2.1) M
      rw [hdiv] at h
      exact add_right_cancel h
    exact Prod.ext (Subtype.ext hmod) (Subtype.ext hdiv)

omit [CharP K 2] in
theorem sum_monic_classes {n : ℕ} {M : K[X]} (hm : M.Monic) (hn : M.natDegree≤n)
    (f : K[X] → ℝ) :
    (∑ F : MonicDegK K n, f F.1) =
      ∑ r : degreeLT K M.natDegree, ∑ H : MonicDegK K (n-M.natDegree), f (r.1+M*H.1) := by
  classical
  calc
    _ = ∑ x : (degreeLT K M.natDegree) × MonicDegK K (n-M.natDegree),
        f (x.1.1+M*x.2.1) :=
      Fintype.sum_equiv (monicResidueEquiv hm hn) _ _ (fun F => by
        change f F.1 = f (F.1 %ₘ M + M*(F.1 /ₘ M))
        rw [modByMonic_add_div])
    _ = _ := Fintype.sum_prod_type _

omit [Fintype K] in
/-- A square divisor at the boundary makes the whole class contribute zero. -/
theorem mobius_boundary_bad_class {d : ℕ} (Q A B F₀ P : K[X]) (c : Fin d → K[X])
    (hP : ¬ IsUnit P) (hPQ : P ∣ Q) (hPG : P ^ 2 ∣ linearized Q A B c F₀) (H : K[X]) :
    muK (linearized Q A B c (F₀ + Q ^ 2 * H)) = 0 := by
  have h := (square_boundary_divisibility Q A B P c F₀ H hPQ).mpr hPG
  have hn : ¬ Squarefree (linearized Q A B c (F₀ + Q ^ 2 * H)) :=
    fun hs => hP (hs P (by simpa [pow_two] using h))
  simp [muK, hn]

omit [Fintype K] in
/-- In a class without a boundary square divisor, the Möbius weight is
an exact constant sign times that of a nondegenerate boundary-free family. -/
theorem mobius_boundary_good_class {d : ℕ} (Q A B F₀ : K[X]) (c : Fin d → K[X])
    (hQ : Q.Monic) (hs : Squarefree Q) (hA : A ≠ 0)
    (hgood : ∀ P : K[X], ¬ IsUnit P → P ∣ Q → ¬ P ^ 2 ∣ linearized Q A B c F₀) :
    ∃ (A' B' : K[X]) (c' : Fin d → K[X]), A' ≠ 0 ∧
      (∀ j, c j ≠ 0 → c' j ≠ 0) ∧
      ∀ H : K[X], muK (linearized Q A B c (F₀ + Q ^ 2 * H)) =
        muK Q * muK (linearized 1 A' B' c' H) := by
  classical
  let G₀ := linearized Q A B c F₀
  let g := monicGcdK Q G₀
  let R := Q /ₘ g
  let B₀ := G₀ /ₘ g
  obtain ⟨hg, hR, hQR, hG, hrB⟩ :
      g.Monic ∧ R.Monic ∧ Q = g * R ∧ G₀ = g * B₀ ∧ IsCoprime R B₀ :=
    SuperPolyChar2.Part36b2a.coprime_quotient_by_monicGcdK hQ
  let A' := g * R ^ 3 * A
  let c' := fun j : Fin d => R * c j * frobIter (j : ℕ) (Q ^ 2)
  refine ⟨A', R * B₀, c', mul_ne_zero (mul_ne_zero hg.ne_zero (pow_ne_zero _ hR.ne_zero)) hA,
    fun j hj => mul_ne_zero (mul_ne_zero hR.ne_zero hj) (by
      rw [frobIter_eq_pow]; exact pow_ne_zero _ (pow_ne_zero _ hQ.ne_zero)), ?_⟩
  intro H
  let Z := (∑ j : Fin d, (c j * frobIter (j : ℕ) (Q ^ 2 * H)) ^ 2) +
    A*g*R*H
  let V := B₀ + R * Z
  have hFV : linearized Q A B c (F₀ + Q ^ 2 * H) = g * V := by
    rw [linearized_translate, show linearized Q A B c F₀ = g * B₀ from hG]
    unfold linearized V Z
    rw [hQR]
    ring
  have hrV : IsCoprime R V := by
    obtain ⟨u,v,huv⟩ := hrB
    refine ⟨u-v*Z,v,?_⟩
    dsimp [V]
    linear_combination huv
  have hgV : IsCoprime g V := by
    apply isRelPrime_iff_isCoprime.mp
    intro P hPg hPv
    by_contra hnu
    exact hgood P hnu (hPg.trans (hQR ▸ dvd_mul_right g R))
      ((square_boundary_divisibility Q A B P c F₀ H (hPg.trans (hQR ▸ dvd_mul_right g R))).mp
        (by rw [hFV, pow_two]; exact mul_dvd_mul hPg hPv))
  have hmul : Squarefree (g*R) := hQR ▸ hs
  obtain ⟨hcop, _, hsR⟩ := squarefree_mul_iff.mp hmul
  have hW : linearized 1 A' (R*B₀) c' H = R*V := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg.ne_zero)
    have e := linearized_boundary_class g R A B B₀ c F₀ H (by rw [← hQR]; exact hG)
    have e' : (g * R) * linearized (g * R) A B c (F₀ + (g * R)^2*H) = g^2*(R*V) := by
      rw [← hQR, hFV, hQR]
      ring
    unfold A' c'
    rw [hQR]
    exact e.trans e'
  rw [hFV, hW, hQR]
  exact mobius_boundary_transfer _ _ _ (isRelPrime_iff_isCoprime.mp hcop) hgV hrV hsR

omit [Fintype K] [CharP K 2] in
/-- Multiplication by the boundary is an exact change of Liouville sign,
without separating square-divisible classes. -/
theorem liouville_boundary_scale {d : ℕ} (Q A B F : K[X]) (c : Fin d → K[X]) (hQ : Q ≠ 0) :
    lambdaK (linearized Q A B c F) =
      lambdaK Q * lambdaK (linearized 1 (Q*A) (Q*B) (fun j => Q*c j) F) := by
  rw [liouville_boundary_transfer Q _ hQ]
  congr 2
  simp only [linearized, one_mul, mul_assoc, mul_pow, ← Finset.mul_sum]
  ring

/-- A common boundary-free estimate transfers at precisely the same
normalized scale, with the parameter length decreased by `deg (Q^2)`. -/
theorem mobius_boundary_class_average {d n : ℕ} (Q A B : K[X]) (c : Fin d → K[X])
    (hQ : Q.Monic) (hn : (Q^2).natDegree ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hfree : ∀ r : degreeLT K (Q^2).natDegree,
      (∀ P : K[X], ¬ IsUnit P → P ∣ Q → ¬ P ^ 2 ∣ linearized Q A B c r.1) →
      ∃ (A' B' : K[X]) (c' : Fin d → K[X]),
      (∀ H : K[X], muK (linearized Q A B c (r.1 + Q^2*H)) =
        muK Q * muK (linearized 1 A' B' c' H)) ∧
      |∑ H : MonicDegK K (n-(Q^2).natDegree), (muK (linearized 1 A' B' c' H.1) : ℝ)| ≤
      (qK K : ℝ) ^ (n-(Q^2).natDegree) * ε) :
    |∑ F : MonicDegK K n, (muK (linearized Q A B c F.1) : ℝ)| ≤
      (qK K : ℝ)^n * ε := by
  classical
  rw [sum_monic_classes (hQ.pow 2) hn (fun F => (muK (linearized Q A B c F) : ℝ))]
  let b := (qK K : ℝ) ^ (n-(Q^2).natDegree) * ε
  have hb : 0 ≤ b := by dsimp [b]; positivity
  calc
    _ ≤ ∑ r : degreeLT K (Q^2).natDegree, b := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro r _
      by_cases hgood : ∀ P : K[X], ¬ IsUnit P → P ∣ Q → ¬ P ^ 2 ∣ linearized Q A B c r.1
      · obtain ⟨A', B', c', he, hbound⟩ := hfree r hgood
        simp only [he, Int.cast_mul, ← Finset.mul_sum, abs_mul]
        have hm : |(muK Q : ℝ)| ≤ 1 := by exact_mod_cast abs_muK_le_one Q
        calc
          _ ≤ 1 * |∑ H : MonicDegK K (n-(Q^2).natDegree),
              (muK (linearized 1 A' B' c' H.1) : ℝ)| :=
            mul_le_mul_of_nonneg_right hm (abs_nonneg _)
          _ ≤ b := by rw [one_mul]; exact hbound
      · push Not at hgood
        obtain ⟨P, hP, hPQ, hPG⟩ := hgood
        simpa only [mobius_boundary_bad_class Q A B r.1 P c hP hPQ hPG, Int.cast_zero,
          Finset.sum_const_zero, abs_zero] using hb
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, card_degreeLTK, nsmul_eq_mul, Nat.cast_pow]
      dsimp [b]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hn]

/-- A boundary-free estimate with family-dependent constants transfers to
the original family with a single constant and threshold. The shifted rate
is measured at the exact monic quotient length. -/
theorem mobius_boundary_eventual_rate {d : ℕ} (Q A B : K[X]) (c : Fin d → K[X])
    (hQ : Q.Monic) (hs : Squarefree Q) (hA : A ≠ 0)
    (rate : ℕ → ℝ) (hrate : ∀ m, 0 ≤ rate m)
    (hfree : ∀ (A' B' : K[X]) (c' : Fin d → K[X]), A' ≠ 0 →
      (∀ j, c j ≠ 0 → c' j ≠ 0) →
      ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ m, N ≤ m →
        |∑ H : MonicDegK K m, (muK (linearized 1 A' B' c' H.1) : ℝ)| ≤
          (qK K : ℝ)^m * (C * rate m)) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n, N ≤ n →
      |∑ F : MonicDegK K n, (muK (linearized Q A B c F.1) : ℝ)| ≤
        (qK K : ℝ)^n * (C * rate (n-(Q^2).natDegree)) := by
  classical
  let s := (Q^2).natDegree
  let Good (r : degreeLT K s) :=
    ∀ P : K[X], ¬ IsUnit P → P ∣ Q → ¬ P ^ 2 ∣ linearized Q A B c r.1
  have hlocal (r : degreeLT K s) :
      ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ (Good r →
      ∃ (A' B' : K[X]) (c' : Fin d → K[X]),
      (∀ H : K[X], muK (linearized Q A B c (r.1 + Q^2*H)) =
        muK Q * muK (linearized 1 A' B' c' H)) ∧
      ∀ m, N ≤ m → |∑ H : MonicDegK K m, (muK (linearized 1 A' B' c' H.1) : ℝ)| ≤
        (qK K : ℝ)^m * (C * rate m)) := by
    by_cases h : Good r
    · obtain ⟨A', B', c', hA', hc', he⟩ := mobius_boundary_good_class Q A B r.1 c hQ hs hA h
      obtain ⟨C, N, hC, hN⟩ := hfree A' B' c' hA' hc'
      exact ⟨C, N, hC, fun _ => ⟨A', B', c', he, hN⟩⟩
    · exact ⟨0, 0, le_rfl, fun hg => (h hg).elim⟩
  choose C N hC hN using hlocal
  let ctot := ∑ r, C r
  let ntot := ∑ r, N r
  have hctot : 0 ≤ ctot := Finset.sum_nonneg (fun r _ => hC r)
  refine ⟨ctot, s+ntot, hctot, ?_⟩
  intro n hn
  have hs' : s ≤ n := by omega
  apply mobius_boundary_class_average Q A B c hQ hs' (ctot * rate (n-s))
    (mul_nonneg hctot (hrate _))
  intro r hr
  obtain ⟨A', B', c', he, hb⟩ := hN r hr
  refine ⟨A', B', c', he, ?_⟩
  have hnr : N r ≤ ntot := Finset.single_le_sum (fun i _ => Nat.zero_le (N i)) (Finset.mem_univ _)
  have hcr : C r ≤ ctot := Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ _)
  refine (hb (n-s) (by omega)).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcr (hrate _)) (by positivity)

end SuperPolyChar2.Part51BoundaryTransfer
