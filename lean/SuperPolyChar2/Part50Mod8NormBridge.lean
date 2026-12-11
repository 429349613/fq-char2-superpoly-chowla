import SuperPolyChar2.Part50Mod8Hensel
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Abel

/-! # Local determinant norms for the mod-eight phase

The quotient by a monic derivative factor need not split over the truncated
coefficient ring. Its norm is the determinant of multiplication.
-/

namespace SuperPolyChar2.Part50Mod8NormBridge

open Polynomial
open scoped Matrix

variable {R : Type*} [CommRing R]

/-- The local correction in the quotient by a derivative factor. -/
noncomputable def correction (f E D : R[X]) (u : AdjoinRoot f) : AdjoinRoot f :=
  AdjoinRoot.mk f X * AdjoinRoot.mk f E.derivative * u +
  (AdjoinRoot.mk f X)^2 * AdjoinRoot.mk f D * AdjoinRoot.mk f D.derivative * u^2

theorem eval_split_eq_mul_correction (f E D : R[X])
    (hdiv : f ∣ derivative (E^2 + X * D^2)) (u : AdjoinRoot f)
    (hu : AdjoinRoot.mk f E * u = 1) :
    AdjoinRoot.mk f (E^2 + X * D^2) =
      (AdjoinRoot.mk f E)^2 * (1 - 2 * correction f E D u) := by
  have hzero := AdjoinRoot.mk_eq_zero.mpr hdiv
  simp only [derivative_mul, derivative_pow, Nat.reduceSub, pow_one,
    derivative_X, one_mul, Nat.cast_ofNat, map_add, map_mul, map_pow, map_ofNat] at hzero
  have hu2 : (AdjoinRoot.mk f E)^2 * u^2 = 1 := by
    rw [← mul_pow, hu, one_pow]
  have hu1 : (AdjoinRoot.mk f E)^2 * u = AdjoinRoot.mk f E := by
    rw [pow_two, mul_assoc, hu, mul_one]
  simp only [correction, map_add, map_mul, map_pow]
  rw [mul_sub, mul_one, ← mul_assoc, mul_comm ((AdjoinRoot.mk f E)^2) (2 : AdjoinRoot f),
    mul_assoc, mul_add]
  rw [show (AdjoinRoot.mk f E)^2 *
      (AdjoinRoot.mk f X * AdjoinRoot.mk f E.derivative * u) =
      AdjoinRoot.mk f X * AdjoinRoot.mk f E.derivative *
      ((AdjoinRoot.mk f E)^2 * u) by ring]
  rw [show (AdjoinRoot.mk f E)^2 *
      ((AdjoinRoot.mk f X)^2 * AdjoinRoot.mk f D * AdjoinRoot.mk f D.derivative * u^2) =
      (AdjoinRoot.mk f X)^2 * AdjoinRoot.mk f D * AdjoinRoot.mk f D.derivative *
      ((AdjoinRoot.mk f E)^2 * u^2) by ring]
  rw [hu1, hu2]
  linear_combination (AdjoinRoot.mk f X) * hzero

/-- No splitting into roots is required, even for repeated residue factors. -/
theorem norm_split_eq_mul_correction (f E D : R[X]) (hf : f.Monic)
    (hdiv : f ∣ derivative (E^2 + X * D^2)) (u : AdjoinRoot f)
    (hu : AdjoinRoot.mk f E * u = 1) :
    Algebra.norm R (AdjoinRoot.mk f (E^2 + X * D^2)) =
      (Algebra.norm R (AdjoinRoot.mk f E))^2 *
        Algebra.norm R (1 - 2 * correction f E D u) := by
  let _ : Module.Free R (AdjoinRoot f) := Module.Free.of_basis (AdjoinRoot.powerBasisAux' hf)
  let _ : Module.Finite R (AdjoinRoot f) := Module.Finite.of_basis (AdjoinRoot.powerBasisAux' hf)
  rw [eval_split_eq_mul_correction f E D hdiv u hu, map_mul, map_pow]

private theorem eval_negTwo (p : R[X]) (h8 : (8 : R) = 0) :
    p.eval (-2) = p.coeff 0 - 2 * p.coeff 1 + 4 * p.coeff 2 := by
  classical
  have hp : (-2 : R)^3 = 0 := by linear_combination -h8
  have hs (n : ℕ) (hn : 3 ≤ n) :
      ∑ i ∈ Finset.range n, p.coeff i * (-2 : R)^i =
        p.coeff 0 - 2 * p.coeff 1 + 4 * p.coeff 2 := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : 3 ≤ n
      · rw [Finset.sum_range_succ, ih h]
        have hz : (-2 : R)^n = 0 := by
          rw [show n = 3 + (n - 3) by omega, pow_add, hp, zero_mul]
        rw [hz, mul_zero, add_zero]
      · have hn' : n = 2 := by omega
        subst n
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
          pow_one, mul_one]
        ring
  rw [Polynomial.eval_eq_sum_range' (n := max 3 (p.natDegree + 1)) (by omega)]
  exact hs _ (le_max_left _ _)

/-- For a matrix over a coefficient ring killed by eight, the determinant
of its rank-preserving perturbation depends only on the first two
nonconstant coefficients of its reverse characteristic polynomial. -/
theorem det_one_add_two_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (h8 : (8 : R) = 0) :
    (1 + (2 : R) • M).det = 1 + 2 * M.trace + 4 * M.charpolyRev.coeff 2 := by
  have hv : M.charpolyRev.eval (-2) = (1 + (2 : R) • M).det := by
    rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;>
      simp [hij, Matrix.add_apply, Matrix.smul_apply, sub_eq_add_neg] <;> ring
  have hconst : M.charpolyRev.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact Matrix.eval_charpolyRev
  rw [← hv, eval_negTwo _ h8, Matrix.coeff_charpolyRev_eq_neg_trace, hconst]
  ring


/-- The correction norm, as a determinant on the actual monic quotient. -/
theorem norm_one_sub_two (f : R[X]) (hf : f.Monic) (y : AdjoinRoot f)
    (h8 : (8 : R) = 0) :
    let M := Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hf) (-y)
    Algebra.norm R (1 - 2*y) = 1 + 2*M.trace + 4*M.charpolyRev.coeff 2 := by
  dsimp
  rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasisAux' hf)]
  rw [show 1 - 2*y = 1 + 2*(-y) by ring, map_add, map_mul, map_one, map_ofNat]
  rw [show (2 : Matrix (Fin f.natDegree) (Fin f.natDegree) R) = 1+1 by norm_num,
    add_mul, one_mul, ← two_smul R]
  exact det_one_add_two_mul _ h8

private theorem comp_charpolyRev {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (t : R[X]) :
    M.charpolyRev.comp t = (1 - t • M.map Polynomial.C).det := by
  rw [← Polynomial.coe_compRingHom_apply, Matrix.charpolyRev, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij, Matrix.smul_apply] <;> ring

/-- The second Newton identity for the multiplication matrix, proved
integrally by multiplying the two determinant polynomials at X and -X. -/
theorem two_mul_charpolyRev_coeff_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) :
    2 * M.charpolyRev.coeff 2 = M.trace^2 - (M*M).trace := by
  let p := M.charpolyRev
  have hl : p * p.comp (-X) = ((M*M).charpolyRev).comp (X^2) := by
    dsimp [p]
    rw [comp_charpolyRev, comp_charpolyRev, Matrix.charpolyRev, ← Matrix.det_mul]
    congr 1
    rw [neg_smul, sub_neg_eq_add,
      sub_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, ← Matrix.map_mul]
    rw [pow_two]
    abel
  have hc := congrArg (fun f : R[X] => f.coeff 2) hl
  have hneg (n : ℕ) : (p.comp (-X)).coeff n = p.coeff n * (-1 : R)^n := by
    rw [show (-X : R[X]) = C (-1) * X by simp, comp_C_mul_X_coeff]
  have hconst : p.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact Matrix.eval_charpolyRev
  have htrace : p.coeff 1 = -M.trace := Matrix.coeff_charpolyRev_eq_neg_trace M
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.reduceSub, hneg, hconst, htrace] at hc
  have he : (expand R 2 (M*M).charpolyRev).coeff 2 = - (M*M).trace := by
    simpa only [one_mul, Matrix.coeff_charpolyRev_eq_neg_trace] using
      (Polynomial.coeff_expand_mul (by decide : 0 < 2) (M*M).charpolyRev 1)
  rw [← Polynomial.expand_eq_comp_X_pow, he] at hc
  linear_combination hc

/-- The determinant zero-carry form uses chosen halves of the two traces.
This identity does not divide inside the coefficient ring. -/
theorem det_zero_carry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (h8 : (8 : R) = 0) (a b : R)
    (ha : M.trace = 2*a) (hb : (M*M).trace = 2*b) :
    (1 + (2 : R) • M).det = 1+4*(a-b) := by
  rw [det_one_add_two_mul M h8, ha]
  have hN := two_mul_charpolyRev_coeff_two M
  rw [ha,hb] at hN
  linear_combination 2*hN + a^2*h8

section Witt

open SuperPolyChar2.Part50Mod8Hensel
variable (K : Type*) [Field K] [Fintype K] [CharP K 2]

/-- A Bézout inverse after reduction lifts to an inverse in the monic
quotient, by a finite geometric correction in the ideal generated by two. -/
theorem w3_quotient_inverse (f E : (W3 K)[X])
    (hcop : IsCoprime (E.map (w3Residue K)) (f.map (w3Residue K))) :
    ∃ u : AdjoinRoot f, AdjoinRoot.mk f E * u = 1 := by
  let ρ := w3Residue K
  obtain ⟨a,b,hab⟩ := hcop
  obtain ⟨A,hA⟩ := Polynomial.map_surjective ρ (w3Residue_surjective K) a
  obtain ⟨B,hB⟩ := Polynomial.map_surjective ρ (w3Residue_surjective K) b
  let H := A*E+B*f-1
  have hH : H.map ρ = 0 := by
    simpa only [H, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_one, hA, hB, sub_eq_zero] using hab
  have hcoeff (i : ℕ) : (2 : W3 K) ∣ H.coeff i := by
    apply w3_dvd_of_residue_zero K
    simpa only [coeff_map, coeff_zero] using congrArg (fun p : K[X] => p.coeff i) hH
  classical
  let U : (W3 K)[X] := ∑ i ∈ H.support, monomial i (Classical.choose (hcoeff i))
  have hU : H = C 2 * U := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    rw [coeff_C_mul]
    simp only [U, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases hi : i ∈ H.support
    · rw [ite_eq_left hi]
      exact Classical.choose_spec (hcoeff i)
    · rw [ite_eq_right hi, mul_zero]
      exact not_ne_iff.mp (fun hn => hi (mem_support_iff.mpr hn))
  let z := AdjoinRoot.mk f U
  have h8 : (8 : AdjoinRoot f) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (AdjoinRoot.of f) (w3_eight_eq_zero K)
  have hf0 : AdjoinRoot.mk f f = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
  have hq : AdjoinRoot.mk f A * AdjoinRoot.mk f E = 1 + 2*z := by
    dsimp [H] at hU
    have h := congrArg (AdjoinRoot.mk f) hU
    simp only [map_sub,map_add,map_mul,map_one,map_ofNat, hf0,mul_zero,add_zero] at h
    exact sub_eq_iff_eq_add'.mp h
  refine ⟨AdjoinRoot.mk f A * (1-2*z+4*z^2), ?_⟩
  rw [← mul_assoc, mul_comm (AdjoinRoot.mk f E), hq]
  linear_combination z^3 * h8

/-- A lifted monic derivative factor gives the mod-eight correction norm,
with the inverse furnished by its reduced coprimality condition. -/
theorem w3_derivative_factor_norm (f E D : (W3 K)[X]) (hf : f.Monic)
    (hdiv : f ∣ derivative (E^2 + X * D^2))
    (hcop : IsCoprime (E.map (w3Residue K)) (f.map (w3Residue K))) :
    ∃ u : AdjoinRoot f, AdjoinRoot.mk f E * u = 1 ∧
      let M := Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hf) (-correction f E D u)
      Algebra.norm (W3 K) (AdjoinRoot.mk f (E^2 + X * D^2)) =
        (Algebra.norm (W3 K) (AdjoinRoot.mk f E))^2 *
        (1 + 2*M.trace + 4*M.charpolyRev.coeff 2) := by
  obtain ⟨u,hu⟩ := w3_quotient_inverse K f E hcop
  refine ⟨u,hu,?_⟩
  rw [norm_split_eq_mul_correction f E D hf hdiv u hu]
  rw [norm_one_sub_two f hf _ (w3_eight_eq_zero K)]


/-- The literal Witt-vector zero-carry form, as soon as both multiplication
traces vanish under reduction. Their halves have unique reductions. -/
theorem w3_norm_zero_carry (f : (W3 K)[X]) (hf : f.Monic) (y : AdjoinRoot f)
    (ha : w3Residue K (Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hf) (-y)).trace = 0)
    (hb : w3Residue K
      ((Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hf) (-y))^2).trace = 0) :
    let M := Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hf) (-y)
    ∃ a b : W3 K, M.trace = 2*a ∧ (M*M).trace = 2*b ∧
      Algebra.norm (W3 K) (1-2*y) = 1+4*(a-b) ∧
      ∀ a' b' : W3 K, M.trace = 2*a' → (M*M).trace = 2*b' →
        w3Residue K (a-b) = w3Residue K (a'-b') := by
  let M := Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hf) (-y)
  obtain ⟨a,ha'⟩ := w3_dvd_of_residue_zero K M.trace ha
  obtain ⟨b,hb'⟩ := w3_dvd_of_residue_zero K (M*M).trace (by simpa only [pow_two] using hb)
  refine ⟨a,b,ha',hb',?_,?_⟩
  · rw [norm_one_sub_two f hf _ (w3_eight_eq_zero K)]
    exact (det_one_add_two_mul M (w3_eight_eq_zero K)).symm.trans
      (det_zero_carry M (w3_eight_eq_zero K) a b ha' hb')
  · intro a' b' hα hβ
    rw [map_sub,map_sub,w3_two_mul_cancel_residue K a a' (ha'.symm.trans hα),
      w3_two_mul_cancel_residue K b b' (hb'.symm.trans hβ)]

/-- The distinguished finite prime-power derivative factor supplied by
Hensel lifting bears the actual normalized determinant norm. -/
theorem w3_finite_primePower_norm (E P Q : (W3 K)[X]) (e : ℕ) (hP : P.Monic)
    (hPQ : IsCoprime (P.map (w3Residue K)) (Q.map (w3Residue K)))
    (hEP : IsCoprime (E.map (w3Residue K)) (P.map (w3Residue K))) :
    let D := P^e * Q
    let G := E^2 + X*D^2
    ∃ (A B : (W3 K)[X]) (hA : A.Monic) (u : AdjoinRoot A),
      A.map (w3Residue K) = (P.map (w3Residue K))^(2*e) ∧
      B.map (w3Residue K) = (Q.map (w3Residue K))^2 ∧ derivative G = A*B ∧
      AdjoinRoot.mk A E * u = 1 ∧
      let M := Algebra.leftMulMatrix (AdjoinRoot.powerBasisAux' hA) (-correction A E D u)
      Algebra.norm (W3 K) (AdjoinRoot.mk A G) =
        (Algebra.norm (W3 K) (AdjoinRoot.mk A E))^2 *
        (1 + 2*M.trace + 4*M.charpolyRev.coeff 2) := by
  let D := P^e * Q
  let G := E^2 + X*D^2
  obtain ⟨A,B,hAm,hA,hB,hG⟩ :=
    w3_derivative_prime_power_factorization K G P Q (E.map (w3Residue K))
      (D.map (w3Residue K)) e hP (by simp [G]) (by simp [D]) hPQ
  have hdiv : A ∣ derivative G := ⟨B,hG⟩
  have hEA : IsCoprime (E.map (w3Residue K)) (A.map (w3Residue K)) := by
    rw [hA]
    exact hEP.pow_right
  obtain ⟨u,hu,hNorm⟩ := w3_derivative_factor_norm K A E D hAm hdiv hEA
  exact ⟨A,B,hAm,u,hA,hB,hG,hu,hNorm⟩

end Witt

end SuperPolyChar2.Part50Mod8NormBridge
