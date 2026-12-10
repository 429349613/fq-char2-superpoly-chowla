import Mathlib.Analysis.Complex.Polynomial.Basic
import SuperPolyChar2.Part47iEulerIdentity
import SuperPolyChar2.Part46lFixedPrimeProgressions

/-! # Reciprocal roots and Euler traces of the actual character polynomial -/

namespace SuperPolyChar2.Part47i

open Polynomial Finset Char2Chowla.Part27a1 Part47c
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

theorem monicSum_zero_degree {m : K[X]} (χ : PolynomialCharacter m) : χ.monicSum 0=1 := by
  classical
  let one : MonicDegK K 0 := ⟨1,monic_one,natDegree_one⟩
  unfold PolynomialCharacter.monicSum
  rw [sum_eq_single one]
  · exact map_one _
  · intro a _ ha
    exact (ha (Subtype.ext (eq_one_of_monic_natDegree_zero a.2.1 a.2.2))).elim
  · simp

theorem coeff_lPolynomial {m : K[X]} (hm : m.Monic) (χ : PolynomialCharacter m)
    (hnp : ¬χ.IsPrincipal) (n : ℕ) : χ.lPolynomial.coeff n = χ.monicSum n := by
  classical
  by_cases h : n<m.natDegree
  · simp [PolynomialCharacter.lPolynomial,coeff_monomial,Finsupp.single_apply,h]
  · rw [Part46l.monic_sum_zero hm χ hnp (by omega)]
    simp [PolynomialCharacter.lPolynomial,coeff_monomial,Finsupp.single_apply,h]

private theorem factor_unit_constant (n : ℕ) (p : ℂ[X]) (dn : p.natDegree=n) (h0 : p.coeff 0=1) :
    ∃ α : Fin n → ℂ, p=∏ i, (1-C (α i)*X) := by
  classical
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨Fin.elim0,?_⟩
      rw [eq_C_of_natDegree_eq_zero dn,h0]
      simp
    | succ n =>
      have pn : p≠0 := fun e => by simp [e] at h0
      obtain ⟨z,root⟩ := IsAlgClosed.exists_root p (by
        exact (natDegree_pos_iff_degree_pos.mp (by omega : 0 < p.natDegree)).ne')
      have zn : z≠0 := by
        intro e
        subst z
        have v : p.eval 0=0 := root
        rw [← coeff_zero_eq_eval_zero,h0] at v
        exact one_ne_zero v
      obtain ⟨b,eqp⟩ := dvd_iff_isRoot.mpr root
      have bn : b≠0 := fun e => pn (by simp [eqp,e])
      have db : b.natDegree=n := by
        rw [eqp,natDegree_mul (X_sub_C_ne_zero _) bn,natDegree_X_sub_C] at dn
        omega
      let q := C (-z)*b
      have dq : q.natDegree=n := (natDegree_C_mul (neg_ne_zero.mpr zn)).trans db
      have eq : p=(1-C z⁻¹*X)*q := by
        dsimp [q]
        rw [eqp,map_neg]
        have hC : C z⁻¹ * (C z : ℂ[X])=1 := by rw [←map_mul, inv_mul_cancel₀ zn, map_one]
        linear_combination -(X*b)*hC
      have hq : q.coeff 0=1 := by
        rw [coeff_zero_eq_eval_zero,eq,eval_mul] at h0
        simpa [coeff_zero_eq_eval_zero] using h0
      obtain ⟨a,ha⟩ := ih n (by omega) q dq hq
      refine ⟨Fin.cons z⁻¹ a,?_⟩
      rw [eq,ha,Fin.prod_univ_succ]
      simp

private theorem geometric_coeff (p b : ℂ[X]) (a : ℂ) (eq : p=(1-C a*X)*b) (n : ℕ) :
    (∑ k ∈ range (n+1), a^(k+1)*p.coeff (n-k))=a*b.coeff n := by
  have eq' : p=b-C a*(b*X) := by rw [eq];ring
  induction n with
  | zero => simp [eq']
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right,Nat.sub_zero,zero_add,pow_one]
    have factor : (∑ k ∈ range (n+1), a^(k+1+1)*p.coeff (n-k)) =
        a*(∑ k ∈ range (n+1), a^(k+1)*p.coeff (n-k)) := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; rw [pow_succ];ring
    rw [factor,ih,eq',coeff_sub,coeff_C_mul,coeff_mul_X]
    ring

private theorem root_recurrence {d : ℕ} (a : Fin d→ℂ) (p : ℂ[X])
    (hp : p=∏ i, (1-C (a i)*X)) (n : ℕ) :
    ((n+1:ℕ):ℂ)*p.coeff (n+1) =
      ∑ k ∈ range (n+1), (-(∑ i, (a i)^(k+1)))*p.coeff (n-k) := by
  classical
  let b (i : Fin d) := ∏ l ∈ univ.erase i, (1-C (a l)*X)
  have sep (i) : p=(1-C (a i)*X)*b i :=
    hp.trans (mul_prod_erase univ (fun i => 1-C (a i)*X) (mem_univ i)).symm
  have deriv : p.derivative = ∑ i, -(C (a i))*b i := by
    rw [hp,derivative_prod_finset]
    apply sum_congr rfl
    intro i _
    simp only [derivative_sub,derivative_one,derivative_C_mul_X,zero_sub]
    exact mul_comm _ _
  rw [Nat.cast_add,Nat.cast_one,mul_comm,← coeff_derivative,deriv,finsetSum_coeff]
  calc
    _ = -∑ i, ∑ k ∈ range (n+1), (a i)^(k+1)*p.coeff (n-k) := by
      rw [←sum_neg_distrib];apply sum_congr rfl;intro i _
      rw [geometric_coeff p (b i) (a i) (sep i),neg_mul,coeff_neg,coeff_C_mul]
    _ = _ := by rw [sum_comm];simp only [sum_mul,neg_mul,sum_neg_distrib]

/-- Nonprincipal characters satisfy the Newton--Euler trace identity without
a spectral hypothesis. The factorization in its statement is the finite
character polynomial itself. -/
theorem hasEulerTraceIdentity {m : K[X]} (hm : m.Monic) (χ : PolynomialCharacter m)
    (hnp : ¬χ.IsPrincipal) : χ.HasEulerTraceIdentity := by
  intro d a hf j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    have H := monicSum_recurrence χ (n+1)
    have E := root_recurrence a χ.lPolynomial hf n
    simp_rw [coeff_lPolynomial hm χ hnp] at E
    have translate (f : ℕ→ℂ) : (∑ k ∈ Icc 1 (n+1),f k)=∑ k ∈ range (n+1), f (k+1) := by
      refine sum_bij' (fun k _ => k-1) (fun k _ => k+1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_range]; obtain ⟨_,_⟩ := mem_Icc.mp hk; omega
      · intro k hk; rw [mem_range] at hk; exact mem_Icc.mpr (by omega)
      · intro k hk; obtain ⟨_,_⟩ := mem_Icc.mp hk; omega
      · intro k _; omega
      · intro k hk; obtain ⟨_,_⟩ := mem_Icc.mp hk; congr 1;omega
    rw [translate] at H
    simp only [Nat.add_sub_add_right] at H
    rw [sum_range_succ] at H E
    have prior : (∑ k ∈ range n, χ.eulerTrace (k+1)*χ.monicSum (n-k)) =
        ∑ k ∈ range n, (-(∑ i, (a i)^(k+1)))*χ.monicSum (n-k) := by
      apply sum_congr rfl
      intro k hk
      rw [ih (k+1) (by rw [mem_range] at hk;omega) (by omega)]
    rw [prior] at H
    simp only [Nat.sub_self,monicSum_zero_degree,mul_one] at H E
    exact add_left_cancel (H.symm.trans E)

/-- An actual finite reciprocal-root realization, allowing repeated roots
and constant L polynomials. -/
theorem exists_reciprocal_traces {m : K[X]} (hm : m.Monic) (χ : PolynomialCharacter m)
    (hnp : ¬χ.IsPrincipal) : ∃ (d : ℕ) (α : Fin d → ℂ), χ.RootFactorization α ∧
      ∀ j : ℕ, 1≤j → χ.eulerTrace j=-(∑ i, (α i)^j) := by
  obtain ⟨α,hα⟩ := factor_unit_constant χ.lPolynomial.natDegree χ.lPolynomial rfl
    ((coeff_lPolynomial hm χ hnp 0).trans (monicSum_zero_degree χ))
  exact ⟨_,α,hα,hasEulerTraceIdentity hm χ hnp _ α hα⟩

end SuperPolyChar2.Part47i
