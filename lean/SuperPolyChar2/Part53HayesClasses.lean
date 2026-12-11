import SuperPolyChar2.Part32aAxisFrobeniusAndXC
import SuperPolyChar2.Part53ConductorFilter
import Mathlib.Algebra.Polynomial.Reverse

/-! # Exact local operations for joint ray classes -/
namespace SuperPolyChar2.Part53HayesClasses
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance degFintype (F : Type*) [Field F] [Fintype F] (n : ℕ) : Fintype (degreeLT F n) := fintypeDegreeLTK F n

omit [Fintype K] in
theorem reversal_multiplicative (P Q : K[X]) (m : K[X]) :
    AdjoinRoot.mk m (P*Q).reverse =
      AdjoinRoot.mk m P.reverse * AdjoinRoot.mk m Q.reverse := by
  rw [reverse_mul_of_domain,map_mul]

omit [Fintype K] in
theorem monic_reversal_one {P : K[X]} (hp : P.Monic) :
    P.reverse.coeff 0=1 := by
  rw [coeff_zero_reverse,hp.leadingCoeff]

omit [Fintype K] in
theorem coefficient_shift (x : K[X]) (c : K) (k j : ℕ) :
    (x*(1+X^k*C c)).coeff j =
      x.coeff j + if k≤j then x.coeff (j-k)*c else 0 := by
  rw [mul_add,mul_one,←mul_assoc,coeff_add,coeff_mul_C,coeff_mul_X_pow']
  split_ifs <;> simp

omit [Fintype K] in
theorem last_digit (x : K[X]) (c : K) (k : ℕ) (ones : x.coeff 0=1) :
    (x*(1+X^k*C c)).coeff k=x.coeff k+c := by
  rw [coefficient_shift,ite_eq_left le_rfl,Nat.sub_self,ones,one_mul]

omit [Fintype K] in
theorem earlier_digit (x : K[X]) (c : K) {k j : ℕ} (h : j<k) :
    (x*(1+X^k*C c)).coeff j=x.coeff j := by
  rw [coefficient_shift,ite_eq_right (not_le.mpr h),add_zero]

/-- After fixing any leading front, the free coefficients below it
carry an exactly equinumerous set of finite residue classes. -/
theorem affine_fibre {N : ℕ} {M : K[X]} (hm : M.Monic) (hN : M.natDegree≤N)
    (front a : K[X]) :
    ((univ : Finset (degreeLT K N)).filter
      (fun t => (t.val+front)%ₘ M=a%ₘ M)).card=qK K^(N-M.natDegree) := by
  let a₀ : degreeLT K M.natDegree :=
    ⟨(a-front)%ₘ M,mem_degreeLT.mpr
      (by simpa only [Polynomial.degree_eq_natDegree hm.ne_zero] using degree_modByMonic_lt (a-front) hm)⟩
  have E (t : degreeLT K N) : (t.val+front)%ₘ M=a%ₘ M ↔ t.val%ₘ M=a₀.val := by
    simp only [add_modByMonic,a₀,sub_modByMonic]
    exact eq_sub_iff_add_eq.symm
  simp_rw [E]
  exact Part32a.card_degreeLTK_modByMonic_eq hm hN a₀

end SuperPolyChar2.Part53HayesClasses
#print axioms SuperPolyChar2.Part53HayesClasses.reversal_multiplicative
#print axioms SuperPolyChar2.Part53HayesClasses.last_digit
#print axioms SuperPolyChar2.Part53HayesClasses.affine_fibre

