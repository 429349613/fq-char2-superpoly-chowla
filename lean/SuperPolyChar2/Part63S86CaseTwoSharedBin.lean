import SuperPolyChar2.Part52BinnedEventPolynomial

/-! A generic reusable weighted dyadic majorant for Case 1's output side.
The input bits need not be independent for the pointwise inequality.
No arithmetic CRT or prime-distribution premise is made here. -/
namespace SuperPolyChar2.Part63.S86CaseTwo

open Finset Part52BinnedEventPolynomial Part52JointBinBound Part52JointEventPolynomial Part52BinMoments
open scoped Classical
noncomputable section

theorem abs_binCoeff_le_one {ι : Type*} (J : Finset ℕ) (B : ℕ→Finset ι)
    (d : ℕ→ℕ) (S : Finset ι) :
    |binCoeff J B d S| ≤ 1 := by
  rw [binCoeff,abs_prod]
  apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro j _
  unfold signCoeff
  split <;> simp [abs_pow]

theorem abs_fractional_coeff_le_one {ι : Type*} (J : Finset ℕ) (B : ℕ→Finset ι)
    (d : ℕ→ℕ) (S : Finset ι) (f : ι→ℝ)
    (f0 : ∀ P∈S, 0≤f P) (f1 : ∀ P∈S, f P≤1) :
    |binCoeff J B d S*(∏ P∈S, (1-f P))| ≤ 1 := by
  have p0 : 0≤∏ P∈S,(1-f P) := prod_nonneg (fun P hp => sub_nonneg.mpr (f1 P hp))
  have p1 : (∏ P∈S,(1-f P))≤1 :=
    prod_le_one₀ (fun P hp => sub_nonneg.mpr (f1 P hp)) (fun P hp => sub_le_self _ (f0 P hp))
  rw [abs_mul,abs_of_nonneg p0]
  exact (mul_le_mul (abs_binCoeff_le_one J B d S) p1 p0 (by norm_num)).trans_eq (by norm_num)

theorem fractional_polynomial_eval {ι : Type*} (S : Finset ι) (c : Finset ι→ℝ)
    (w p : ι→ℝ) :
    modelPoly S (fun A => c A * (∏ P∈A, w P)) p =
      modelPoly S c (fun P => w P*p P) := by
  unfold modelPoly
  apply sum_congr rfl
  intro A _
  rw [prod_mul_distrib,mul_assoc]

theorem fractional_dyadic_pointwise {ι : Type*} (J : Finset ℕ) (B : ℕ→Finset ι)
    (dj : ∀ i∈J,∀ j∈J,i≠j → Disjoint (B i) (B j))
    (k : ℕ) (p : ι→ℝ) (p0 : ∀ P, 0≤p P) (p1 : ∀ P, p P≤1) :
    (∏ P∈J.biUnion B,(1-p P)) ≤ modelPoly (J.biUnion B) (binCoeff J B (depth k)) p := by
  rw [prod_biUnion dj,modelCoeff J B dj]
  apply prod_le_prod₀
  · exact fun j _ => prod_nonneg (fun P _ => sub_nonneg.mpr (p1 P))
  · exact fun j _ => (bin_model_spec (B j) p (k+j) p0 (fun P _ => p1 P)).2.1

end
end SuperPolyChar2.Part63.S86CaseTwo

#print axioms SuperPolyChar2.Part63.S86CaseTwo.abs_fractional_coeff_le_one
#print axioms SuperPolyChar2.Part63.S86CaseTwo.fractional_dyadic_pointwise
