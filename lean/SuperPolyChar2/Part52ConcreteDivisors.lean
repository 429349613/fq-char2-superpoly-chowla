import SuperPolyChar2.Part52ActualInputRows
import SuperPolyChar2.Part52WeightedTypeIExpansion
import SuperPolyChar2.Part52DyadicTypeII

/-! # Concrete divisor weights for both Part 52 sieves -/
namespace SuperPolyChar2.Part52ConcreteDivisors
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open Part52BinnedEventPolynomial Part52ActualJointGap Part52ActualJointModel
open Part52LocalDensity Part52DyadicCoefficients Part52DyadicBrackets Part52ActualInputRows
open Part52WeightedTypeIExpansion Part52JointEventPolynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

noncomputable def active (S : Finset K[X]) (c : Finset K[X]→ℝ) : Finset (Finset K[X]) :=
  S.powerset.filter (fun A => c A≠0)

noncomputable def moduli (S : Finset K[X]) (c : Finset K[X]→ℝ) : Finset K[X] :=
  (active S c).image (fun A => ∏ P∈A,P)

noncomputable def coeffOf (c : Finset K[X]→ℝ) (P : K[X]) : ℝ := c (irredSuppK P)

omit [Fintype K] in
private theorem supported_inj (S : Finset K[X]) (sp : ∀ P∈S,P.Monic ∧ Prime P)
    (c : Finset K[X]→ℝ) :
    Set.InjOn (fun A : Finset K[X] => ∏ P∈A,P) (active S c) := by
  intro A hA B hB e
  have f (D : Finset K[X]) (hD : D∈active S c) :
      irredSuppK (∏ P∈D,P)=D := by
    apply irredSuppK_prod_monic_primes
    intro P hP
    exact sp P (mem_powerset.mp (mem_filter.mp hD).1 hP)
  exact (f A hA).symm.trans ((congrArg irredSuppK e).trans (f B hB))

omit [Fintype K] in
private theorem expand (S : Finset K[X]) (sp : ∀ P∈S,P.Monic ∧ Prime P)
    (c : Finset K[X]→ℝ) (F : K[X]) :
    (∑ A∈S.powerset,if (∏ P∈A,P)∣F then c A else 0) =
      divisorWeight (moduli S c) (coeffOf c) F := by
  unfold divisorWeight moduli
  rw [sum_image (supported_inj S sp c)]
  unfold active
  rw [sum_filter]
  apply sum_congr rfl
  intro A hA
  have ss := mem_powerset.mp hA
  unfold coeffOf
  rw [irredSuppK_prod_monic_primes A (fun P hP => sp P (ss hP))]
  by_cases a : c A=0 <;> by_cases f : (∏ P∈A,P)∣F <;> simp [a,f]

noncomputable def inCoeff (u k : ℕ) : Finset K[X]→ℝ :=
  binCoeff (range (u+1)) (Part52InputBins.inputBin K u) (depth k)

noncomputable def inModuli (K : Type*) [Field K] [Fintype K] (u k : ℕ) : Finset K[X] :=
  moduli (primeBand K 1 u) (inCoeff u k)

noncomputable def outModuli (h : K[X]) (z k : ℕ) : Finset K[X] :=
  moduli (densityPrimes h z) (coeff h z (deep k))

private theorem band_prime {u : ℕ} {P : K[X]} (hp : P∈primeBand K 1 u) :
    P.Monic ∧ Prime P := by
  classical
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
  exact ⟨(mem_monicIrredFinsetK_iff.mp hj).1,(mem_monicIrredFinsetK_iff.mp hj).2.1.prime⟩

theorem out_expansion (h : K[X]) (z k : ℕ) (F : K[X]) :
    actual h z (deep k) F = divisorWeight (outModuli h z k) (coeffOf (coeff h z (deep k))) F := by
  rw [actual_expansion]
  exact expand _ (fun _ hP => band_prime (mem_filter.mp hP).1) _ _

section
attribute [local instance 10000] polyDecEq

theorem in_expansion (u k : ℕ) (F : K[X]) :
    inputWeight u k F=divisorWeight (inModuli K u k) (coeffOf (inCoeff u k)) F := by
  unfold inputWeight actualUpper
  change evalPoly ((range (u+1)).biUnion (Part52InputBins.inputBin K u)) (inCoeff u k)
    (((range (u+1)).biUnion (Part52InputBins.inputBin K u)).filter (·∣F)) = _
  have e : (range (u+1)).biUnion (Part52InputBins.inputBin K u)=primeBand K 1 u :=
    (Part52ConcreteJointGap.same_biUnion _ _ _ _).trans (Part52InputBins.bins_partition K u)
  rw [e]
  refine Eq.trans ?_ (expand _ (fun _ hP => band_prime hP) _ _)
  unfold evalPoly
  apply sum_congr rfl
  intro A hA
  have S := mem_powerset.mp hA
  have q (P) (hP : P∈A) := band_prime (S hP)
  have h : A⊆(primeBand K 1 u).filter (·∣F) ↔ (∏ P∈A,P)∣F := by
    rw [prod_monic_primes_dvd_iff_K (fun P hP => (q P hP).1) (fun P hP => (q P hP).2) F]
    exact ⟨fun H P hP => (mem_filter.mp (H hP)).2,fun H P hP => mem_filter.mpr ⟨S hP,H P hP⟩⟩
  by_cases b : (∏ P∈A,P)∣F <;> simp [b,h]
end

private theorem inCoeff_bound (u k : ℕ) (A : Finset K[X]) :
    |inCoeff u k A|≤1 := by
  unfold inCoeff binCoeff
  rw [abs_prod]
  calc
    _ ≤ ∏ _j∈range (u+1),(1:ℝ) := by
      apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro j _
      unfold signCoeff
      split_ifs <;> simp [abs_pow]
    _ = _ := by simp

theorem in_data (u k : ℕ) (M : K[X]) (hM : M∈inModuli K u k) :
    M.Monic ∧ M.natDegree≤4*(k+2)*u ∧ |coeffOf (inCoeff u k) M|≤1 := by
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hM
  obtain ⟨sa,ne⟩ := mem_filter.mp hA
  have ss := mem_powerset.mp sa
  have hm (P) (hp : P∈A) := (band_prime (ss hp)).1
  refine ⟨monic_prod_of_monic _ _ hm,?_,?_⟩
  · rw [natDegree_prod_of_monic A _ hm]
    apply Part52InputBins.input_support_degree u k A ss
    intro j hj
    have hc := binCoeff_cap (show inCoeff u k A≠0 from ne) hj
    have I : (@min (Finset K[X]) (@Finset.instMin K[X] (Classical.decEq _))
        A (Part52InputBins.inputBin K u j)) = A∩Part52InputBins.inputBin K u j := by
      rw [Subsingleton.elim (Classical.decEq K[X]) (inferInstance : DecidableEq K[X])]
    rw [I] at hc
    exact hc
  · unfold coeffOf
    rw [irredSuppK_prod_monic_primes A (fun P hp => band_prime (ss hp))]
    exact inCoeff_bound u k A

theorem out_data (h : K[X]) (z k : ℕ) (M : K[X]) (hM : M∈outModuli h z k) :
    M.Monic ∧ IsCoprime M h ∧ M.natDegree≤4*(k+2)*z ∧ |coeffOf (coeff h z (deep k)) M|≤1 := by
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hM
  obtain ⟨sa,ne⟩ := mem_filter.mp hA
  have H := supported_modulus (mem_powerset.mp sa) (fun _ _ => le_rfl) ne
  refine ⟨H.1,H.2.2.1.symm,H.2.2.2,?_⟩
  unfold coeffOf
  rw [irredSuppK_prod_monic_primes A (fun P hp => band_prime (mem_filter.mp (mem_powerset.mp sa hp)).1)]
  exact coeff_le_one _ _ _ _

end SuperPolyChar2.Part52ConcreteDivisors
#print axioms SuperPolyChar2.Part52ConcreteDivisors.in_expansion
#print axioms SuperPolyChar2.Part52ConcreteDivisors.out_expansion
#print axioms SuperPolyChar2.Part52ConcreteDivisors.in_data
#print axioms SuperPolyChar2.Part52ConcreteDivisors.out_data
