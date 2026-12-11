import SuperPolyChar2.Part52JointIncidence
import SuperPolyChar2.Part52JointEventPolynomial
import Char2Chowla.Part27b2CSplitAndRegimesFq

/-! # Matching the actual joint divisor expansion to its finite probability law -/
namespace SuperPolyChar2.Part52ActualJointModel
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open Part52JointIncidence Part52JointEventPolynomial
open Part52BinMoments Part52JointBernoulliMoments
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK
@[instance_reducible] noncomputable def polyDecEq : DecidableEq K[X] := Classical.decEq _
attribute [local instance 10000] polyDecEq

noncomputable def localProb (P : K[X]) : ℝ := ((qK K:ℝ)⁻¹)^P.natDegree

omit [Fintype K] in
private theorem product_coprime {D C : Finset K[X]} (dc : Disjoint D C)
    (dp : ∀ i∈D,i.Monic ∧ Irreducible i) (cp : ∀ i∈C,i.Monic ∧ Irreducible i) :
    IsCoprime (∏ i∈D,i) (∏ i∈C,i) := by
  apply IsCoprime.prod_left
  intro i hi
  apply IsCoprime.prod_right
  intro j hj
  apply (dp i hi).2.coprime_iff_not_dvd.mpr
  intro ij
  have e := monic_prime_dvd_prime_eq (dp i hi).1 (cp j hj).1
    (dp i hi).2.prime (cp j hj).2.prime ij
  exact (disjoint_left.mp dc hi) (e ▸ hj)

private theorem product_probability (D : Finset K[X])
    (dm : ∀ i∈D,i.Monic) :
    (∏ i∈D,localProb i) = ((qK K:ℝ)⁻¹)^(∏ i∈D,i).natDegree := by
  unfold localProb
  rw [prod_pow_eq_pow_sum,Polynomial.natDegree_prod]
  intro i hi
  exact (dm i hi).ne_zero

private theorem pair_event {U h : K[X]} {S T : Finset K[X]}
    (sp : ∀ i∈S,i.Monic ∧ Irreducible i)
    (tp : ∀ i∈T,i.Monic ∧ Irreducible i)
    (tc : ∀ i∈T,IsCoprime U i ∧ IsCoprime i h)
    {D C : Finset K[X]} (ds : D⊆S) (ct : C⊆T)
    (n : ℕ) (degree : (∏ i∈D,i).natDegree+(∏ i∈C,i).natDegree≤n) :
    (∑ F : MonicDegK K n,
      if D⊆S.filter (·∣F.1) ∧ C⊆T.filter (·∣U*F.1+h) then (1:ℝ) else 0) =
      if Disjoint D C then (qK K:ℝ)^n*((∏ i∈D,localProb i)*(∏ i∈C,localProb i)) else 0 := by
  have dp (i) (hi : i∈D) := sp i (ds hi)
  have cp (i) (hi : i∈C) := tp i (ct hi)
  let d := ∏ i∈D,i
  let c := ∏ i∈C,i
  have h1 (F : K[X]) : D⊆S.filter (·∣F) ↔ d∣F := by
    unfold d
    rw [prod_monic_primes_dvd_iff_K (fun i hi => (dp i hi).1)
      (fun i hi => (dp i hi).2.prime) F]
    exact ⟨fun H i hi => (mem_filter.mp (H hi)).2,
      fun H i hi => mem_filter.mpr ⟨ds hi,H i hi⟩⟩
  have h2 (F : K[X]) : C⊆T.filter (·∣F) ↔ c∣F := by
    unfold c
    rw [prod_monic_primes_dvd_iff_K (fun i hi => (cp i hi).1)
      (fun i hi => (cp i hi).2.prime) F]
    exact ⟨fun H i hi => (mem_filter.mp (H hi)).2,
      fun H i hi => mem_filter.mpr ⟨ct hi,H i hi⟩⟩
  simp_rw [h1,h2]
  by_cases dc : Disjoint D C
  · rw [ite_eq_left dc,sum_boole]
    have dm : d.Monic := monic_prod_of_monic _ _ (fun i hi => (dp i hi).1)
    have cm : c.Monic := monic_prod_of_monic _ _ (fun i hi => (cp i hi).1)
    have uc : IsCoprime U c := IsCoprime.prod_right (fun i hi => (tc i (ct hi)).1)
    rw [compatible_count dm cm (product_coprime dc dp cp) uc degree]
    rw [product_probability D (fun i hi => (dp i hi).1),
      product_probability C (fun i hi => (cp i hi).1),←pow_add,inv_pow]
    push_cast
    have qp : (qK K:ℝ)≠0 := by exact_mod_cast (Fintype.card_ne_zero (α:=K))
    set e := d.natDegree+c.natDegree
    change e≤n at degree
    change (qK K:ℝ)^(n-e)=(qK K:ℝ)^n*((qK K:ℝ)^e)⁻¹
    rw [show (qK K:ℝ)^n=(qK K:ℝ)^(n-e)*(qK K:ℝ)^e by rw [←pow_add,Nat.sub_add_cancel degree]]
    rw [mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ qp),mul_one]
  · rw [ite_eq_right dc]
    obtain ⟨i,hi,hic⟩ := not_disjoint_iff.mp dc
    apply sum_eq_zero
    intro F _
    have no : ¬(d∣F.val ∧ c∣U*F.val+h) := by
      have pd : i∣d := dvd_prod_of_mem _ hi
      have pc : i∣c := dvd_prod_of_mem _ hic
      have hn : ¬i∣h := fun H => (cp i hic).2.not_isUnit
        ((isRelPrime_iff_isCoprime.mpr (tc i (ct hic)).2) dvd_rfl H)
      exact incompatible pd pc hn
    exact ite_eq_right no

/-- The actual monic-layer average of the two divisor polynomials
is exactly the joint model. Zero coefficients carry no degree cost. -/
theorem actual_model {S T : Finset K[X]} (ts : T⊆S)
    (sp : ∀ i∈S,i.Monic ∧ Irreducible i) (U h : K[X])
    (tc : ∀ i∈T,IsCoprime U i ∧ IsCoprime i h)
    (n : ℕ) (u v : Finset K[X]→ℝ)
    (degree : ∀ D∈S.powerset,∀ C∈T.powerset,u D≠0 → v C≠0 →
      (∏ i∈D,i).natDegree+(∏ i∈C,i).natDegree≤n) :
    (∑ F : MonicDegK K n,
      evalPoly S u (S.filter (·∣F.val))*evalPoly T v (T.filter (·∣U*F.val+h))) =
      (qK K:ℝ)^n*(∑ A∈S.powerset,bernoulliMass S A localProb * evalPoly S u A *
        modelPoly T v (conditionalProb A localProb localProb)) := by
  have ne (i : K[X]) (hi : i∈T) : localProb i≠1 := by
    have id := (sp i (ts hi)).2.natDegree_pos
    have Q1 : (1:ℝ)<qK K := by exact_mod_cast (Fintype.one_lt_card (α:=K))
    have Q0 : (0:ℝ)<qK K := by linarith
    exact (pow_lt_one₀ (by positivity) ((inv_lt_one₀ Q0).mpr Q1) id.ne').ne
  rw [joint_event_polynomial S T ts u v localProb localProb ne]
  have pp (F : MonicDegK K n) :
      evalPoly S u (S.filter (·∣F.val))*evalPoly T v (T.filter (·∣U*F.val+h)) =
      ∑ D∈S.powerset,∑ C∈T.powerset,
        (u D*v C)*(if D⊆S.filter (·∣F.val) ∧ C⊆T.filter (·∣U*F.val+h) then 1 else 0) := by
    unfold evalPoly
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro D _
    apply sum_congr rfl
    intro C _
    by_cases dd : D⊆S.filter (·∣F.val) <;> by_cases cc : C⊆T.filter (·∣U*F.val+h) <;> simp [dd,cc]
  simp_rw [pp]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro D hd
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro C hc
  rw [←mul_sum]
  by_cases uD : u D=0
  · simp [uD]
  by_cases vC : v C=0
  · simp [vC]
  rw [pair_event sp (fun i hi => sp i (ts hi)) tc (mem_powerset.mp hd) (mem_powerset.mp hc)
    n (degree D hd C hc uD vC)]
  split_ifs <;> ring

end SuperPolyChar2.Part52ActualJointModel
#print axioms SuperPolyChar2.Part52ActualJointModel.actual_model
