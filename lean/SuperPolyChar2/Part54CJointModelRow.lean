import SuperPolyChar2.Part54CJointRows
import SuperPolyChar2.Part54CStripZeroMode

/-! # Concrete squarefree row zero-mode is the joint Bernoulli hit moment -/
namespace SuperPolyChar2.Part54CJointModelRow

open Polynomial Finset UniqueFactorizationMonoid Part47e Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part54CStripBinaryBox Part54CJointRows Part54CBernoulliPolynomial
open Part54CBernoulliRows Part54CStripMajorant Part55SwitchSieveAssembly Part55SwitchProfile
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
noncomputable local instance (priority := 10000) : DecidableEq F := Classical.decEq F
noncomputable local instance (priority := 10000) (S : Finset F[X]) : DecidableEq (↥S) := Classical.decEq _

private theorem factor_prod {m : F[X]} (mm : m.Monic) (sq : Squarefree m) :
    (∏ p∈(normalizedFactors m).toFinset,p)=m := by
  have nd := (squarefree_iff_nodup_normalizedFactors mm.ne_zero).mp sq
  unfold Finset.prod
  rw [Multiset.toFinset_val,Multiset.map_id',Multiset.dedup_eq_self.mpr nd]
  exact (prod_normalizedFactors_eq mm.ne_zero).trans mm.normalize_eq_self

private def valEmb (S : Finset F[X]) : S ↪ F[X] :=
  ⟨Subtype.val,Subtype.val_injective⟩

private theorem mem_required {S : Finset F[X]} {m : F[X]} {p : S} :
    p∈required S m ↔ (p:F[X]) ∈ normalizedFactors m := by
  unfold required
  simp only [mem_filter,mem_univ,true_and,Multiset.mem_toFinset]

private theorem required_prod {S : Finset F[X]} {m : F[X]}
    (inc : (normalizedFactors m).toFinset ⊆ S) (f : F[X]→ℝ) :
    (∏ p∈required S m, f (p:F[X])) = ∏ p∈(normalizedFactors m).toFinset,f p := by
  have E : (required S m).map (valEmb S) = (normalizedFactors m).toFinset := by
    ext p
    constructor
    · intro h
      obtain ⟨⟨q,hq⟩,he,e⟩ := mem_map.mp h
      change q=p at e
      subst q
      exact Multiset.mem_toFinset.mpr (mem_required.mp he)
    · intro h
      exact mem_map.mpr ⟨⟨p,inc h⟩,mem_required.mpr (Multiset.mem_toFinset.mp h),rfl⟩
  rw [←E,prod_map]
  rfl

private theorem one_row {S : Finset F[X]} {m : F[X]} (mm : m.Monic) (sq : Squarefree m)
    (inc : (normalizedFactors m).toFinset ⊆ S) :
    (∏ p∈required S m, residueRecip (p:F[X])) = ((2:ℝ)^m.natDegree)⁻¹ := by
  rw [required_prod inc]
  simp only [residueRecip,show (qK F:ℝ)=2 by simp [qK],Finset.prod_inv_distrib,Finset.prod_pow_eq_pow_sum]
  have E : (∏ p∈(normalizedFactors m).toFinset,p).natDegree =
      ∑ p∈(normalizedFactors m).toFinset,p.natDegree := by
    exact natDegree_prod_of_monic _ id (fun p hp =>
      ((Polynomial.mem_normalizedFactors_iff mm.ne_zero).mp (Multiset.mem_toFinset.mp hp)).2.1)
  rw [factor_prod mm sq] at E
  rw [←E]

private theorem third_row {S : Finset F[X]} {m h : F[X]} {z : ℕ}
    (hs : S⊆sievePlaces z h) (mm : m.Monic) (sq : Squarefree m)
    (inc : (normalizedFactors m).toFinset⊆S) :
    (∏ p∈required S m, residueRecip (p:F[X])*(1-residueRecip (p:F[X]))) =
      (residueUnitCount m:ℝ)/((2:ℝ)^m.natDegree)^2 := by
  let u (p : S) := residueRecip (p:F[X])
  have one := one_row mm sq inc
  have three := row_moment hs mm sq inc
  change (∏ p∈required S m,u p*(1-u p)) = _
  calc
    _ = ∏ p∈required S m,(u p)^2 * (u p/(1-u p))⁻¹ := by
      apply prod_congr rfl
      intro p _
      have hu : u p≠0 := by
        unfold u residueRecip
        exact inv_ne_zero (pow_ne_zero _ (by simp [qK]))
      rw [inv_div]
      field_simp
    _ = _ := by
      rw [prod_mul_distrib,Finset.prod_pow,Finset.prod_inv_distrib]
      change (∏ p∈required S m, residueRecip (p:F[X]))^2 *
        (∏ p∈required S m, residueRecip (p:F[X])/(1-residueRecip (p:F[X])))⁻¹ = _
      rw [one,three,inv_inv,div_eq_mul_inv,mul_comm]
      congr 1
      exact (inv_pow ((2:ℝ)^m.natDegree) 2)

private theorem required_disjoint {S : Finset F[X]} {a b c : F[X]}
    (am : a.Monic) (bm : b.Monic) (cm : c.Monic) (cs : Squarefree c)
    (inc : (normalizedFactors c).toFinset⊆S) :
    Disjoint (required S c) (required S a∪required S b) ↔ IsCoprime c (a*b) := by
  constructor
  · intro D
    rw [←factor_prod cm cs]
    apply IsCoprime.prod_left
    intro p hp
    obtain ⟨pi,pm,_⟩ := (Polynomial.mem_normalizedFactors_iff cm.ne_zero).mp (Multiset.mem_toFinset.mp hp)
    exact pi.coprime_iff_not_dvd.mpr (fun dv => by
      let j : S := ⟨p,inc hp⟩
      have hc : j∈required S c := mem_required.mpr (Multiset.mem_toFinset.mp hp)
      apply Finset.disjoint_left.mp D hc
      rcases pi.prime.dvd_mul.mp dv with ha | hb
      · exact mem_union_left _ (mem_required.mpr ((Polynomial.mem_normalizedFactors_iff am.ne_zero).mpr ⟨pi,pm,ha⟩))
      · exact mem_union_right _ (mem_required.mpr ((Polynomial.mem_normalizedFactors_iff bm.ne_zero).mpr ⟨pi,pm,hb⟩)))
  · intro D
    apply Finset.disjoint_left.mpr
    intro p cp abp
    obtain ⟨pi,_,pc⟩ := (Polynomial.mem_normalizedFactors_iff cm.ne_zero).mp (mem_required.mp cp)
    apply pi.not_isUnit
    apply D.isUnit_of_dvd' pc
    rcases mem_union.mp abp with ap|bp
    · exact dvd_mul_of_dvd_left ((Polynomial.mem_normalizedFactors_iff am.ne_zero).mp (mem_required.mp ap)).2.2 b
    · exact dvd_mul_of_dvd_right ((Polynomial.mem_normalizedFactors_iff bm.ne_zero).mp (mem_required.mp bp)).2.2 a

/-- Exact three-hit zero mode of a genuine squarefree row triple. -/
theorem joint_modelRow {S : Finset F[X]} {h : F[X]} {z : ℕ}
    (hs : S⊆sievePlaces z h) {a b c : F[X]}
    (am : a.Monic) (bm : b.Monic) (cm : c.Monic)
    (asq : Squarefree a) (bsq : Squarefree b) (csq : Squarefree c)
    (ai : (normalizedFactors a).toFinset⊆S)
    (bi : (normalizedFactors b).toFinset⊆S)
    (ci : (normalizedFactors c).toFinset⊆S) :
    (∑ x : S→Bool, ∑ y : S→Bool, ∑ w : S→Bool,
      (subsetHit (required S a) x*subsetHit (required S b) y*subsetHit (required S c) w) *
        ∏ j : S, hitMass (residueRecip (j:F[X])) (x j) (y j) (w j)) =
      Part54CStripZeroMode.modelRow (a,b,c) := by
  trans ∏ j : S, requiredProb (residueRecip (j:F[X]))
    (decide (j∈required S a)) (decide (j∈required S b)) (decide (j∈required S c))
  · exact joint_subset (fun j : S => residueRecip (j:F[X]))
      (required S a) (required S b) (required S c)
  rw [required_product]
  unfold Part54CStripZeroMode.modelRow
  dsimp only
  by_cases C : IsCoprime c (a*b)
  · rw [ite_eq_left C,ite_eq_left ((required_disjoint am bm cm csq ci).mpr C),
      one_row am asq ai,one_row bm bsq bi,third_row hs cm csq ci]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  · rw [ite_eq_right C,ite_eq_right (fun t => C ((required_disjoint am bm cm csq ci).mp t))]

end SuperPolyChar2.Part54CJointModelRow

#print axioms SuperPolyChar2.Part54CJointModelRow.joint_modelRow
