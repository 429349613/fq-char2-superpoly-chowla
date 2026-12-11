import SuperPolyChar2.Part56StepanovBranchVanishing
import SuperPolyChar2.Part56StepanovAuxClearing
import SuperPolyChar2.Part56ThreePoleSymmetry

/-! # Scalar bookkeeping for the genuine elementary three-pole bound -/
namespace SuperPolyChar2.Part56StepanovScalar

open Finset Polynomial Char2Chowla.Part1 Char2Chowla.Part27a1
open Part56StepanovBudget Part56ThreePoleSymmetry
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def value (a b c e u : K) : K := a/u+b/(u+1)+c*u+e

noncomputable def twistedSum (a b c e : K) : ℤ :=
  ∑ u∈domain K, signZ2 (trK (value a b c e u))

noncomputable def splitAbscissae (a b c e : K) : Finset K :=
  (domain K).filter (fun u => trK (value a b c e u)=0)

omit [CharP K 2] in
theorem domain_card : (domain K).card=Fintype.card K-2 := by
  have E : domain K = ((univ : Finset K).erase 0).erase 1 := by
    ext u
    simp [domain,and_comm]
  rw [E,card_erase_of_mem (by simp),card_erase_of_mem (mem_univ _),card_univ]
  omega

theorem twistedSum_eq_count (a b c e : K) :
    twistedSum a b c e =
      2*((splitAbscissae a b c e).card:ℤ)-((Fintype.card K:ℤ)-2) := by
  have f (u : K) :
      signZ2 (trK (value a b c e u)) =
        (if trK (value a b c e u)=0 then 2 else 0)-1 := by
    rcases (by decide : ∀ t : ZMod 2,t=0 ∨ t=1) (trK (value a b c e u)) with h|h <;>
      simp [h,signZ2_zero,signZ2_one]
  unfold twistedSum
  simp_rw [f,sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul,domain_card,
    mul_one]
  change ((splitAbscissae a b c e).card:ℤ)*2-((Fintype.card K-2:ℕ):ℤ)=_
  rw [Nat.cast_sub (show 2≤Fintype.card K from two_le_qK)]
  ring

theorem twistedSum_flip (a b c e : K) (he : trK e=1) :
    twistedSum a b c e = -twistedSum a b c 0 := by
  unfold twistedSum
  rw [←sum_neg_distrib]
  refine sum_congr rfl (fun u _=>?_)
  unfold value
  rw [add_zero,map_add,signZ2_add,he,signZ2_one,mul_neg,mul_one]

/-- Effective safe parameter existence; no asymptotic rounding assumption. -/
theorem safe_parameters (r : ℕ) (hr : 1≤r) :
    ∃ A B D : ℕ, 2*(A+1)=2^(r+1) ∧ 2*B=D+10 ∧ 2≤D ∧
      D^2≤2^(r+1) ∧ 2^(r+1)≤2*D^2 ∧ D<2^(r+1) := by
  let t := (r+1)/2
  let D := 2^t
  let A := 2^r-1
  let B := D/2+5
  have ht : 1≤t := by dsimp [t]; omega
  have t0 : t=(t-1)+1 := by omega
  have d2 : 2≤D := by
    change 2^1≤2^t
    exact Nat.pow_le_pow_right (by decide) ht
  have dEven : D%2=0 := by
    change (2^t)%2=0
    rw [t0,pow_succ]
    omega
  refine ⟨A,B,D,?_,?_,d2,?_,?_,?_⟩
  · have rpos : 1≤2^r := Nat.one_le_pow _ _ (by decide)
    dsimp [A]
    rw [Nat.sub_add_cancel rpos,pow_succ']
  · dsimp [B]
    omega
  · change (2^t)^2≤2^(r+1)
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega)
  · change 2^(r+1)≤2*(2^t)^2
    rw [←pow_mul,←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega)
  · change 2^t<2^(r+1)
    exact Nat.pow_lt_pow_right (by decide) (by dsimp [t]; omega)

/-- Converts actual numerator root multiplicities and the global degree
budget into the explicit one-sided bound. The branch production and
numerator degree verification are deliberately not assumed elsewhere. -/
theorem scalar_upper_of_polynomial (a b c e : K) (P : K[X]) (D : ℕ)
    (hP : P≠0) (hD : 2≤D) (hDlow : D^2≤Fintype.card K)
    (hDhi : Fintype.card K≤2*D^2)
    (hdeg : P.natDegree≤Fintype.card K*D+14*Fintype.card K+1)
    (hroot : ∀ u ∈ splitAbscissae a b c e, 2*D≤rootMultiplicity u P) :
    (twistedSum a b c e : ℝ) ≤ 30*Real.sqrt (Fintype.card K:ℝ) := by
  have H := (paired_root_degree_gate (splitAbscissae a b c e) hP D hroot).trans hdeg
  have U := count_budget (q:=(Fintype.card K:ℤ)) (D:=(D:ℤ))
    (N:=2*((splitAbscissae a b c e).card:ℤ))
    (by exact_mod_cast hD) (by exact_mod_cast hDhi) (by exact_mod_cast H)
  have V : (D:ℝ)≤Real.sqrt (Fintype.card K:ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast hDlow
  rw [twistedSum_eq_count]
  have UR : 2*((splitAbscissae a b c e).card:ℝ)-((Fintype.card K:ℝ)-2) ≤ 30*(D:ℝ) := by
    exact_mod_cast U
  push_cast
  exact UR.trans (mul_le_mul_of_nonneg_left V (by norm_num))

end SuperPolyChar2.Part56StepanovScalar
#print axioms SuperPolyChar2.Part56StepanovScalar.safe_parameters
#print axioms SuperPolyChar2.Part56StepanovScalar.scalar_upper_of_polynomial