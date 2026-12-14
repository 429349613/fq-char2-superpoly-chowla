
import SuperPolyChar2.Part63CompactAxisOffDiagonal
import SuperPolyChar2.Part63MovingReflection

/-!
# Part64 Orientation 2: the actual trace and cofactor coordinates

The input to the long axis is a monic H of degree n, not a fixed
lower-degree shift. Removing two coefficients gives a *row-dependent*
lower-degree shift. The residue and trace class is taken only after
the fixed-M Bessel average, and the proof below does not infer any
uniform analytic estimate from the row-dependent shift.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 550000

omit [Fintype K] [CharP K 2] in
theorem axisTwo_coeff_of_monic {F : K[X]} {a : ℕ} (fm : F.Monic) (fd : F.natDegree=a) :
    F.coeff a=1 := by
  rw [←fd,coeff_natDegree]
  exact fm

omit [Fintype K] in
theorem axisTwo_trace_mul_square {s Q : K[X]} (sm : s.Monic) (qm : Q.Monic) :
    (s^2*Q).nextCoeff=Q.nextCoeff := by
  rw [(sm.pow 2).nextCoeff_mul qm,pow_two, sm.nextCoeff_mul sm,CharTwo.add_self_eq_zero,zero_add]

/-- The trace-normalized monic top section for Y of degree a+1. -/
def axisTwoTop (a : ℕ) (c : K) : K[X] := X^(a+1)+C c*X^a

omit [Fintype K] [CharP K 2] in
theorem axisTwo_top_add_low {a : ℕ} (c : K) {Z : K[X]} (hz : Z.degree < a) :
    (axisTwoTop a c+Z).Monic ∧ (axisTwoTop a c+Z).natDegree=a+1 ∧
      (axisTwoTop a c+Z).nextCoeff=c := by
  let P := axisTwoTop a c+Z
  have hc (j : ℕ) (hj : a ≤ j) :
      P.coeff j=(if j=a+1 then 1 else 0)+(if j=a then c else 0) := by
    have hZ : Z.coeff j=0 := coeff_eq_zero_of_degree_lt (hz.trans_le (by exact_mod_cast hj))
    dsimp only [P,axisTwoTop]
    rw [coeff_add,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X_pow,hZ,add_zero,mul_ite,mul_one,mul_zero]
  have hc' : P.coeff (a+1)=1 := by rw [hc (a+1) (Nat.le_succ a)]; simp
  have hn : P ≠ 0 := by
    intro ep
    rw [ep,coeff_zero] at hc'
    exact zero_ne_one hc'
  have hD : P.degree < ((a+2:ℕ):WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    rw [hc j (by omega)]
    simp [show j≠a+1 by omega,show j≠a by omega]
  have hnat : P.natDegree=a+1 := by
    have l : a+1 ≤ P.natDegree := le_natDegree_of_ne_zero (by rw [hc']; exact one_ne_zero)
    have u := (natDegree_lt_iff_degree_lt hn).mpr hD
    omega
  refine ⟨?_,hnat,?_⟩
  · unfold Monic leadingCoeff
    rw [hnat,hc']
  · rw [nextCoeff_of_natDegree_pos (by omega : 0<P.natDegree),hnat,show a+1-1=a by omega,
      hc _ le_rfl]
    simp

omit [Fintype K] [CharP K 2] in
theorem axisTwo_top_spec (a : ℕ) (c : K) :
    (axisTwoTop a c).Monic ∧ (axisTwoTop a c).natDegree=a+1 ∧
      (axisTwoTop a c).nextCoeff=c := by
  simpa only [add_zero] using axisTwo_top_add_low c (Z:=(0:K[X])) (by simp)

omit [Fintype K] [CharP K 2] in
theorem axisTwo_top_exact {a : ℕ} (c : K) {Y : K[X]}
    (ym : Y.Monic) (yd : Y.natDegree=a+1) (yc : Y.nextCoeff=c) :
    ∃ Z : degreeLT K a, Y=axisTwoTop a c+Z.val := by
  let Z := Y-axisTwoTop a c
  have hz : Z.degree < a := by
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    change (Y-axisTwoTop a c).coeff j=0
    rw [coeff_sub]
    obtain ⟨tm,td,tc⟩ := axisTwo_top_spec a c
    by_cases h₁ : j=a
    · subst j
      have eY : Y.coeff a=c := by
        rwa [nextCoeff_of_natDegree_pos (by omega : 0<Y.natDegree),yd,show a+1-1=a by omega] at yc
      have eT : (axisTwoTop a c).coeff a=c := by
        rwa [nextCoeff_of_natDegree_pos (by omega : 0<(axisTwoTop a c).natDegree),
          td,show a+1-1=a by omega] at tc
      rw [eY,eT,sub_self]
    · by_cases h₂ : j=a+1
      · subst j
        rw [axisTwo_coeff_of_monic ym yd,axisTwo_coeff_of_monic tm td,sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : Y.natDegree < j),
          coeff_eq_zero_of_natDegree_lt (by omega : (axisTwoTop a c).natDegree < j),sub_zero]
  exact ⟨⟨Z,mem_degreeLT.mpr hz⟩,by dsimp only [Z];ring⟩

omit [Fintype K] in
theorem axisTwo_cancel_degree {P H : K[X]} {a : ℕ}
    (pm : P.Monic) (hm : H.Monic) (pd : P.natDegree=a+1) (hd : H.natDegree=a+1)
    (ht : P.nextCoeff=H.nextCoeff) :
    (P+H).degree < a := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_add]
  by_cases h₁ : j=a
  · subst j
    rw [nextCoeff_of_natDegree_pos (by omega : 0<P.natDegree),
      nextCoeff_of_natDegree_pos (by omega : 0<H.natDegree), pd,hd,show a+1-1=a by omega] at ht
    rw [ht,CharTwo.add_self_eq_zero]
  · by_cases h₂ : j=a+1
    · subst j
      rw [axisTwo_coeff_of_monic pm pd,axisTwo_coeff_of_monic hm hd,CharTwo.add_self_eq_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j),
        coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < j),zero_add]

omit [Fintype K] in
theorem axisTwo_add_profile {P H : K[X]} {a : ℕ}
    (pm : P.Monic) (hm : H.Monic) (pd : P.natDegree=a+1) (hd : H.natDegree=a+1) :
    P.nextCoeff=H.nextCoeff+1 ↔ (P+H).Monic ∧ (P+H).natDegree=a := by
  have hp1 : 0<P.natDegree := by omega
  have hh1 : 0<H.natDegree := by omega
  have traceP : P.nextCoeff=P.coeff a := by rw [nextCoeff_of_natDegree_pos hp1,pd,show a+1-1=a by omega]
  have traceH : H.nextCoeff=H.coeff a := by rw [nextCoeff_of_natDegree_pos hh1,hd,show a+1-1=a by omega]
  rw [traceP,traceH]
  constructor
  · intro ht
    have c : (P+H).coeff a=1 := by
      rw [coeff_add,ht,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
    have hn : P+H≠0 := by
      intro e
      rw [e,coeff_zero] at c
      exact zero_ne_one c
    have hde : (P+H).degree < ((a+1:ℕ):WithBot ℕ) := by
      rw [degree_lt_iff_coeff_zero]
      intro j hj
      rw [coeff_add]
      by_cases h₁ : j=a+1
      · subst j
        rw [axisTwo_coeff_of_monic pm pd,axisTwo_coeff_of_monic hm hd,CharTwo.add_self_eq_zero]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j),
          coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < j),zero_add]
    have hnat : (P+H).natDegree=a := by
      have l : a ≤ (P+H).natDegree := le_natDegree_of_ne_zero (c ▸ one_ne_zero)
      have u := (natDegree_lt_iff_degree_lt hn).mpr hde
      omega
    exact ⟨by unfold Monic leadingCoeff; rwa [hnat],hnat⟩
  · intro h
    have c := axisTwo_coeff_of_monic h.1 h.2
    rw [coeff_add] at c
    have hh := CharTwo.add_self_eq_zero (H.coeff a)
    linear_combination c-hh

omit [Fintype K] [CharP K 2] in
/-- No coprimality predicate changes when the gate is moved to the B side. -/
theorem axisTwo_gate_iff {D M A B H : K[X]} (eq : M*B=D*A+H) (hh : IsCoprime (D*M) H) :
    IsCoprime A H ↔ IsCoprime B H := by
  rw [IsCoprime.mul_left_iff] at hh
  have hh' : IsCoprime (D*A) H ↔ IsCoprime (M*B) H := by
    rw [eq]
    exact ⟨fun u => (shift_unit_self.mpr u.symm).symm,fun u => (shift_unit_self.mp u.symm).symm⟩
  simpa only [IsCoprime.mul_left_iff,hh.1,hh.2,true_and] using hh'

/-- Extract the actual asymmetric side of a strong Goldbach cell. The
trace predicate is part of the summand, not a prime density heuristic. -/
def axisTwoSourceSum (n : ℕ) (H : K[X]) (d e : ℕ)
    (α β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) : ℂ :=
    ∑ M : MonicDegK K e, β M.val *
      ∑ D : MonicDegK K d, ∑ B : MonicDegK K (n-e),
        if IsCoprime M.val D.val ∧ IsCoprime (D.val*M.val) H ∧
          IsCoprime B.val H ∧ D.val∣M.val*B.val+H ∧
          (M.val*B.val).nextCoeff=H.nextCoeff+1 then
            let A := (M.val*B.val+H)/ₘ D.val
            α B.val * (muK A:ℂ) * tag D.val A
        else 0

/-- The CRT B-residue uses only the finite residue of Q and the shift H. -/
def axisTwoBStar (M H D : K[X]) : K[X] := (compactAxisLift M H D).1

def axisTwoB (D b : K[X]) (a : ℕ) (t : K) (Z : K[X]) : K[X] :=
  b+D*(axisTwoTop a t+Z)

omit [Fintype K] [CharP K 2] in
theorem axisTwo_B_independent {s H Q₀ Q₁ D : K[X]} (dm : D.Monic)
    (hcop : IsCoprime (s^2*Q₀) D) (hc : D ∣ Q₀-Q₁)
    (ht : Q₀.nextCoeff=Q₁.nextCoeff)
    (a : ℕ) (Z : K[X]) :
    axisTwoB D (axisTwoBStar (s^2*Q₀) H D) a
        (Q₀.nextCoeff+H.nextCoeff+D.nextCoeff+1) Z =
      axisTwoB D (axisTwoBStar (s^2*Q₁) H D) a
        (Q₁.nextCoeff+H.nextCoeff+D.nextCoeff+1) Z := by
  have hc' : D∣s^2*Q₀-s^2*Q₁ := by
    rw [←mul_sub]
    exact dvd_mul_of_dvd_right hc _
  obtain ⟨_,hB⟩ := compact_axis_lift_congr dm hcop hc' H
  unfold axisTwoBStar
  rw [hB,ht]

omit [Fintype K] in
/-- Replace low Z by its monic translate X^a+Z. The two high
coefficients of H+MDL both cancel; no dependency on D or M is hidden. -/
theorem axisTwo_adjusted_shift_low {D M H : K[X]} {n d e a : ℕ}
    (dm : D.Monic) (mm : M.Monic) (hm : H.Monic)
    (dd : D.natDegree=d) (md : M.natDegree=e) (hd : H.natDegree=n)
    (hdeg : e+d+a+1=n) :
    (H+(M*D)*axisTwoTop a (H.nextCoeff+M.nextCoeff+D.nextCoeff)).degree < ((n-1:ℕ):WithBot ℕ) := by
  let L := axisTwoTop a (H.nextCoeff+M.nextCoeff+D.nextCoeff)
  have spec := axisTwo_top_spec a (H.nextCoeff+M.nextCoeff+D.nextCoeff)
  change L.Monic ∧ L.natDegree=a+1 ∧ L.nextCoeff=H.nextCoeff+M.nextCoeff+D.nextCoeff at spec
  obtain ⟨lm,ld,ltc⟩ := spec
  have lm' : ((M*D)*L).Monic := (mm.mul dm).mul lm
  have ld' : ((M*D)*L).natDegree=(n-1)+1 := by
    rw [(mm.mul dm).natDegree_mul lm,mm.natDegree_mul dm,md,dd,ld]
    omega
  have ht : H.nextCoeff=((M*D)*L).nextCoeff := by
    rw [(mm.mul dm).nextCoeff_mul lm,mm.nextCoeff_mul dm,ltc]
    linear_combination -(CharTwo.add_self_eq_zero M.nextCoeff)-(CharTwo.add_self_eq_zero D.nextCoeff)
  exact axisTwo_cancel_degree hm lm' (by omega) ld' ht

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.axisTwo_add_profile
#print axioms SuperPolyChar2.Part64.axisTwo_gate_iff
#print axioms SuperPolyChar2.Part64.axisTwo_B_independent
#print axioms SuperPolyChar2.Part64.axisTwo_adjusted_shift_low
