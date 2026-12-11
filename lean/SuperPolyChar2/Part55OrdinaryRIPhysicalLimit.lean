import SuperPolyChar2.Part55OrdinaryRIPhysicalCompact
import SuperPolyChar2.Part55OrdinaryRIContinuumCut
import SuperPolyChar2.Part55OrdinaryRITruncationLimit

/-! # Full one-step convergence after removing the integer cutoff and tie errors -/
namespace SuperPolyChar2.Part55OrdinaryRIPhysicalLimit

open Finset Filter Polynomial
open Part55OrdinaryMesh Part55OrdinaryRIWalk Part55OrdinaryRIOneStep
open Part55OrdinaryRIPhysicalChild Part55OrdinaryRIPhysicalCompact Part55OrdinaryRIContinuumCut
open Part55OrdinaryRIHighContract Part55OrdinaryRITransitions Part55OrdinaryRISmallRow
open Part55OrdinaryRITruncationLimit
open scoped Topology Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000

noncomputable def row {h : K[X]} (w : ℕ) (b : Bool) (f : State h→ℝ) (i : State h) : ℝ :=
  ∑ p∈rowSet w b i,wt i.P p*f (safeChild i p)

noncomputable def op (b : Bool) (g : ℝ→ℝ) (s : ℝ) : ℝ :=
  (∫ x in Set.Ioi (max (childMin b:ℝ) (s-1)),g x)/s

theorem row_decomp {h : K[X]} (w : ℕ) (b : Bool) (f : State h→ℝ) (i : State h)
    (l : ℕ) (w1 : 1≤ w) (wl : w≤ l) (lu : l≤ rowUpper b i) :
    row w b f i =
      (∑ p∈i.P.toFinset.filter (fun p=>p.natDegree∈Icc w (l-1) ∧
        (if b then 3*p.natDegree< i.R else True)),wt i.P p*f (safeChild i p)) +
      (∑ p∈i.P.toFinset.filter (fun p=>p.natDegree∈Ico l (rowUpper b i)),
        wt i.P p*f (safeChild i p)) +
      (∑ p∈(rowSet w b i).filter (fun p=>p.natDegree=i.z),wt i.P p*f (safeChild i p)) := by
  let S := i.P.toFinset.filter (fun p=>p.natDegree∈Icc w (l-1) ∧
    (if b then 3*p.natDegree< i.R else True))
  let M := i.P.toFinset.filter (fun p=>p.natDegree∈Ico l (rowUpper b i))
  let B := (rowSet w b i).filter (fun p=>p.natDegree=i.z)
  have hSM : Disjoint S M := by
    rw [disjoint_left]
    intro p h1 h2
    have W := (mem_Icc.mp (mem_filter.mp h1).2.1).2
    have L := (mem_Ico.mp (mem_filter.mp h2).2).1
    have l1 := w1.trans wl
    omega
  have hB : Disjoint (S ∪ M) B := by
    rw [disjoint_left]
    intro p hp hq
    have zz := (mem_filter.mp hq).2
    have cap := cap_le_z b i
    rcases mem_union.mp hp with hh | hh
    · have W := (mem_Icc.mp (mem_filter.mp hh).2.1).2
      have l1 := w1.trans wl
      omega
    · have U := (mem_Ico.mp (mem_filter.mp hh).2).2
      omega
  have E : rowSet w b i = S ∪ M ∪ B := split_row i b w l wl (w1.trans wl) lu
  unfold row
  conv_lhs => rw [E,sum_union hB,sum_union hSM]

theorem endpoint_bound {h : K[X]} (w : ℕ) (w1 : 1≤ w) (b : Bool) (i : State h)
    (fit : fitB b i) (wz : w≤ i.z) (f : State h→ℝ)
    {A C : ℝ} (C0 : 0≤ C)
    (coh : ∀ d, w≤ d → d≤ i.z → ∀ pick : K[X]→Prop,
      degreeCoefficient i.P d pick ≤ A*(i.z:ℝ)/(d:ℝ)^2)
    (bf : ∀ j : State h, fitB (!b) j → w≤ j.z → |f j|≤ C*Real.exp (-ratio j)) :
    |∑ p∈(rowSet w b i).filter (fun p=>p.natDegree=i.z), wt i.P p*f (safeChild i p)| ≤ A*C/i.z := by
  let S := (rowSet w b i).filter (fun p=>p.natDegree=i.z)
  have eq : S=i.P.toFinset.filter (fun p=>p.natDegree∈Icc i.z i.z ∧ p∈rowSet w b i) := by
    ext p
    simp only [S,mem_filter,mem_Icc,List.mem_toFinset]
    constructor
    · rintro ⟨hp,rfl0⟩
      exact ⟨(row_mem w1 b i fit hp).1,⟨by omega,by omega⟩,hp⟩
    · rintro ⟨_,⟨L,U⟩,pP⟩
      exact ⟨pP,le_antisymm U L⟩
  have D : |∑ p∈S,wt i.P p*f (safeChild i p)| ≤ ∑ p∈S,wt i.P p*|f (safeChild i p)| := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact le_of_eq (sum_congr rfl fun p hp=>by
      rw [abs_mul,abs_of_nonneg (selection_nonneg i p (row_mem w1 b i fit (mem_filter.mp hp).1).1)])
  have Y (p : K[X]) (_pP : p∈i.P) (hp : p∈rowSet w b i)
      (z1 : i.z≤ p.natDegree) (_z2 : p.natDegree≤ i.z) : |f (safeChild i p)|≤ C := by
    have R := row_safe w1 b i fit hp
    have cb := bf (safeChild i p) ((flip_fit _ b).mpr R.2.2.2) (by rw [R.1]; exact wz.trans z1)
    exact cb.trans (mul_le_of_le_one_right C0
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold ratio; positivity))))
  refine D.trans ?_
  rw [eq]
  have H := group_envelope le_rfl le_rfl i.P i.window (fun d hd dz=>coh d (wz.trans hd) dz)
    (fun p=>p∈rowSet w b i) (fun p=>|f (safeChild i p)|) (fun _=>C) Y
      (fun _ _ _=>C0)
  apply LE.le.trans _ (show (∑ d∈Icc i.z i.z,A*(i.z:ℝ)/(d:ℝ)^2*C)≤A*C/i.z from ?_)
  · convert H using 1
    exact sum_congr (by ext p; simp) (fun _ _=>rfl)
  · rw [Icc_self,sum_singleton]
    have z0 : (i.z:ℝ)≠0 := by exact_mod_cast (show i.z≠0 by have := i.zpos; omega)
    exact le_of_eq (by field_simp [z0])

theorem path_limit_op {h : K[X]} (hn : h≠0) (w : ℕ) (w1 : 1≤ w) (b : Bool)
    (f : State h→ℝ) (g : ℝ→ℝ) (Path : PathLimit (!b) f g)
    {A C : ℝ} (A0 : 0≤ A) (C0 : 0≤ C)
    (coh : ∀ (i : State h) d, w≤ d → d≤ i.z → ∀ pick : K[X]→Prop,
      degreeCoefficient i.P d pick ≤ A*(i.z:ℝ)/(d:ℝ)^2)
    (bf : ∀ j : State h, fitB (!b) j → w≤ j.z → |f j|≤ C*Real.exp (-ratio j))
    (bg : ∀ t≥(childMin b:ℝ), |g t|≤ C*Real.exp (-t))
    (cg : ContinuousOn g (Set.Ici (childMin b:ℝ))) :
    PathLimit b (row w b f) (op b g) := by
  intro I s fit zt st
  have hs : baseMin b≤ s := le_of_tendsto_of_tendsto tendsto_const_nhds st (Eventually.of_forall fun n=>ratio_base _ _ (fit n))
  let a (k : ℕ) : ℝ := 1/((k:ℝ)+4)
  have ap (k : ℕ) : 0< a k := by dsimp [a]; positivity
  have a3 (k : ℕ) : a k<1/3 := by
    dsimp [a]
    apply one_div_lt_one_div_of_lt (by norm_num)
    linarith [show 0≤(k:ℝ) by positivity]
  let ds (k : ℕ) := Real.exp (2-1/(a k))
  let E₁ (k : ℕ) := A*C*ds k+a k
  let E₂ (k : ℕ) := (2*C*Real.exp 1/s^2)*a k
  have Kt : Tendsto (fun k : ℕ=>(k:ℝ)+4) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have at0 : Tendsto a atTop (𝓝 0) := by
    unfold a
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp Kt
  have dt0 : Tendsto ds atTop (𝓝 0) := by
    have eq (k : ℕ) : 2-1/(a k)=-((k:ℝ)+2) := by simp [a]; ring
    unfold ds
    simp only [eq]
    have Kt' : Tendsto (fun k : ℕ=>(k:ℝ)+2) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp Kt')
  have E10 : Tendsto E₁ atTop (𝓝 0) := by
    unfold E₁
    simpa only [mul_zero,zero_add] using (tendsto_const_nhds.mul dt0).add at0
  have E20 : Tendsto E₂ atTop (𝓝 0) := by
    unfold E₂
    simpa only [mul_zero] using tendsto_const_nhds.mul at0
  apply tendsto_of_truncations (fun k=>compact_step hn w w1 b f g Path C0 bg cg I fit zt st (ap k) (a3 k)) E10 E20
  · intro k
    have CO := cut_eventual I b w fit zt st (ap k) (a3 k)
    have TZ := (Part55OrdinaryRICutoffs.reciprocal_tendsto zt).const_mul (A*C*(9*Real.exp 1+1))
    have Evt : ∀ᶠ n in atTop, A*C*(9*Real.exp 1+1)/((I n).z:ℝ)≤ a k := by
      have H : Tendsto (fun n=>A*C*(9*Real.exp 1+1)/((I n).z:ℝ)) atTop (𝓝 0) :=
        by simpa only [div_eq_mul_inv,mul_zero] using TZ
      exact (H.eventually_lt_const (ap k)).mono fun _ hf=>hf.le
    filter_upwards [CO,zt.eventually_ge_atTop w,Evt] with n co wn en
    let j := I n
    let l := ⌊a k*(j.z:ℝ)⌋₊+1
    have wl : w≤ l := co.1
    have lu : l≤ rowUpper b j := co.2.1
    let pick (p : K[X]) := if b then 3*p.natDegree< j.R else True
    let G (p : K[X]) := f (safeChild j p)
    have F (p : K[X]) (pp : p∈j.P) (pk : pick p) (wp : w≤ p.natDegree)
        (_ : p.natDegree≤ l-1) :
        |G p|≤ C*Real.exp (-(((j.R:ℝ)-p.natDegree)/p.natDegree)) := by
      have hP : p∈rowSet w b j := by
        cases b
        · simp only [rowSet,Bool.false_eq_true,↓reduceIte,Part55OrdinaryRIActualRecurrence.highs,
            mem_filter,List.mem_toFinset]
          exact ⟨pp,wp⟩
        · simp only [rowSet,↓reduceIte,Part55OrdinaryRIActualRecurrence.selectedHigh,
            Part55OrdinaryRIActualRecurrence.highs,mem_filter,List.mem_toFinset]
          exact ⟨⟨pp,wp⟩,pk⟩
      have sd := row_safe w1 b j (fit n) hP
      have N := bf (safeChild j p) ((flip_fit _ b).mpr sd.2.2.2) (by rw [sd.1]; exact wp)
      have pR := (row_mem w1 b j (fit n) hP).2.2.1.trans j.domain
      simpa only [G,ratio,sd.1,sd.2.1,Nat.cast_sub pR] using N
    have D : ((l-1:ℕ):ℝ)≤ a k*(j.z:ℝ) := by
      dsimp [l]
      exact Nat.floor_le (mul_nonneg (ap k).le (Nat.cast_nonneg _))
    have Q := tail_small j w (l-1) w1 A0 C0 (ap k) (a3 k).le D (coh j) pick G F
    let S := ∑ p∈j.P.toFinset.filter (fun p=>p.natDegree∈Icc w (l-1) ∧ pick p),wt j.P p*G p
    let B := ∑ p∈(rowSet w b j).filter (fun p=>p.natDegree=j.z),wt j.P p*G p
    have exp1 : 1≤ Real.exp ((j.R:ℝ)/j.z) := Real.one_le_exp_iff.mpr (by positivity)
    have L : |S|≤ A*C*(ds k+9*Real.exp 1/j.z) := by
      have H := (le_mul_of_one_le_left (abs_nonneg _) exp1).trans Q
      convert H using 2
      unfold S
      exact Finset.sum_congr (by ext p; simp) (fun _ _=>rfl)
    have R := endpoint_bound w w1 b j (fit n) wn f C0 (coh j) bf
    rw [Real.dist_eq, row_decomp w b f j l w1 wl lu]
    let M := ∑ p∈j.P.toFinset.filter (fun p=>p.natDegree∈Ico l (rowUpper b j)),wt j.P p*G p
    change |S+M+B-M|≤ E₁ k
    rw [show S+M+B-M=S+B by ring]
    refine (abs_add_le _ _).trans ((add_le_add L R).trans ?_)
    dsimp [E₁]
    have U : A*C*(ds k+9*Real.exp 1/j.z)+A*C/j.z =
      A*C*ds k+(A*C*(9*Real.exp 1+1))/j.z := by ring
    rw [U]
    exact add_le_add_right en _
  · intro k
    rw [Real.dist_eq]
    exact continuum_cut b C0 hs (ap k) (a3 k) cg bg

end SuperPolyChar2.Part55OrdinaryRIPhysicalLimit

#print axioms SuperPolyChar2.Part55OrdinaryRIPhysicalLimit.path_limit_op
