import SuperPolyChar2.Part55OrdinaryRIOneStep
import SuperPolyChar2.Part55OrdinaryRICompactChild

/-! # Uniform compact physical children and exact discrete ratio -/
namespace SuperPolyChar2.Part55OrdinaryRIPhysicalChild

open Finset Polynomial Filter Set
open Part55OrdinaryMesh Part55OrdinaryRIWalk Part55OrdinaryRIOneStep
open Part55OrdinaryRICutoffs Part55OrdinaryRICompactChild Part55OrdinaryRICompactRow
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

def fitB {h : K[X]} (b : Bool) (i : State h) : Prop :=
  (if b then 1 else 2)*i.z ≤ i.R

noncomputable def ratio {h : K[X]} (i : State h) : ℝ := (i.R:ℝ)/i.z

noncomputable def rowCap (b : Bool) (s : ℝ) : ℝ := if b then min 1 (s/3) else 1

def baseMin (b : Bool) : ℝ := if b then 1 else 2

def PathLimit {h : K[X]} (b : Bool) (f : State h→ ℝ) (g : ℝ→ℝ) :=
  ∀ (I : ℕ→State h) (s : ℝ), (∀ n,fitB b (I n)) →
    Tendsto (fun n=>(I n).z) atTop atTop → Tendsto (fun n=>ratio (I n)) atTop (𝓝 s) →
      Tendsto (fun n=>f (I n)) atTop (𝓝 (g s))

theorem flip_fit {h : K[X]} (i : State h) (b : Bool) :
    fitB (!b) i ↔ childMin b*i.z≤ i.R := by cases b <;> rfl

theorem ratio_base {h : K[X]} (i : State h) (b : Bool) (fit : fitB b i) :
    baseMin b ≤ ratio i := by
  have p : (0:ℝ)< i.z := by exact_mod_cast (show 0< i.z by have := i.zpos; omega)
  unfold ratio
  apply (le_div_iff₀ p).mpr
  cases b
  · change 2*i.z≤ i.R at fit
    change 2*(i.z:ℝ)≤ i.R
    exact_mod_cast fit
  · change 1*i.z≤ i.R at fit
    change 1*(i.z:ℝ)≤ i.R
    exact_mod_cast fit

theorem rowCap_lower (b : Bool) {x : ℝ} (h : baseMin b≤ x) :
    (1/3:ℝ)≤ rowCap b x := by
  cases b
  · norm_num [rowCap]
  · simp only [baseMin,↓reduceIte] at h
    unfold rowCap
    simp only [↓reduceIte,le_min_iff]
    constructor <;> linarith

theorem cut_mem_row {h : K[X]} (i : State h) (b : Bool) (w l : ℕ) (wl : w≤ l)
    (p : K[X]) (hP : p∈i.P) (d : p.natDegree∈Finset.Ico l (rowUpper b i)) :
    p∈rowSet w b i := by
  have W := mem_Ico.mp d
  have R1 : 1≤ i.R := i.zpos.trans i.domain
  cases b
  · simp only [rowSet, Bool.false_eq_true, ↓reduceIte,Part55OrdinaryRIActualRecurrence.highs,
      mem_filter,List.mem_toFinset]
    exact ⟨hP,wl.trans W.1⟩
  · have M : p.natDegree<(i.R-1)/3+1 := W.2.trans_le (min_le_right _ _)
    simp only [rowSet,↓reduceIte,Part55OrdinaryRIActualRecurrence.selectedHigh,
      Part55OrdinaryRIActualRecurrence.highs,mem_filter,List.mem_toFinset]
    exact ⟨⟨hP,wl.trans W.1⟩,by omega⟩

theorem child_ratio {h : K[X]} (b : Bool) (i : State h) (fit : fitB b i)
    (w : ℕ) (w1 : 1≤ w) (p : K[X]) (hp : p∈rowSet w b i) :
    ratio (safeChild i p)=ratio i/mesh i.z p.natDegree-1 := by
  obtain ⟨zd,Rd,_,f⟩ := row_safe w1 b i fit hp
  have Zp : 0<(i.z:ℝ) := by exact_mod_cast (show 0< i.z by have := i.zpos; omega)
  have dp : 0<(p.natDegree:ℝ) :=
    by exact_mod_cast (show 0< p.natDegree by have := (row_mem w1 b i fit hp).2.1; omega)
  have dR : p.natDegree≤ i.R := (row_mem w1 b i fit hp).2.2.1.trans i.domain
  unfold ratio mesh
  rw [zd,Rd,Nat.cast_sub dR]
  field_simp [Zp.ne',dp.ne']

theorem cap_tendsto {h : K[X]} (I : ℕ→State h) (b : Bool)
    (zt : Tendsto (fun n=>(I n).z) atTop atTop) {s : ℝ}
    (sT : Tendsto (fun n=>ratio (I n)) atTop (𝓝 s)) :
    Tendsto (fun n=>mesh (I n).z (rowUpper b (I n))) atTop (𝓝 (rowCap b s)) := by
  cases b
  · simp only [rowUpper,rowCap,Bool.false_eq_true,↓reduceIte]
    convert (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)) using 1
    funext n
    exact div_self (by exact_mod_cast (show (I n).z≠0 by have := (I n).zpos; omega))
  · exact upper_grid_tendsto zt sT (Filter.Eventually.of_forall fun n=>
      (I n).zpos.trans (I n).domain)

theorem cut_eventual {h : K[X]} (I : ℕ→State h) (b : Bool) (w : ℕ)
    (fit : ∀ n,fitB b (I n)) (zt : Tendsto (fun n=>(I n).z) atTop atTop)
    {s a : ℝ} (sT : Tendsto (fun n=>ratio (I n)) atTop (𝓝 s)) (a0 : 0< a) (a3 : a<1/3) :
    ∀ᶠ n in atTop, let l := ⌊a*((I n).z:ℝ)⌋₊+1
                   w≤ l ∧ l≤ rowUpper b (I n) ∧ a≤ mesh (I n).z l := by
  have hS := le_of_tendsto_of_tendsto tendsto_const_nhds sT (Eventually.of_forall fun n=>ratio_base (I n) b (fit n))
  have c0 := rowCap_lower b hS
  have L := floor_lower_tendsto zt a0.le
  have U := cap_tendsto I b zt sT
  let mid := (a+1/3)/2
  have m1 : a< mid := by dsimp [mid]; linarith
  have m2 : mid< rowCap b s := by dsimp [mid]; linarith
  filter_upwards [L.eventually_lt_const m1,U.eventually_const_lt m2,
    zt.eventually_ge_atTop ⌈(w:ℝ)/a⌉₊] with n low high zn
  let l := ⌊a*((I n).z:ℝ)⌋₊+1
  have zpos : (0:ℝ)<(I n).z := by exact_mod_cast (show 0<(I n).z by have := (I n).zpos; omega)
  have al : a*((I n).z:ℝ)< l := by
    dsimp [l]
    rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  refine ⟨?_,?_, (le_div_iff₀ zpos).mpr al.le⟩
  · have A := (div_le_iff₀ a0).mp ((Nat.le_ceil _).trans (by exact_mod_cast zn) : (w:ℝ)/a≤(I n).z)
    have E : (w:ℝ)≤(l:ℝ) := A.trans (by simpa only [mul_comm] using al.le)
    exact_mod_cast E
  · have E : (l:ℝ)/((I n).z:ℝ)≤((rowUpper b (I n):ℕ):ℝ)/(I n).z := (low.trans high).le
    exact_mod_cast (div_le_div_iff_of_pos_right zpos).mp E

end SuperPolyChar2.Part55OrdinaryRIPhysicalChild

#print axioms SuperPolyChar2.Part55OrdinaryRIPhysicalChild.child_ratio
#print axioms SuperPolyChar2.Part55OrdinaryRIPhysicalChild.cut_eventual
