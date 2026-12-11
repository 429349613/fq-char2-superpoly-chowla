import SuperPolyChar2.Part55OrdinaryRIPhysicalChild

/-! # The compact labelled step on an actual child function -/
namespace SuperPolyChar2.Part55OrdinaryRIPhysicalCompact

open Finset Polynomial Filter Set
open Part55OrdinaryMesh Part55OrdinaryRIWalk Part55OrdinaryRIOneStep
open Part55OrdinaryRICutoffs Part55OrdinaryRICompactChild Part55OrdinaryRICompactRow
open Part55OrdinaryRIPhysicalChild Part55OrdinaryRIHighContract
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1750000

theorem compact_step {h : K[X]} (hn : h≠0) (w : ℕ) (w1 : 1≤ w) (b : Bool)
    (f : State h→ℝ) (g : ℝ→ℝ)
    (Path : PathLimit (!b) f g)
    {C : ℝ} (C0 : 0≤ C)
    (bg : ∀ t≥(childMin b:ℝ), |g t|≤ C*Real.exp (-t))
    (cg : ContinuousOn g (Set.Ici (childMin b:ℝ)))
    (I : ℕ→State h) (fit : ∀ n, fitB b (I n))
    (zt : Tendsto (fun n=>(I n).z) atTop atTop)
    {s a : ℝ} (st : Tendsto (fun n=>ratio (I n)) atTop (𝓝 s))
    (a0 : 0< a) (a3 : a<1/3) :
    Tendsto (fun n=>
      ∑ p∈(I n).P.toFinset.filter (fun p=>p.natDegree∈Finset.Ico
        (⌊a*((I n).z:ℝ)⌋₊+1) (rowUpper b (I n))),
          wt (I n).P p*f (safeChild (I n) p))
      atTop (𝓝 (∫ t in a..rowCap b s, g (s/t-1)/t^2)) := by
  let Z (n : ℕ) := (I n).z
  let l (n : ℕ) := ⌊a*(Z n:ℝ)⌋₊+1
  let u (n : ℕ) := rowUpper b (I n)
  let c : ℝ := childMin b
  let F (x : ℝ×ℝ) := g (max c (x.1/x.2-1))
  let S : ℝ := baseMin b
  let T := s+1
  have sLo : S≤ s := le_of_tendsto_of_tendsto tendsto_const_nhds st (Eventually.of_forall fun n=>ratio_base _ _ (fit n))
  have SF : ∀ᶠ n in atTop, ratio (I n)∈Set.Icc S T := by
    filter_upwards [st.eventually_lt_const (show s< T by dsimp [T]; linarith)] with n hT
    exact ⟨ratio_base _ _ (fit n),hT.le⟩
  have CO : ∀ᶠ n in atTop,w≤ l n ∧ l n≤ u n ∧ a≤ mesh (Z n) (l n) :=
    cut_eventual I b w fit zt st a0 a3
  have cap1 : rowCap b s≤1 := by cases b <;> simp [rowCap]
  have capLo := rowCap_lower b sLo
  have Zp (n : ℕ) : 0<(Z n:ℝ) := by
    exact_mod_cast (show 0< Z n by have h:=(I n).zpos; dsimp [Z]; omega)
  have capBound (n : ℕ) : mesh (Z n) (u n)≤ 1 :=
    (div_le_one (Zp n)).mpr (by exact_mod_cast cap_le_z b (I n))
  have fitAB : ∀ᶠ n in atTop,l n≤ u n ∧ a≤ mesh (Z n) (l n) ∧ mesh (Z n) (u n)≤1 :=
    CO.mono fun n h=>⟨h.2.1,h.2.2,capBound n⟩
  have c0 : 0≤ c := by dsimp [c]; positivity
  have Fcont : ContinuousOn F (Set.Icc S T ×ˢ Set.Icc a 1) := by
    have A : ContinuousOn (fun x : ℝ×ℝ=>x.1/x.2-1) (Set.Icc S T ×ˢ Set.Icc a 1) :=
      (continuous_fst.continuousOn.div continuous_snd.continuousOn
        (fun x (hx : x∈Set.Icc S T ×ˢ Set.Icc a 1)=>(a0.trans_le hx.2.1).ne')).sub continuousOn_const
    exact cg.comp (continuous_max.comp_continuousOn (continuousOn_const.prodMk A))
      (fun x _=>show c ≤ max c (x.1/x.2-1) from le_max_left _ _)
  have FB : ∀ x∈Set.Icc S T ×ˢ Set.Icc a 1, |F x|≤ C := by
    intro x _
    refine (bg _ (le_max_left _ _)).trans ?_
    exact mul_le_of_le_one_right C0 (Real.exp_le_one_iff.mpr (by linarith [le_max_left c (x.1/x.2-1)]))
  let V (n : ℕ) : Set K[X] := {p | p∈(I n).P ∧ p.natDegree∈Finset.Ico (l n) (u n) ∧
    w≤ l n ∧ a≤ mesh (Z n) (l n) ∧ ratio (I n)≤ T}
  have Good (n : ℕ) (p : K[X]) (hp : p∈V n) :
      p∈rowSet w b (I n) ∧ a*((Z n:ℝ))≤ p.natDegree := by
    obtain ⟨hP,dl,wl,al,_⟩ := hp
    have D : a≤ mesh (Z n) p.natDegree :=
      al.trans (div_le_div_of_nonneg_right (by exact_mod_cast (mem_Ico.mp dl).1) (Zp n).le)
    exact ⟨cut_mem_row _ _ _ _ wl p hP dl,(le_div_iff₀ (Zp n)).mp D⟩
  have comp : IsCompact (Set.Icc c (T/a)) := isCompact_Icc
  have inside (n : ℕ) (p : K[X]) (hp : p∈V n) : ratio (safeChild (I n) p)∈Set.Icc c (T/a) := by
    have G := Good n p hp
    have sd := row_safe w1 b (I n) (fit n) G.1
    have cn : fitB (!b) (safeChild (I n) p) := (flip_fit _ b).mpr sd.2.2.2
    have low : c≤ ratio (safeChild (I n) p) := by cases b <;> exact ratio_base _ _ cn
    refine ⟨low,?_⟩
    rw [child_ratio b (I n) (fit n) w w1 p G.1]
    have lM : a≤ mesh (Z n) p.natDegree := (le_div_iff₀ (Zp n)).mpr G.2
    have rp : 0≤ ratio (I n) := by unfold ratio; positivity
    have h := div_le_div_of_nonneg_left rp a0 lM
    have h' := div_le_div_of_nonneg_right hp.2.2.2.2 a0.le
    linarith only [h,h']
  have childE : ∀ ε : ℝ, 0< ε → ∀ᶠ n in atTop, ∀ p∈V n,
      |f (safeChild (I n) p) - g (ratio (safeChild (I n) p))| ≤ ε := by
    apply uniform_children V (fun n p=>ratio (safeChild (I n) p))
      (fun n p=>|f (safeChild (I n) p)-g (ratio (safeChild (I n) p))|) comp inside
    intro n p t nd hp ht rt
    let J (k : ℕ) := safeChild (I (n k)) (p k)
    have fit' (k : ℕ) : fitB (!b) (J k) := (flip_fit _ b).mpr
      (row_safe w1 b (I (n k)) (fit (n k)) (Good (n k) (p k) (hp k)).1).2.2.2
    have zt' : Tendsto (fun k=>(J k).z) atTop atTop := by
      apply tendsto_atTop.mpr
      intro A
      filter_upwards [(zt.comp nd).eventually_ge_atTop ⌈(A:ℝ)/a⌉₊] with k hk
      have Zk : (A:ℝ)/a≤(Z (n k):ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
      have dz := (row_safe w1 b (I (n k)) (fit (n k)) (Good (n k) (p k) (hp k)).1).1
      have D := (Good (n k) (p k) (hp k)).2
      rw [show (J k).z=(p k).natDegree from dz]
      have E : (A:ℝ)≤((p k).natDegree:ℝ) :=
        ((div_le_iff₀ a0).mp Zk).trans (by simpa only [mul_comm] using D)
      exact_mod_cast E
    have Rt : Tendsto (fun k=>g (ratio (J k))) atTop (𝓝 (g t)) :=
      (cg t ht.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨rt,Eventually.of_forall fun k=>(inside (n k) (p k) (hp k)).1⟩)
    have sub := (Path J t fit' zt' rt).sub Rt
    simpa only [sub_self,abs_zero] using sub.abs
  have approx : ∀ ε : ℝ, 0< ε → ∀ᶠ n in atTop,∀ p∈(I n).P,
      p.natDegree∈Finset.Ico (l n) (u n) →
      |f (safeChild (I n) p)-F (ratio (I n),mesh (Z n) p.natDegree)|≤ε := by
    intro ε εp
    filter_upwards [childE ε εp,CO,SF] with n en co sn
    intro p hP dp
    have hp : p∈V n := ⟨hP,dp,co.1,co.2.2,sn.2⟩
    have J := inside n p hp
    have d := child_ratio b (I n) (fit n) w w1 p (Good n p hp).1
    dsimp [F]
    rw [←d,max_eq_right J.1]
    exact en p hp
  have M := compact_row_tendsto h hn F (fun n p=>f (safeChild (I n) p))
    (fun n=>ratio (I n)) Z l u (fun n=>(I n).P) a0 (by linarith) le_rfl Fcont FB C0
    ⟨sLo, by dsimp [T]; linarith⟩ ⟨le_rfl,by linarith⟩ ⟨a3.le.trans capLo,cap1⟩
    st SF zt (floor_lower_tendsto zt a0.le) (cap_tendsto I b zt st) fitAB
    (Eventually.of_forall (fun n=>⟨(I n).distinct,(I n).sorted,(I n).window⟩)) approx
  convert M using 1
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have H : t∈Set.Icc a (rowCap b s) := by simpa only [uIcc_of_le (a3.le.trans capLo)] using ht
  have tp : 0< t := a0.trans_le H.1
  have cc : c≤ s/t-1 := by
    cases b
    · change (1:ℝ)≤ s/t-1
      have L : (2:ℝ)≤ s := sLo
      have U : t≤1 := H.2
      have E := (le_div_iff₀ tp).mpr (show 2*t≤ s by linarith)
      linarith
    · change (2:ℝ)≤ s/t-1
      have C : t≤ min 1 (s/3) := H.2
      have U := (le_min_iff.mp C).2
      have E := (le_div_iff₀ tp).mpr (show 3*t≤ s by linarith)
      linarith
  dsimp [F]
  rw [max_eq_right cc]

end SuperPolyChar2.Part55OrdinaryRIPhysicalCompact

#print axioms SuperPolyChar2.Part55OrdinaryRIPhysicalCompact.compact_step
