import SuperPolyChar2.Part55OrdinaryCalibrationWindow
import SuperPolyChar2.Part55OrdinaryRIWeightDomination
import SuperPolyChar2.Part55OrdinaryRITruePair

/-! # Transfer of strict two-step RI contraction to actual g₀ = |p|⁻¹ -/
namespace SuperPolyChar2.Part55OrdinaryCalibrationPair
open Finset Polynomial Part47e Char2Chowla.Part27a1
open Part55SwitchProfile Part55SwitchSieveAssembly
open Part55OrdinaryRosserMass Part55OrdinaryRINormalized
open Part55OrdinaryRITransitions Part55OrdinaryRIHighContract Part55OrdinaryRITruePair
open Part55OrdinaryCalibrationWindow Part55OrdinaryRIWeightDomination
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option maxHeartbeats 1400000

def wt₀ (P : List K[X]) (p : K[X]) : ℝ :=
  residueRecip p*(euler residueRecip (after p P)/euler residueRecip P)

def highLowerExp₀ (w z : ℕ) (R : ℝ) (P : List K[X]) : ℝ :=
  ∑ p ∈ P.toFinset.filter (fun p => p.natDegree∈Icc w z),
    wt₀ P p*Real.exp (-(R-(p.natDegree:ℝ))/(p.natDegree:ℝ))

def highPair₀ (w z R : ℕ) (P : List K[X]) : ℝ :=
  ∑ p ∈ P.toFinset.filter (fun p=>p.natDegree∈Icc w (min z ((R-1)/3))),
    wt₀ P p*highLowerExp₀ w p.natDegree ((R:ℝ)-p.natDegree) (after p P)

theorem g₀_bounds {z : ℕ} {P : List K[X]} (W : IsAllWindow z P)
    {p : K[X]} (hp : p∈P) : 0≤residueRecip p ∧ residueRecip p<1 := by
  obtain ⟨_,pi,_⟩ := mem_allPlaces.mp (W.2 (List.mem_toFinset.mpr hp))
  have q1 : 1<(qK K:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α:=K))
  have p1 : 1<(qK K:ℝ)^p.natDegree :=
    one_lt_pow₀ q1 pi.natDegree_pos.ne'
  unfold residueRecip
  exact ⟨by positivity,inv_lt_one_of_one_lt₀ p1⟩

omit [CharP K 2] in
private theorem g₁_bounds {p : K[X]} (hp : keep p=true) :
    0≤localDensity p ∧ localDensity p<1 := by
  have H : 1<residueUnitCount p := of_decide_eq_true hp
  have r : (1:ℝ)<residueUnitCount p := by exact_mod_cast H
  exact ⟨by unfold localDensity; positivity,inv_lt_one_of_one_lt₀ r⟩

private theorem after_subset {α : Type*} {P : List α} {p : α} (hp : p∈P) :
    ∀ q∈after p P, q∈P := by
  obtain ⟨H,E⟩ := after_exists hp
  intro q hq
  rw [E]
  exact List.mem_append_right H (List.mem_cons_of_mem _ hq)

theorem wt₀_nonneg {z : ℕ} {P : List K[X]} (W : IsAllWindow z P)
    {p : K[X]} (hp : p∈P) : 0≤wt₀ P p := by
  unfold wt₀
  exact mul_nonneg (g₀_bounds W hp).1
    (div_nonneg (euler_pos_of_lt_one _ (fun q hq=>
      (g₀_bounds W (after_subset hp q hq)).2)).le
      (euler_pos_of_lt_one _ (fun q hq=>(g₀_bounds W hq).2)).le)

theorem wt₀_le_shifted {z : ℕ} {P : List K[X]} (W : IsAllWindow z P)
    (sort : P.Pairwise (fun x y=>y.natDegree≤x.natDegree))
    {p : K[X]} (hp : p∈P) (high : 2≤p.natDegree) :
    wt₀ P p≤wt (P.filter keep) p := by
  obtain ⟨H,E⟩ := after_exists hp
  let L := after p P
  have E' : P=H++p::L := E
  have W' : IsAllWindow z (H++p::L) := E ▸ W
  have sort' : (H++p::L).Pairwise (fun x y=>y.natDegree≤x.natDegree) := E ▸ sort
  have P' : P.filter keep=H++p::L.filter keep :=
    (congrArg (List.filter keep) E').trans (prefix_preserved W' sort' high)
  have kp : keep p=true := (List.mem_filter.mp (high_child W sort hp high).1).2
  have A : ∀ q∈H++[p], residueRecip q≤localDensity q ∧ localDensity q<1 := by
    intro q hq
    have qP : q∈P := by
      rw [E']
      rcases List.mem_append.mp hq with hH|h1
      · exact List.mem_append_left _ hH
      · simp only [List.mem_singleton] at h1
        subst q
        simp
    have qPk : q∈P.filter keep := by
      rw [P']
      rcases List.mem_append.mp hq with hH|h1
      · exact List.mem_append_left _ hH
      · simp only [List.mem_singleton] at h1
        subst q
        simp
    have hk := (List.mem_filter.mp qPk).2
    obtain ⟨qm,qi,_⟩ := mem_allPlaces.mp (W.2 (List.mem_toFinset.mpr qP))
    exact ⟨density_le_on_retained qm qi hk,(g₁_bounds hk).2⟩
  unfold wt₀ wt
  rw [after_filter keep kp]
  change residueRecip p*(euler residueRecip L/euler residueRecip P) ≤
    localDensity p*(euler localDensity (L.filter keep)/euler localDensity (P.filter keep))
  rw [P']
  calc
    _ = residueRecip p*(euler residueRecip L/euler residueRecip (H++p::L)) := by
      rw [←E']
    _ ≤ _ := selected_weight_mono residueRecip localDensity H L (L.filter keep) p A
      (g₀_bounds W hp).1
      (fun q hq => (g₀_bounds W (after_subset hp q hq)).2)
      (fun q hq => (g₁_bounds (List.mem_filter.mp hq).2).2)

private theorem high_set {w z d : ℕ} (w2 : 2≤w) {P : List K[X]} (W : IsAllWindow z P) :
    P.toFinset.filter (fun p=>p.natDegree∈Icc w d) =
    (P.filter keep).toFinset.filter (fun p=>p.natDegree∈Icc w d) := by
  ext p
  simp only [mem_filter,List.mem_toFinset,List.mem_filter]
  constructor
  · rintro ⟨hp,hd⟩
    obtain ⟨m,i,_⟩ := mem_allPlaces.mp (W.2 (List.mem_toFinset.mpr hp))
    exact ⟨⟨hp,keep_high m i (w2.trans (mem_Icc.mp hd).1)⟩,hd⟩
  · rintro ⟨⟨hp,_⟩,hd⟩
    exact ⟨hp,hd⟩

private theorem lower_exp_le {w z : ℕ} (w2 : 2≤w) (R : ℝ) {P : List K[X]}
    (W : IsAllWindow z P) (sort : P.Pairwise (fun x y=>y.natDegree≤x.natDegree)) :
    highLowerExp₀ w z R P≤highLowerExp w z R (P.filter keep) := by
  unfold highLowerExp₀ highLowerExp
  rw [←high_set w2 W]
  apply sum_le_sum
  intro p hp
  have pP := (List.mem_toFinset.mp (mem_filter.mp hp).1)
  have h2 := w2.trans (mem_Icc.mp (mem_filter.mp hp).2).1
  exact mul_le_mul_of_nonneg_right (wt₀_le_shifted W sort pP h2) (Real.exp_pos _).le

private theorem lower_exp₀_nonneg {w z : ℕ} (R : ℝ) {P : List K[X]} (W : IsAllWindow z P) :
    0≤highLowerExp₀ w z R P := by
  unfold highLowerExp₀
  exact sum_nonneg (fun p hp => mul_nonneg
    (wt₀_nonneg W (List.mem_toFinset.mp (mem_filter.mp hp).1)) (Real.exp_pos _).le)

theorem pair_le_shifted {w z R : ℕ} (w2 : 2≤w) {P : List K[X]}
    (W : IsAllWindow z P) (sort : P.Pairwise (fun x y=>y.natDegree≤x.natDegree)) :
    highPair₀ w z R P≤highPair w z R (P.filter keep) := by
  unfold highPair₀ highPair
  rw [←high_set w2 W]
  apply sum_le_sum
  intro p hp
  have pP := (List.mem_toFinset.mp (mem_filter.mp hp).1)
  have h2 := w2.trans (mem_Icc.mp (mem_filter.mp hp).2).1
  obtain ⟨kpP,_,child,_⟩ := high_child W sort pP h2
  have kp := (List.mem_filter.mp kpP).2
  obtain ⟨H,E⟩ := after_exists pP
  have ESort : (H++p::after p P).Pairwise (fun x y=>y.natDegree≤x.natDegree) := E ▸ sort
  have S := (List.pairwise_cons.mp (List.pairwise_append.mp ESort).2.1).2
  have wp0 := wt₀_nonneg W pP
  have le := wt₀_le_shifted W sort pP h2
  rw [after_filter keep kp]
  exact mul_le_mul le (lower_exp_le w2 _ child S)
    (lower_exp₀_nonneg _ child) (wp0.trans le)

/-- Strict constant for the actual unshifted RI high/high contraction,
transferred with every selected label and its actual suffix preserved. -/
theorem true_pair_contract₀ :
    ∃ w : ℕ, 100000≤w ∧ ∀ z R : ℕ, w≤z → z≤R → ∀ P : List K[X],
      P.Nodup → P.Pairwise (fun x y=>y.natDegree≤x.natDegree) → IsAllWindow z P →
      Real.exp ((R:ℝ)/z)*highPair₀ w z R P < (993/1000:ℝ) := by
  obtain ⟨w,wbig,H⟩ := true_pair_contract (1:K[X]) one_ne_zero
  refine ⟨w,wbig,?_⟩
  intro z R wz zR P nd sort W
  have M := pair_le_shifted (R:=R) (by omega : 2≤w) W sort
  exact (mul_le_mul_of_nonneg_left M (Real.exp_pos _).le).trans_lt
    (H z R wz zR _ (nd.filter _) (sort.sublist List.filter_sublist) (filter_window W))

end
end SuperPolyChar2.Part55OrdinaryCalibrationPair
#print axioms SuperPolyChar2.Part55OrdinaryCalibrationPair.pair_le_shifted
#print axioms SuperPolyChar2.Part55OrdinaryCalibrationPair.true_pair_contract₀

