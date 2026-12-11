import SuperPolyChar2.Part55OrdinaryEndpoint
import SuperPolyChar2.Part55OrdinaryRIActualRecurrence
import SuperPolyChar2.Part55OrdinaryRIClassicalTail
import SuperPolyChar2.Part55OrdinaryRICompactChild

/-! # Specialization of general ordinary Rosser profiles to the actual .5207 rows -/
namespace SuperPolyChar2.Part55OrdinaryMainAssembly
open Filter Finset Polynomial Set
open Part55ChenThreshold Part55OrdinaryEndpoint Part55OrdinaryActualTables
open Part55OrdinaryRIActualRecurrence Part55OrdinaryRIClassicalTail
open Part55OrdinaryClassicalProfiles Part55OrdinaryRICompactChild
open Part55OrdinaryMarkedIntegral Part55OrdinaryMesh Part55ActualSwitched
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Generic sequential upper and lower convergence, restricted to a complete
starting list; partial suffixes remain inside the proof of these limits. -/
def ProfileLimits (h : K[X]) : Prop :=
  (∀ (R Z : ℕ → ℕ) (s : ℝ), 1 ≤ s → Tendsto Z atTop atTop →
    (∀ᶠ n in atTop, 1≤Z n ∧ Z n≤R n) →
    Tendsto (fun n => (R n:ℝ)/Z n) atTop (𝓝 s) →
    Tendsto (fun n => upEval (R n) (places (Z n) h)) atTop (𝓝 (U s))) ∧
  (∀ (R Z : ℕ → ℕ) (s : ℝ), 2 ≤ s → Tendsto Z atTop atTop →
    (∀ᶠ n in atTop, 1≤Z n ∧ 2*Z n≤R n) →
    Tendsto (fun n => (R n:ℝ)/Z n) atTop (𝓝 s) →
    Tendsto (fun n => lowEval (R n) (places (Z n) h)) atTop (𝓝 (V s)))

private theorem d_ratio :
    Tendsto (fun n : ℕ => (ordinaryLevelDegree n:ℝ)/n) atTop (𝓝 level) := by
  exact Part55SwitchDegreeLimit.nat_floor_ratio 5207 10000 (by decide)

private theorem lower_domain (n : ℕ) (hn : 100≤n) :
    1 ≤ zDegree n ∧ 2*zDegree n ≤ ordinaryLevelDegree n := by
  unfold ordinaryLevelDegree zDegree
  omega

private theorem row_domain {n : ℕ} (hn : 100≤n) {p : K[X]} (hp : p∈band n) :
    1≤ zDegree n ∧ zDegree n ≤ ordinaryLevelDegree n-p.natDegree ∧
    p.natDegree≤ordinaryLevelDegree n := by
  have pu := (band_mem.mp hp).2.2.2
  unfold ordinaryLevelDegree zDegree yDegree at *
  omega

private def marker (n : ℕ) (p : K[X]) : ℝ := (p.natDegree:ℝ)/n

private def markedArg (t : ℝ) : ℝ := (level-t)/z0

private def Kmark := Icc (9/100:ℝ) (2/5)

private theorem arg_range {t : ℝ} (ht : t∈Kmark) : markedArg t∈Icc (1:ℝ) 5 := by
  obtain ⟨h1,h2⟩ := ht
  unfold markedArg
  constructor
  · norm_num [level,z0]
    linarith
  · norm_num [level,z0]
    linarith

private theorem profileF_cont : ContinuousOn normalizedF (Icc (1:ℝ) 5) := by
  have S : Icc (1:ℝ) 5 ⊆ Ici 1 := fun _ hx=>mem_Ici.mpr hx.1
  exact (upper_continuous.mono S).congr (fun _ hx=>(upper_eq_normalizedF hx.1 hx.2).symm)

private theorem markedArg_cont : Continuous markedArg := by
  unfold markedArg
  fun_prop

private def markedSet (n : ℕ) : Set K[X] :=
  {p | 100≤n ∧ p∈band n ∧ marker n p∈Kmark}

private theorem eventually_markedSet :
    ∀ᶠ n in atTop, ∀ p∈band (K:=K) n, p∈markedSet n := by
  filter_upwards [actual_fit,eventually_ge_atTop (100:ℕ)] with n fit hn p hp
  have N : (0:ℝ)≤n := by positivity
  obtain ⟨_,_,lo,hi⟩ := band_mem.mp hp
  refine ⟨hn,hp,?_⟩
  constructor
  · exact fit.2.1.trans (div_le_div_of_nonneg_right (by exact_mod_cast lo) N)
  · exact (div_le_div_of_nonneg_right (by exact_mod_cast hi.le) N).trans fit.2.2

/-- Compactness on the actual moving mark (degree divided by n) permits
the comparison with the continuum profile evaluated at the exact mark. -/
theorem uniform_upper (h : K[X]) (H : ProfileLimits h) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ n in atTop, ∀ p∈band (K:=K) n,
      upEval (ordinaryLevelDegree n-p.natDegree) (places (zDegree n) h) -
        (Real.exp Real.eulerMascheroniConstant*normalizedF (markedArg (marker n p))-1) ≤ ε := by
  have comp : IsCompact Kmark := isCompact_Icc
  let err := fun n (p : K[X]) =>
    upEval (ordinaryLevelDegree n-p.natDegree) (places (zDegree n) h) -
      (Real.exp Real.eulerMascheroniConstant*normalizedF (markedArg (marker n p))-1)
  have F := uniform_children markedSet marker err comp (fun n p hp=>hp.2.2) ?_ ε ep
  · filter_upwards [F,eventually_markedSet (K:=K)] with n f all p hp
    exact f p (all p hp)
  · intro n p t nn pp ht seq
    let R k := ordinaryLevelDegree (n k)-(p k).natDegree
    let Z k := zDegree (n k)
    have dom k := row_domain (pp k).1 (pp k).2.1
    have Zgrow := ordinary_tends.comp nn
    have ev : ∀ᶠ k in atTop, 1≤Z k ∧ Z k≤R k :=
      Eventually.of_forall fun k=>⟨(dom k).1,(dom k).2.1⟩
    have num : Tendsto (fun k => (R k:ℝ)/n k) atTop (𝓝 (level-t)) := by
      exact ((d_ratio.comp nn).sub seq).congr
        (fun k => by dsimp [Function.comp_def,R,marker]; rw [Nat.cast_sub (dom k).2.2,sub_div])
    have den : Tendsto (fun k => (Z k:ℝ)/n k) atTop (𝓝 z0) := actual_limits.1.comp nn
    have ra : Tendsto (fun k => (R k:ℝ)/Z k) atTop (𝓝 (markedArg t)) := by
      apply (num.div den (by norm_num [z0])).congr'
      filter_upwards [nn.eventually (eventually_gt_atTop (0:ℕ))] with k kn
      have kz : (n k:ℝ)≠0 := by exact_mod_cast kn.ne'
      exact div_div_div_cancel_right₀ kz _ _
    have v := H.1 R Z (markedArg t) (arg_range ht).1 Zgrow ev ra
    have ff : Tendsto (fun k=>normalizedF (markedArg (marker (n k) (p k))))
        atTop (𝓝 (normalizedF (markedArg t))) := by
      have q := markedArg_cont.continuousAt.tendsto.comp seq
      exact (profileF_cont _ (arg_range ht)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨q,Eventually.of_forall fun k=>arg_range (pp k).2.2⟩)
    change Tendsto (fun k=>upEval (R k) (places (Z k) h) -
        (Real.exp Real.eulerMascheroniConstant*normalizedF (markedArg (marker (n k) (p k)))-1))
      atTop (𝓝 0)
    have J := v.sub ((ff.const_mul (Real.exp Real.eulerMascheroniConstant)).sub_const 1)
    simpa only [U,upper_eq_normalizedF (arg_range ht).1 (arg_range ht).2,sub_self] using J


private theorem euler_pos (h : K[X]) (z : ℕ) :
    0 < Part55SwitchProfile.localSieveProduct z h := by
  unfold Part55SwitchProfile.localSieveProduct
  apply Finset.prod_pos
  intro p hp
  rw [Part55SwitchProfile.sievePlaces_filter] at hp
  have O : (1:ℝ)<Part47e.residueUnitCount p := by
    exact_mod_cast (Finset.mem_filter.mp hp).2.2
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ O)

private theorem mass_low (h : K[X]) (z R : ℕ) :
    Part55OrdinaryRosserMass.localMass natDegree Part55SwitchSieveAssembly.localDensity
      R 0 false (places z h) =
      Part55SwitchProfile.localSieveProduct z h * (1-lowEval R (places z h)) := by
  unfold lowEval Part55OrdinaryRINormalized.lower Part55OrdinaryRosserMass.defect
  rw [Part55OrdinaryActualModel.euler_identity]
  field_simp [(euler_pos h z).ne']
  ring

private theorem mass_up (h : K[X]) (z R : ℕ) :
    Part55OrdinaryRosserMass.localMass natDegree Part55SwitchSieveAssembly.localDensity
      R 0 true (places z h) =
      Part55SwitchProfile.localSieveProduct z h * (1+upEval R (places z h)) := by
  unfold upEval Part55OrdinaryRINormalized.upper Part55OrdinaryRosserMass.defect
  rw [Part55OrdinaryActualModel.euler_identity]
  field_simp [(euler_pos h z).ne']
  ring

/-- All arithmetic, bracket, and integration glue for the actual .5207 main
term. Only the general limits for the two RI profiles enter this step. -/
theorem actualMainMass_of_profileLimits (h : K[X]) (H : ProfileLimits h) : ActualMainMass h := by
  let c := Real.exp Real.eulerMascheroniConstant
  have cp : 0<c := Real.exp_pos _
  let ε := c*(tolerance/20)
  have ep : 0<ε := mul_pos cp (by norm_num [tolerance])
  have ra : Tendsto (fun n : ℕ => (ordinaryLevelDegree n:ℝ)/zDegree n)
      atTop (𝓝 (level/z0)) := by
    apply (d_ratio.div actual_limits.1 (by norm_num [z0])).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hp
    exact div_div_div_cancel_right₀ (by exact_mod_cast hp.ne' : (n:ℝ)≠0) _ _
  have L := H.2 ordinaryLevelDegree zDegree (level/z0) (by norm_num [level,z0])
    ordinary_tends ((eventually_ge_atTop (100:ℕ)).mono lower_domain) ra
  have LE := L.eventually_le_const (show V (level/z0)<V (level/z0)+ε by linarith)
  have UE := uniform_upper h H ep
  unfold ActualMainMass
  filter_upwards [LE,UE] with n low ups
  constructor
  · change actualNorm h n*(normalizedf (level/z0)-tolerance/20) ≤
      Part55OrdinaryProfile.localMass (Part55OrdinaryRosserTable.support (places (zDegree n) h)
        (ordinaryLevelDegree n) false) (Part55OrdinaryRosserTable.coefficient (places (zDegree n) h)
        (ordinaryLevelDegree n) false)
    rw [Part55OrdinaryActualModel.model_identity,mass_low]
    unfold actualNorm
    have e : V (level/z0) = 1-c*normalizedf (level/z0) := by
      unfold V
      rw [lower_eq_normalizedf (by norm_num [level,z0]) (by norm_num [level,z0])]
    rw [e] at low
    calc
      _ = Part55SwitchProfile.localSieveProduct (zDegree n) h *
          (c*normalizedf (level/z0)-ε) := by dsimp [ε,c]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [low])
        (euler_pos h (zDegree n)).le
  · intro p hp
    have up := ups p hp
    change Part55OrdinaryProfile.localMass
      (Part55OrdinaryRosserTable.support (places (zDegree n) h) (ordinaryLevelDegree n-p.natDegree) true)
      (Part55OrdinaryRosserTable.coefficient (places (zDegree n) h)
        (ordinaryLevelDegree n-p.natDegree) true) ≤
      actualNorm h n*(normalizedF (markedArg (marker n p))+tolerance/20)
    rw [Part55OrdinaryActualModel.model_identity,mass_up]
    unfold actualNorm
    calc
      _ ≤ Part55SwitchProfile.localSieveProduct (zDegree n) h *
          (c*normalizedF (markedArg (marker n p))+ε) :=
        mul_le_mul_of_nonneg_left (by linarith only [up]) (euler_pos h (zDegree n)).le
      _ = _ := by dsimp [ε,c]; ring


end
end SuperPolyChar2.Part55OrdinaryMainAssembly

#print axioms SuperPolyChar2.Part55OrdinaryMainAssembly.uniform_upper

#print axioms SuperPolyChar2.Part55OrdinaryMainAssembly.actualMainMass_of_profileLimits
