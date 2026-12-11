import SuperPolyChar2.Part54CRIUpperMass

/-! The established .098/.5207 ordinary cutoffs also satisfy the generic absolute mass bound. -/
namespace SuperPolyChar2.Part54CRIActualMass

open Filter Polynomial Finset Set Part55ChenThreshold Part54CRIUpperMass
open Part55OrdinaryActualTables Part55SwitchProfile Part55SwitchSieveAssembly Part47e
open Part55OrdinaryRIActualRecurrence Part55OrdinaryClassicalProfiles
open Part55OrdinaryDegreeMeasure Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Topology Classical
set_option maxHeartbeats 1800000
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem actual_mass_bound (h : K[X]) (hh : h ≠ 0) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ n in atTop, ∀ b : Bool,
      |mass h (zDegree n) (ordinaryLevelDegree n) b| ≤ C/n := by
  have zn : Tendsto (fun n : ℕ => (zDegree n : ℝ)/n) atTop (𝓝 (98/1000)) :=
    Part55SwitchDegreeLimit.nat_floor_ratio 98 1000 (by decide)
  have rn : Tendsto (fun n : ℕ => (ordinaryLevelDegree n : ℝ)/n) atTop (𝓝 (5207/10000)) :=
    Part55SwitchDegreeLimit.nat_floor_ratio 5207 10000 (by decide)
  let s : ℝ := (5207/10000)/(98/1000)
  have rz : Tendsto (fun n : ℕ => (ordinaryLevelDegree n : ℝ)/zDegree n) atTop (𝓝 s) := by
    apply (rn.div zn (by norm_num : (98/1000:ℝ) ≠ 0)).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have nn : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    exact div_div_div_cancel_right₀ nn _ _
  apply mass_bound h hh ordinaryLevelDegree zDegree (98/1000) s (by norm_num) (by norm_num [s])
    Part55ActualSwitched.ordinary_tends _ zn rz
  filter_upwards [eventually_ge_atTop (100:ℕ)] with n hn
  unfold ordinaryLevelDegree zDegree
  omega


private theorem up_nonneg (h : K[X]) (z R : ℕ) : 0 ≤ upEval R (places z h) := by
  refine (Part55OrdinaryRINormalized.normalized_pos natDegree localDensity R 0
    (places z h) ?_).2
  intro p hp
  have P := places_mem.mp hp
  rw [sievePlaces_filter] at P
  have H : (1:ℝ)<residueUnitCount p := by exact_mod_cast (Finset.mem_filter.mp P).2.2
  unfold localDensity
  exact ⟨by positivity,inv_lt_one_of_one_lt₀ H⟩

private theorem normalizedF_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ x∈Icc (1:ℝ) 5, normalizedF x ≤ C := by
  obtain ⟨c,hc⟩ := (isCompact_Icc.bddAbove_image Part55ChenRemainingIntegrals.normalizedF_cont_on :
    BddAbove (normalizedF '' Icc (1:ℝ) 5))
  exact ⟨max 0 c,le_max_left _ _,fun x hx =>
    (hc (mem_image_of_mem normalizedF hx)).trans (le_max_right _ _)⟩

/-- Uniform absolute bound for every actual upper marked row. -/
theorem actual_marked_mass_bound (h : K[X]) (hh : h ≠ 0) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ n in atTop, ∀ p∈band (K:=K) n,
      |mass h (zDegree n) (ordinaryLevelDegree n-p.natDegree) true| ≤ C/n := by
  obtain ⟨C,C0,H⟩ := actual_mass_bound h hh
  obtain ⟨F,F0,FB⟩ := normalizedF_bound
  let A := Real.exp Real.eulerMascheroniConstant*F+1
  have A0 : 0≤A := by dsimp [A]; positivity
  refine ⟨C*A,mul_nonneg C0 A0,?_⟩
  have E := Part55OrdinaryMainAssembly.uniform_upper h
    (Part55OrdinaryRIProfile.profile_limits h hh) (ε:=1) (by norm_num)
  filter_upwards [H,E,Part55OrdinaryMarkedIntegral.actual_fit] with n Cn En fn p hp
  let z := zDegree n
  let R := ordinaryLevelDegree n
  have zn : 0≤localSieveProduct z h := localSieveProduct_nonneg _ _
  have Vs : localSieveProduct z h ≤ C/(n:ℝ) := by
    have t := Cn true
    change |mass h z R true| ≤ _ at t
    rw [mass_factor] at t
    change |localSieveProduct z h * (1+upEval R (places z h))| ≤ _ at t
    rw [abs_of_nonneg (mul_nonneg zn (by linarith [up_nonneg h z R]))] at t
    exact (le_mul_of_one_le_right zn (by linarith [up_nonneg h z R])).trans t
  obtain ⟨_,_,pL,pU⟩ := band_mem.mp hp
  have L : (9/100:ℝ) ≤ (p.natDegree:ℝ)/n :=
    fn.2.1.trans (div_le_div_of_nonneg_right (by exact_mod_cast pL) (by positivity))
  have U : (p.natDegree:ℝ)/n ≤ 2/5 :=
    (div_le_div_of_nonneg_right (by exact_mod_cast pU.le) (by positivity)).trans fn.2.2
  have arg : (level-(p.natDegree:ℝ)/n)/z0 ∈ Icc (1:ℝ) 5 := by
    constructor <;> norm_num [level,z0] <;> linarith
  have B := En p hp
  change upEval (R-p.natDegree) (places z h) -
      (Real.exp Real.eulerMascheroniConstant*normalizedF ((level-(p.natDegree:ℝ)/n)/z0)-1) ≤ 1 at B
  have b : 1+upEval (R-p.natDegree) (places z h) ≤ A := by
    dsimp [A]
    linarith [mul_le_mul_of_nonneg_left (FB _ arg) (Real.exp_pos Real.eulerMascheroniConstant).le]
  rw [mass_factor]
  change |localSieveProduct z h * (1+upEval (R-p.natDegree) (places z h))| ≤ _
  have up0 : 0 ≤ 1+upEval (R-p.natDegree) (places z h) := by
    linarith [up_nonneg h z (R-p.natDegree)]
  rw [abs_of_nonneg (mul_nonneg zn up0)]
  calc
    _ ≤ (C/(n:ℝ))*A :=
      mul_le_mul Vs b up0 (by positivity)
    _ = C*A/n := by ring

/-- The actual prime band has bounded total reciprocal reduced-class mass. -/
theorem actual_marked_recip_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ n in atTop,
      (∑ p∈band (K:=K) n, (residueUnitCount p:ℝ)⁻¹) ≤ C := by
  classical
  have lim := (scaled_mass_tends (K:=K)).eventually_lt_const (show (1:ℝ)<2 by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp lim
  have zv := Part55ActualSwitched.ordinary_tends.eventually (eventually_ge_atTop N)
  refine ⟨200,by norm_num,?_⟩
  filter_upwards [zv,eventually_ge_atTop (1000:ℕ)] with n hz hn
  let I := Finset.Ico (zDegree n) (yDegree n)
  have memI : ∀ p∈band (K:=K) n, p.natDegree∈I := by
    intro p hp
    exact Finset.mem_Ico.mpr (band_mem.mp hp).2.2
  change (∑ p∈band (K:=K) n, localDensity p) ≤ 200
  rw [←sum_fiberwise_of_maps_to memI (fun p : K[X] => localDensity p)]
  have eq (d : ℕ) (hd : d ∈ I) :
      (band (K:=K) n).filter (fun p=>p.natDegree=d) = monicIrredFinsetK K d := by
    ext p
    rw [Finset.mem_filter,band_mem,mem_monicIrredFinsetK_iff]
    constructor
    · rintro ⟨⟨hm,hi,_⟩,e⟩
      exact ⟨hm,hi,e⟩
    · rintro ⟨hm,hi,e⟩
      exact ⟨⟨hm,hi,by rw [e]; exact (Finset.mem_Ico.mp hd).1,
        by rw [e]; exact (Finset.mem_Ico.mp hd).2⟩,e⟩
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  calc
    _ ≤ ∑ d∈I, 200/(n:ℝ) := by
      apply sum_le_sum
      intro d hd
      rw [eq d hd]
      change densityMass K d ≤ _
      have dl := (Finset.mem_Ico.mp hd).1
      have dz : n≤100*d := by unfold zDegree at dl; omega
      have dp : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
      have Q := hN d (hz.trans dl)
      have B : densityMass K d ≤ 2/(d:ℝ) :=
        (le_div_iff₀ dp).mpr (by simpa only [mul_comm] using Q.le)
      refine B.trans ((div_le_div_iff₀ dp np).mpr ?_)
      have E : (n:ℝ)≤100*(d:ℝ) := by exact_mod_cast dz
      linarith
    _ ≤ 200 := by
      rw [sum_const,nsmul_eq_mul]
      have A : (I.card:ℝ)≤n := by
        exact_mod_cast (show I.card≤n by dsimp [I]; rw [Nat.card_Ico]; unfold yDegree; omega)
      exact (mul_le_mul_of_nonneg_right A (by positivity)).trans_eq (by field_simp)

end SuperPolyChar2.Part54CRIActualMass

#print axioms SuperPolyChar2.Part54CRIActualMass.actual_mass_bound

#print axioms SuperPolyChar2.Part54CRIActualMass.actual_marked_mass_bound
#print axioms SuperPolyChar2.Part54CRIActualMass.actual_marked_recip_bound
