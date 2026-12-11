import SuperPolyChar2.Part55OrdinaryRIEulerUniform
import SuperPolyChar2.Part55OrdinaryRITransitions
import SuperPolyChar2.Part55OrdinaryDegreeMeasure

/-! # Two-sided asymptotic envelope for complete interior degree cohorts -/
namespace SuperPolyChar2.Part55OrdinaryRICompleteCohort

open Filter Finset Polynomial Part47e Part48e Char2Chowla.Part27a1
open Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open Part55SwitchProfile Part55SwitchSieveAssembly
open Part55OrdinaryRIWindows Part55OrdinaryRIEulerUniform Part55OrdinaryDegreeMeasure
open Part55OrdinaryRITransitions Part55OrdinaryRosserMass
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

theorem complete_cohort (h : K[X]) (hn : h≠0) {d z : ℕ} (hd : h.natDegree<d) (d2 : 2≤d)
    (dz : d<z) {P : List K[X]} (win : IsEulerWindow h z P) :
    P.toFinset.filter (fun p=>p.natDegree=d) = monicIrredFinsetK K d := by
  ext p
  rw [mem_filter,mem_monicIrredFinsetK_iff]
  constructor
  · rintro ⟨hp,e⟩
    have Q := win.2 hp
    rw [sievePlaces_filter] at Q
    obtain ⟨m,i,_⟩ := mem_allPlaces.mp (mem_filter.mp Q).1
    exact ⟨m,i,e⟩
  · rintro ⟨pm,pi,e⟩
    refine ⟨win.1 ?_,e⟩
    rw [sievePlaces_filter]
    refine mem_filter.mpr ⟨mem_allPlaces.mpr ⟨pm,pi,e ▸ dz⟩,fun v=>?_ ,?_⟩
    · exact hd.not_ge (e ▸ natDegree_le_of_dvd v hn)
    · have U := totient_prime_power pm pi (by decide : 0 < (1:ℕ))
      simp only [pow_one,one_mul,Nat.sub_self,pow_zero,e] at U
      rw [U]
      have q2 : 2≤qK K := Fintype.one_lt_card
      have L := Nat.pow_le_pow_left q2 d
      have M : 4≤2^d := by
        have Z := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) d2
        norm_num at Z
        exact Z
      omega

private theorem euler_pos_window (h : K[X]) {z : ℕ} {P : List K[X]}
    (win : IsEulerWindow h z P) : 0<euler localDensity P := by
  apply Part55OrdinaryRINormalized.euler_pos_of_lt_one
  intro p hp
  have a := win.2 (List.mem_toFinset.mpr hp)
  unfold sievePlaces at a
  have c : (1:ℝ)<residueUnitCount p := by exact_mod_cast (mem_filter.mp a).2.2.2
  exact inv_lt_one_of_one_lt₀ c

/-- For any complete interior degree cohort, asymptotic equality of the
actual total first-choice transition to z/d² is uniform over ALL legal
suffixes, their actual distinct labels and tie orders. -/
theorem complete_cohort_ratio (h : K[X]) (hn : h≠0) (ε : ℝ) (ep : 0<ε) :
    ∃ w : ℕ, ∀ d z : ℕ, w≤d → d<z → ∀ P : List K[X], P.Nodup →
      P.Pairwise (fun x y => y.natDegree≤x.natDegree) → IsEulerWindow h z P →
      ((z:ℝ)/(d:ℝ)^2)/(1+ε)^2 ≤ degreeCoefficient P d (fun _=>True) ∧
      degreeCoefficient P d (fun _=>True) ≤ (1+ε)^2*((z:ℝ)+1)/(d:ℝ)^2 := by
  obtain ⟨a,A⟩ := suffix_scaled_uniform h hn ε ep
  obtain ⟨b,B⟩ := high_cohort_coefficient h hn ep
  have lim := (scaled_mass_tends (K:=K)).eventually_const_le
    (show 1/(1+ε)<(1:ℝ) by
      rw [div_lt_iff₀ (by positivity)]
      linarith)
  obtain ⟨c,C⟩ := eventually_atTop.mp lim
  refine ⟨max (max a b) (max c (max 2 (h.natDegree+1))),?_⟩
  intro d z late dz P nd sort win
  have ad : a≤d := (le_max_left _ _).trans ((le_max_left _ _).trans late)
  have bd : b≤d := (le_max_right _ _).trans ((le_max_left _ _).trans late)
  have cd : c≤d := (le_max_left _ _).trans ((le_max_right _ _).trans late)
  have late2 := (le_max_right _ _).trans ((le_max_right _ _).trans late)
  have d2 : 2≤d := (le_max_left _ _).trans late2
  have dh : h.natDegree<d := (le_max_right _ _).trans late2
  have dp : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have zp : (0:ℝ)<z := by exact_mod_cast (show 0<z by omega)
  have ep1 : 0<1+ε := by positivity
  let S := P.toFinset.filter (fun p => p.natDegree=d ∧ True)
  have shape (p : K[X]) (hp : p∈S) :
      p.natDegree=d ∧ ∃ H, P=H++p::after p P :=
    ⟨(mem_filter.mp hp).2.1,after_exists (List.mem_toFinset.mp (mem_filter.mp hp).1)⟩
  have W : (∑ p∈S,localDensity p) = densityMass K d := by
    dsimp [S,densityMass]
    simp only [and_true]
    rw [complete_cohort h hn dh d2 dz win]
  have ew : 0<euler localDensity P := euler_pos_window h win
  let f : ℝ := (z:ℝ)/(d:ℝ)/(1+ε)
  have localB (p : K[X]) (hp : p∈S) : f≤euler localDensity (after p P)/euler localDensity P := by
    obtain ⟨deg,H,eq⟩ := shape p hp
    have window := (tail_window (eq ▸ win) (eq ▸ sort)).2
    rw [deg] at window
    have nd' := (List.nodup_cons.mp (List.nodup_append.mp (eq ▸ nd)).2.1).2
    have H := (A d z ad dz.le nd nd' win window).2
    dsimp [f]
    apply (le_div_iff₀ ew).mpr
    rw [div_div,div_mul_eq_mul_div]
    apply (div_le_iff₀ (mul_pos dp ep1)).mpr
    exact H.trans_eq (by ring)
  constructor
  · calc _ = (1/(1+ε)/(d:ℝ))*f := by dsimp [f]; field_simp
         _ ≤ densityMass K d*f := by
           apply mul_le_mul_of_nonneg_right _ (by dsimp [f]; positivity)
           apply (div_le_iff₀ dp).mpr
           rw [mul_comm]
           exact C d cd
         _ = (∑ p ∈ S,localDensity p)*f := by rw [W]
         _ = ∑ p∈S,localDensity p*f := by rw [sum_mul]
         _ ≤ _ := by
           simpa only [degreeCoefficient,S,and_true] using
             (sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (localB p hp) (by unfold localDensity; positivity)))
  · simpa only [degreeCoefficient,S,and_true] using B d z bd dz.le P S (fun p=>after p P) nd sort win shape

end SuperPolyChar2.Part55OrdinaryRICompleteCohort

#print axioms SuperPolyChar2.Part55OrdinaryRICompleteCohort.complete_cohort
#print axioms SuperPolyChar2.Part55OrdinaryRICompleteCohort.complete_cohort_ratio
