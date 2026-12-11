import SuperPolyChar2.Part55OrdinaryRIActualRecurrence
import SuperPolyChar2.Part55OrdinaryRIFailureTelescope
import SuperPolyChar2.Part55OrdinaryRIEulerUniform
import SuperPolyChar2.Part55OrdinaryRIActualSource

/-! # Actual Rosser failure source is an Euler ratio over a degree suffix -/
namespace SuperPolyChar2.Part55OrdinaryRIFailureActual
open Polynomial Finset Filter
open Part55OrdinaryRIActualRecurrence Part55OrdinaryRIActualSplit
open Part55OrdinaryRITransitions Part55OrdinaryRIHighContract
open Part55OrdinaryRILowSource Part55OrdinaryRosserMass Part55OrdinaryRINormalized
open Part55OrdinaryRIWindows Part55OrdinaryRIEulerUniform
open Part55SwitchSieveAssembly Part55SwitchProfile Part47e
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def cut (w R : ℕ) : ℕ := max w ((R+2)/3)

def force (w R : ℕ) (P : List K[X]) : ℝ :=
  ∑ p∈(highs w P).filter (fun p=>¬3*p.natDegree<R), wt P p

private theorem prefix_numerator {α : Type*} (g : α → ℝ) (H T : List α) :
    prefixSum (fun p Q=>g p*euler g Q) H T=euler g T-euler g (H++T) := by
  induction H with
  | nil => simp [prefixSum]
  | cons p H ih =>
    rw [prefixSum,ih]
    change g p*euler g (H++T)+(euler g T-euler g (H++T)) =
      euler g T-(1-g p)*euler g (H++T)
    ring

theorem exact_force (w R : ℕ) (P : List K[X])
    (nd : P.Nodup) (ord : P.Pairwise (fun p q=>q.natDegree≤p.natDegree))
    (g : ∀ p∈P, localDensity p<1) :
    force w R P = euler localDensity (lowSuffix (cut w R) P)/euler localDensity P-1 := by
  let H := highPrefix (cut w R) P
  let T := lowSuffix (cut w R) P
  have eq : H++T=P := prefix_append_suffix _ _
  have inds : (highs w P).filter (fun p=>¬3*p.natDegree<R) = H.toFinset := by
    ext p
    simp only [highs,mem_filter,List.mem_toFinset,H,high_mem ord,cut,max_le_iff]
    constructor
    · rintro ⟨⟨pP,wp⟩,rp⟩
      exact ⟨pP,wp,by omega⟩
    · rintro ⟨pP,wp,rp⟩
      exact ⟨⟨pP,wp⟩,by omega⟩
  have EP := euler_pos_of_lt_one localDensity g
  have E := prefix_toFinset H T (eq.symm ▸ nd) (fun p Q=>localDensity p*euler localDensity Q)
  rw [eq] at E
  unfold force
  rw [inds]
  calc
    _ = (∑ p ∈ H.toFinset, localDensity p*euler localDensity (after p P))/euler localDensity P := by
      rw [sum_div]
      apply sum_congr rfl
      intro p _
      unfold wt
      ring
    _ = _ := by
      calc
        _ = (prefixSum (fun p Q=>localDensity p*euler localDensity Q) H T)/euler localDensity P :=
          by
            apply congrArg (fun x : ℝ=>x/euler localDensity P)
            trans ∑ p ∈ @List.toFinset (K[X]) (fun x y=>Classical.propDecidable (x=y)) H,
              localDensity p*euler localDensity (after p P)
            · exact sum_congr (by ext q; simp only [List.mem_toFinset]) (fun _ _=>rfl)
            · exact E.symm
        _ = _ := by rw [prefix_numerator,eq,sub_div,div_self EP.ne']

private theorem member {h p : K[X]} {z : ℕ} :
    p ∈ sievePlaces z h ↔ p.Monic ∧ Irreducible p ∧ p.natDegree<z ∧
      ¬p∣h ∧ 1<residueUnitCount p := by
  rw [sievePlaces_filter,mem_filter,mem_allPlaces]
  tauto

theorem low_window {h : K[X]} {z d : ℕ} {P : List K[X]}
    (ord : P.Pairwise (fun p q=>q.natDegree≤p.natDegree)) (W : IsEulerWindow h z P) :
    IsEulerWindow h (min d z) (lowSuffix d P) := by
  constructor
  · intro p hp
    obtain ⟨m,i,v,u,k⟩ := member.mp hp
    have vz := v.trans_le (min_le_right d z)
    have pP := List.mem_toFinset.mp (W.1 (member.mpr ⟨m,i,vz,u,k⟩))
    exact List.mem_toFinset.mpr ((low_mem ord).mpr ⟨pP,v.trans_le (min_le_left d z)⟩)
  · intro p hp
    obtain ⟨pP,pd⟩ := (low_mem ord).mp (List.mem_toFinset.mp hp)
    obtain ⟨m,i,pz,u,k⟩ := member.mp (W.2 (List.mem_toFinset.mpr pP))
    exact member.mpr ⟨m,i,by omega,u,k⟩

theorem window_density_lt_one {h : K[X]} {z : ℕ} {P : List K[X]}
    (W : IsEulerWindow h z P) (p : K[X]) (hp : p∈P) : localDensity p<1 := by
  have q : (1:ℝ)<residueUnitCount p := by
    exact_mod_cast (member.mp (W.2 (List.mem_toFinset.mpr hp))).2.2.2.2
  exact inv_lt_one_of_one_lt₀ q


private theorem product_antitone (h : K[X]) {a b : ℕ} (ab : a≤b) :
    localSieveProduct b h ≤ localSieveProduct a h := by
  unfold localSieveProduct
  apply Finset.prod_le_prod_of_subset_of_le_one₀ (Part55OrdinaryRIActualSource.place_mono ab)
  · intro p hp
    have q : (1:ℝ)<residueUnitCount p := by exact_mod_cast (member.mp hp).2.2.2.2
    exact sub_nonneg.mpr (inv_lt_one_of_one_lt₀ q).le
  · intro p _ _
    unfold localDensity
    exact sub_le_self _ (by positivity)

/-- Both the high finite failure source and its exponential normalized value
are uniformly bounded on all valid integer states, with an exact zero region. -/
theorem force_weighted_bound (h : K[X]) (hn : h≠0) (w : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ z R : ℕ, 1≤z → z≤R → ∀ P : List K[X],
      P.Nodup → P.Pairwise (fun p q=>q.natDegree≤p.natDegree) → IsEulerWindow h z P →
      Real.exp ((R:ℝ)/z)*force w R P ≤ C := by
  obtain ⟨N,W⟩ := suffix_scaled_uniform h hn 1 (by norm_num)
  let B := localSieveProduct (3*N+1) h
  have bp : 0<B := Part55OrdinaryRIActualSource.Vpos h _
  refine ⟨Real.exp 3 * (6+B⁻¹),by positivity,?_⟩
  intro z R z1 zr P nd ord win
  have zg : (0:ℝ)<z := by exact_mod_cast (show 0<z by omega)
  have E := euler_pos_of_lt_one localDensity (window_density_lt_one win)
  by_cases rr : 3*z<R
  · have eq : (highs w P).filter (fun p:K[X]=>¬3*p.natDegree<R)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have a := (mem_filter.mp hp).2
      have pP := List.mem_toFinset.mp (mem_filter.mp (mem_filter.mp hp).1).1
      have pd := (member.mp (win.2 (List.mem_toFinset.mpr pP))).2.2.1
      exact a (by omega)
    unfold force
    rw [eq,sum_empty,mul_zero]
    positivity
  · let d := min (cut w R) z
    let Q := lowSuffix (cut w R) P
    have dw : IsEulerWindow h d Q := low_window ord win
    have qn : Q.Nodup := nd.sublist (List.dropWhile_sublist _)
    have za : (R:ℝ)/z≤3 := (div_le_iff₀ zg).mpr (by exact_mod_cast (le_of_not_gt rr))
    have E3 : Real.exp ((R:ℝ)/z) ≤ Real.exp 3 := Real.exp_le_exp.mpr za
    have bound : force w R P≤6+B⁻¹ := by
      rw [exact_force w R P nd ord (window_density_lt_one win)]
      change euler localDensity Q/euler localDensity P-1≤6+B⁻¹
      by_cases zN : 3*N≤z
      · have td : z≤3*d := by unfold d cut; omega
        have dn : N≤d := by omega
        have X := (W d z dn (min_le_right ..) nd qn win dw).1
        have Dz : (z:ℝ)≤3*(d:ℝ) := by exact_mod_cast td
        have dP : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
        have t : euler localDensity Q ≤ 6*euler localDensity P := by
          apply (le_of_mul_le_mul_left ?_ dP)
          calc
            (d:ℝ)*euler localDensity Q ≤ (1+1)*((z:ℝ)*euler localDensity P) := X
            _ ≤ 2*((3*(d:ℝ))*euler localDensity P) := by gcongr; norm_num
            _ = _ := by ring
        have T : euler localDensity Q/euler localDensity P≤6 := (div_le_iff₀ E).mpr t
        linarith only [T, inv_nonneg.mpr bp.le]
      · have Qt := Part55OrdinaryRIActualSource.prod_unit_bound Q (fun p=>1-localDensity p) (fun p hp=> by
          exact ⟨sub_nonneg.mpr (window_density_lt_one dw p hp).le,sub_le_self _ (by unfold localDensity; positivity)⟩)
        have Bp : B≤euler localDensity P := (product_antitone h (by omega)).trans
          (euler_bounds h nd win).1
        have T : euler localDensity Q/euler localDensity P ≤ B⁻¹ :=
          ((div_le_div_of_nonneg_right Qt.2 E.le).trans (one_div_le_one_div_of_le bp Bp)).trans_eq (one_div B)
        linarith only [T]
    exact (mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right E3 (by positivity))

end
end SuperPolyChar2.Part55OrdinaryRIFailureActual

#print axioms SuperPolyChar2.Part55OrdinaryRIFailureActual.exact_force
#print axioms SuperPolyChar2.Part55OrdinaryRIFailureActual.low_window

#print axioms SuperPolyChar2.Part55OrdinaryRIFailureActual.force_weighted_bound
