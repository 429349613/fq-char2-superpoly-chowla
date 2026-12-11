import SuperPolyChar2.Part55OrdinaryRITransitions

/-! # Apply the strict lattice contraction to the actual RI high/high walk -/
namespace SuperPolyChar2.Part55OrdinaryRIHighContract

open Finset Polynomial
open Part55OrdinaryRITransitions Part55OrdinaryRIWindows Part55OrdinaryRosserMass
open Part55OrdinaryRIDiscrete Part55OrdinaryRIDiscretePair Part55OrdinaryRIGrid
open Part55SwitchSieveAssembly
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

noncomputable def wt (P : List K[X]) (p : K[X]) : ℝ :=
  localDensity p*(euler localDensity (after p P)/euler localDensity P)

private theorem wt_nonneg (P : List K[X]) (p : K[X])
    (hg : ∀ q ∈ P, localDensity q ≤ 1) : 0≤wt P p := by
  have ev (L : List K[X]) (h : ∀ q ∈ L, localDensity q ≤ 1) : 0≤euler localDensity L := by
    unfold euler
    apply List.prod_nonneg
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact sub_nonneg.mpr (h q hq)
  have ht : ∀ q ∈ after p P, localDensity q≤1 := by
    intro q hq
    apply hg q
    induction P with
    | nil => simp [after] at hq
    | cons r U ih =>
      by_cases eq : p=r
      · exact List.mem_cons_of_mem _ (by simpa only [after,eq,↓reduceIte] using hq)
      · exact List.mem_cons_of_mem _ (ih (fun v hv=>hg v (List.mem_cons_of_mem _ hv))
          (by simpa only [after,eq,↓reduceIte] using hq))
  exact mul_nonneg (by unfold localDensity; positivity) (div_nonneg (ev _ ht) (ev _ hg))

private theorem place_nonneg_euler (h : K[X]) {z : ℕ} {P : List K[X]}
    (win : IsEulerWindow h z P) : ∀ q ∈ P, localDensity q≤1 := by
  intro p hp
  have v := win.2 (List.mem_toFinset.mpr hp)
  unfold sievePlaces at v
  have u : (1:ℝ) < Part47e.residueUnitCount p := by exact_mod_cast (mem_filter.mp v).2.2.2
  exact (inv_lt_one_of_one_lt₀ u).le

/-- Regroup actual labelled choices, keeping the actual suffix weight for
each label; any positive degree envelope can then be inserted. -/
theorem group_envelope {h : K[X]} {w z m : ℕ} (_wm : w ≤ m) (_mz : m ≤ z)
    {α : ℝ} (P : List K[X]) (win : IsEulerWindow h z P)
    (coh : ∀ d, w≤d → d ≤ m → ∀ pick : K[X]→Prop,
      degreeCoefficient P d pick ≤ α*(z:ℝ)/(d:ℝ)^2)
    (pick : K[X]→Prop) (F : K[X]→ℝ) (G : ℕ→ℝ)
    (dom : ∀ p ∈ P, pick p → w≤p.natDegree → p.natDegree ≤ m → F p≤G p.natDegree)
    (G0 : ∀ d, w≤d → d ≤ m → 0≤G d) :
    (∑ p ∈ P.toFinset.filter (fun p => p.natDegree∈Icc w m ∧ pick p), wt P p*F p) ≤
      ∑ d ∈ Icc w m, (α*(z:ℝ)/(d:ℝ)^2)*G d := by
  let S := P.toFinset.filter (fun p => p.natDegree∈Icc w m ∧ pick p)
  have maps : ∀ p ∈ S, p.natDegree∈Icc w m := fun p hp=>(mem_filter.mp hp).2.1
  have W : ∀ p ∈ S, 0≤wt P p := fun p _=>wt_nonneg P p (place_nonneg_euler h win)
  calc _ ≤ ∑ p ∈ S, wt P p*G p.natDegree := by
         apply sum_le_sum
         intro p hp
         exact mul_le_mul_of_nonneg_left (dom p (List.mem_toFinset.mp (mem_filter.mp hp).1)
           (mem_filter.mp hp).2.2 (mem_Icc.mp (maps p hp)).1 (mem_Icc.mp (maps p hp)).2) (W p hp)
       _ = ∑ d ∈ Icc w m,∑ p∈S.filter (fun p=>p.natDegree=d), wt P p*G p.natDegree :=
         (sum_fiberwise_of_maps_to maps _).symm
       _ = ∑ d ∈ Icc w m, degreeCoefficient P d pick * G d := by
         apply sum_congr rfl
         intro d hd
         rw [degreeCoefficient,sum_mul]
         have seteq : S.filter (fun p=>p.natDegree=d) =
             P.toFinset.filter (fun p=>p.natDegree=d ∧ pick p) := by
           ext p
           simp only [S,mem_filter]
           aesop
         rw [←seteq]
         apply sum_congr rfl
         intro p hp
         rw [(mem_filter.mp hp).2]
         rfl
       _ ≤ _ := sum_le_sum fun d hd =>
         mul_le_mul_of_nonneg_right (coh d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 pick)
           (G0 d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2)

private theorem lattice_eq {w m : ℕ} (wm : w ≤ m) (f : ℝ→ℝ) :
    (∑ d ∈ Icc w m, f d) = lattice w m f := by
  rw [show Icc w m = Ico w (m+1) by ext d; simp,
    sum_Ico_eq_sum_range,show m+1-w=m-w+1 by omega]
  simp only [lattice,Nat.cast_add]

noncomputable def highLowerExp (w z : ℕ) (R : ℝ) (P : List K[X]) : ℝ :=
  ∑ p ∈ P.toFinset.filter (fun p=>p.natDegree∈Icc w z),
    wt P p*Real.exp (-(R-(p.natDegree:ℝ))/(p.natDegree:ℝ))

theorem high_lower_envelope {h : K[X]} {w z : ℕ} (w1 : 1≤w) (wz : w ≤ z)
    {R α : ℝ} (r : 2*(z:ℝ)≤R) (α0 : 0≤α)
    (P : List K[X]) (win : IsEulerWindow h z P)
    (coh : ∀ d, w≤d → d ≤ z → ∀ pick : K[X]→Prop,
      degreeCoefficient P d pick ≤ α*(z:ℝ)/(d:ℝ)^2) :
    highLowerExp w z R P ≤ α*Real.exp 1*Real.exp (-R/z)*(1/(R/z)+1/z) := by
  have G := group_envelope wz le_rfl P win coh (fun _ => True)
    (fun p=>Real.exp (-(R-(p.natDegree:ℝ))/(p.natDegree:ℝ)))
    (fun d=>Real.exp (-(R-(d:ℝ))/(d:ℝ))) (by intros; rfl) (by intros; positivity)
  simp only [and_true] at G
  unfold highLowerExp
  apply G.trans
  calc _ = α*((z:ℝ)*Real.exp 1*lattice w z (Part55OrdinaryRIGrid.inner R)) := by
         rw [lattice_eq wz (fun x : ℝ=>α*(z:ℝ)/x^2*Real.exp (-(R-x)/x))]
         unfold lattice
         simp only [←mul_assoc,mul_sum]
         apply sum_congr rfl
         intro i hi
         have zp : 0<((w:ℝ)+i) := by
           have wp : (0:ℝ)<w := by exact_mod_cast (show 0<w by omega)
           positivity
         have A : -(R-((w:ℝ)+i))/((w:ℝ)+i) = 1+(-R/((w:ℝ)+i)) := by
           field_simp [zp.ne']; ring
         rw [A,Real.exp_add]
         unfold Part55OrdinaryRIGrid.inner
         ring
       _ ≤ _ := by
         have T := mul_le_mul_of_nonneg_left (inner_weighted_grid w1 wz r) α0
         simpa only [mul_assoc] using T

end SuperPolyChar2.Part55OrdinaryRIHighContract

#print axioms SuperPolyChar2.Part55OrdinaryRIHighContract.group_envelope
#print axioms SuperPolyChar2.Part55OrdinaryRIHighContract.high_lower_envelope
