import SuperPolyChar2.Part55OrdinaryCalibrationWindow
import SuperPolyChar2.Part55OrdinaryRIActualSplit

/-! # Unshifted exact terminal sources for the RI calibration -/
namespace SuperPolyChar2.Part55OrdinaryCalibrationSource

open Finset Polynomial Part47e Char2Chowla.Part27a1
open Part55SwitchProfile Part55SwitchSieveAssembly Part55OrdinaryCalibrationWindow
open Part55OrdinaryRosser Part55OrdinaryRosserMass Part55OrdinaryRINormalized
open Part55OrdinaryRIActualSplit Part55OrdinaryRILowSource
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

private theorem all_mono {u z : ℕ} (le : u ≤ z) : allPlaces K u ⊆ allPlaces K z := by
  intro p hp
  obtain ⟨m,i,d⟩ := mem_allPlaces.mp hp
  exact mem_allPlaces.mpr ⟨m,i,d.trans_le le⟩

private theorem gpos {p : K[X]} {z : ℕ} (hp : p ∈ allPlaces K z) :
    0 ≤ residueRecip p ∧ residueRecip p < 1 := by
  have hdeg : 0 < p.natDegree := (mem_allPlaces.mp hp).2.1.natDegree_pos
  have hq : (1:ℝ) < qK K := by exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card K)
  unfold residueRecip
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq hdeg.ne')⟩

private theorem Vpos (K : Type*) [Field K] [Fintype K] [CharP K 2] (z : ℕ) :
    0 < universalMertensProduct K z := by
  unfold universalMertensProduct
  exact prod_pos fun p hp => sub_pos.mpr (gpos hp).2

/-- True low source of the normalized unshifted RI tables, including the
binary linear places. This uses the residue-field reciprocal, not the unit count. -/
noncomputable def lowSource₀ (b : Bool) (w R : ℕ) (P : List K[X]) : ℝ :=
  euler residueRecip (lowSuffix w P) / euler residueRecip P *
    (if b then upper natDegree residueRecip R 0 (lowSuffix w P)
     else lower natDegree residueRecip R 0 (lowSuffix w P))

private theorem prod_unit_bound {α : Type*} (L : List α) (g : α→ℝ)
    (bounds : ∀ p∈L, 0≤ g p ∧ g p≤1) :
    0≤(L.map g).prod ∧ (L.map g).prod≤1 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have p0 := bounds p (by simp)
    have H := ih (fun q hq=>bounds q (List.mem_cons_of_mem p hq))
    simp only [List.map_cons,List.prod_cons]
    exact ⟨mul_nonneg p0.1 H.1,
      (mul_le_mul p0.2 H.2 H.1 (by norm_num)).trans_eq (one_mul _)⟩

private theorem localMass_abs {α : Type*} (d : α→ℕ) (g : α→ℝ) (R a : ℕ)
    (b : Bool) (L : List α) (bounds : ∀ p∈L, 0≤ g p ∧ g p≤1) :
    |localMass d g R a b L|≤(2:ℝ)^L.length := by
  have cell (S : List α) (hs : S∈L.sublists') :
      |riCoeff d R a b S * (S.map g).prod|≤1 := by
    have sub := List.mem_sublists'.mp hs
    have H := prod_unit_bound _ _ (fun q h=>bounds q (sub.subset h))
    rw [abs_mul,abs_of_nonneg H.1]
    have c : |riCoeff d R a b S|≤1 := by unfold riCoeff; split <;> simp [abs_pow]
    exact (mul_le_mul c H.2 H.1 (by norm_num)).trans_eq (one_mul _)
  unfold localMass
  have listBound (J : List (List α))
      (hc : ∀ S∈J, |riCoeff d R a b S * (S.map g).prod|≤1) :
      |(J.map (fun S=>riCoeff d R a b S*(S.map g).prod)).sum|≤(J.length:ℝ) := by
    induction J with
    | nil => simp
    | cons p J ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      exact (abs_add_le _ _).trans
        ((add_le_add (hc p (by simp)) (ih (fun q hq=>hc q (List.mem_cons_of_mem p hq)))).trans_eq (add_comm _ _))
  exact (listBound _ cell).trans_eq (by rw [List.length_sublists',Nat.cast_pow]; norm_num)

theorem low_source₀_nonneg (w z R : ℕ) (P : List K[X])
    (sort : P.Pairwise (fun x y=>y.natDegree≤ x.natDegree)) (win : IsAllWindow z P)
    (b : Bool) : 0≤lowSource₀ b w R P := by
  let L := lowSuffix w P
  have gl (p : K[X]) (hp : p∈L) : 0≤residueRecip p ∧ residueRecip p<1 :=
    gpos (win.2 (List.mem_toFinset.mpr ((low_mem sort).mp hp).1))
  have gp (p : K[X]) (hp : p∈P) : residueRecip p<1 := (gpos (win.2 (List.mem_toFinset.mpr hp))).2
  have P0 := euler_pos_of_lt_one _ gp
  have L0 := euler_pos_of_lt_one _ (fun p hp=>(gl p hp).2)
  have N := normalized_pos natDegree residueRecip R 0 L gl
  unfold lowSource₀
  change 0≤(euler residueRecip L/euler residueRecip P) * _
  apply mul_nonneg (div_nonneg L0.le P0.le)
  cases b
  · exact N.1
  · exact N.2

theorem low_source₀_vanishes (w z R : ℕ) (P : List K[X]) (nd : P.Nodup)
    (sort : P.Pairwise (fun x y=>y.natDegree≤ x.natDegree)) (win : IsAllWindow z P)
    (large : 3*(∑ p∈allPlaces K w,p.natDegree)< R) (b : Bool) :
    lowSource₀ b w R P = 0 := by
  let L := lowSuffix w P
  have ls : L.toFinset⊆allPlaces K w := by
    intro p hp
    obtain ⟨pP,dp⟩ := (low_mem sort).mp (List.mem_toFinset.mp hp)
    obtain ⟨m,i,_⟩ := mem_allPlaces.mp (win.2 (List.mem_toFinset.mpr pP))
    exact mem_allPlaces.mpr ⟨m,i,dp⟩
  have nL : L.Nodup := (List.nodup_append.mp ((prefix_append_suffix w P).symm ▸ nd)).2.1
  have D : (L.map natDegree).sum ≤ ∑ p∈allPlaces K w,p.natDegree := by
    rw [←List.sum_toFinset _ nL]
    exact sum_le_sum_of_subset_of_nonneg ls (by intros; omega)
  have s := low_source_zero natDegree residueRecip R 0 L (by omega)
  unfold lowSource₀
  change _ * (if b then upper natDegree residueRecip R 0 L else lower natDegree residueRecip R 0 L) = 0
  simp only [s.1,s.2,ite_self,mul_zero]

theorem low_source₀_bounded (w : ℕ) :
    ∃ C : ℝ, 0≤ C ∧ ∀ z R : ℕ, 1≤ z → z≤ R → ∀ P : List K[X],
      P.Nodup → P.Pairwise (fun x y=>y.natDegree≤ x.natDegree) → IsAllWindow z P →
        ∀ b : Bool, Real.exp ((R:ℝ)/z)*|lowSource₀ b w R P|≤ C := by
  let W := ∑ p∈allPlaces K w, p.natDegree
  let Z := 3*W+1
  let N := (allPlaces K Z).card
  let C := Real.exp (3*(W:ℝ))*((2:ℝ)^N+1)/universalMertensProduct K Z
  have CZ : 0≤ C := div_nonneg (by positivity) (Vpos K Z).le
  refine ⟨C,CZ,?_⟩
  intro z R z1 zR P nd sort win b
  let L := lowSuffix w P
  have ls : L.toFinset⊆allPlaces K w := by
    intro p hp
    obtain ⟨pP,dp⟩ := (low_mem sort).mp (List.mem_toFinset.mp hp)
    obtain ⟨m,i,_⟩ := mem_allPlaces.mp (win.2 (List.mem_toFinset.mpr pP))
    exact mem_allPlaces.mpr ⟨m,i,dp⟩
  have nL : L.Nodup := (List.nodup_append.mp ((prefix_append_suffix w P).symm ▸ nd)).2.1
  have D : (L.map natDegree).sum≤ W := by
    rw [←List.sum_toFinset _ nL]
    exact sum_le_sum_of_subset_of_nonneg ls (by intros; omega)
  by_cases large : 3*W< R
  · have s := low_source_zero natDegree residueRecip R 0 L (by omega)
    unfold lowSource₀
    change Real.exp ((R:ℝ)/z) * |_ * (if b then upper natDegree residueRecip R 0 L else lower natDegree residueRecip R 0 L)| ≤ C
    simp only [s.1,s.2,ite_self,mul_zero,abs_zero]
    exact CZ
  · have Rle : R≤3*W := by omega
    have zz : z+1≤ Z := by dsimp [Z]; omega
    have ssub : P.toFinset⊆allPlaces K Z := fun p hp=>all_mono zz (win.2 hp)
    have V : universalMertensProduct K Z≤ euler residueRecip P := by
      unfold universalMertensProduct euler
      rw [←List.prod_toFinset _ nd]
      exact prod_le_prod_of_subset_of_le_one₀ ssub
        (fun p hp => sub_nonneg.mpr (gpos hp).2.le) (fun p hp _ => sub_le_self _ (gpos hp).1)
    have Vp := (Vpos K Z).trans_le V
    have gl p (hp : p∈L) : 0≤ residueRecip p ∧ residueRecip p≤1 :=
      let x := gpos (ls (List.mem_toFinset.mpr hp)); ⟨x.1,x.2.le⟩
    have VL := euler_pos_of_lt_one residueRecip (fun p hp=>(gpos (ls (List.mem_toFinset.mpr hp))).2)
    have eve : euler residueRecip L≤1 := by
      unfold euler
      exact (prod_unit_bound _ _ (fun p hp=>⟨sub_nonneg.mpr (gl p hp).2,sub_le_self _ (gl p hp).1⟩)).2
    have sl : L.toFinset⊆allPlaces K Z :=
      fun p hp=>ssub (List.mem_toFinset.mpr ((low_mem sort).mp (List.mem_toFinset.mp hp)).1)
    have len : L.length≤ N := by rw [←List.toFinset_card_of_nodup nL]; exact card_le_card sl
    have defect (b : Bool) : |Part55OrdinaryRosserMass.defect natDegree residueRecip R 0 b L|≤(2:ℝ)^N+1 := by
      unfold Part55OrdinaryRosserMass.defect
      calc _ ≤ |localMass natDegree residueRecip R 0 b L| + |euler residueRecip L| := abs_sub _ _
           _ ≤ _ := add_le_add ((localMass_abs _ _ _ _ _ _ gl).trans
               (pow_le_pow_right₀ (by norm_num) len)) (by rwa [abs_of_pos VL])
    have E : |lowSource₀ b w R P| ≤ ((2:ℝ)^N+1)/universalMertensProduct K Z := by
      have cancel (x : ℝ) :
          (euler residueRecip L/euler residueRecip P)*(x/euler residueRecip L) =
            x/euler residueRecip P := by field_simp [VL.ne',Vp.ne']
      have divB (x : ℝ) (hb : |x|≤(2:ℝ)^N+1) :
          |x/euler residueRecip P| ≤ ((2:ℝ)^N+1)/universalMertensProduct K Z := by
        rw [abs_div,abs_of_pos Vp]
        exact (div_le_div_of_nonneg_right hb Vp.le).trans
          (div_le_div_of_nonneg_left (by positivity) (Vpos K Z) V)
      unfold lowSource₀ upper lower
      change |(euler residueRecip L/euler residueRecip P) * _| ≤ _
      rw [show lowSuffix w P = L from rfl]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, cancel]
        exact divB _ (by rw [abs_neg]; exact defect false)
      · simp only [↓reduceIte, cancel]
        exact divB _ (defect true)
    have ex : Real.exp ((R:ℝ)/z)≤ Real.exp (3*(W:ℝ)) := by
      apply Real.exp_le_exp.mpr
      have A : (R:ℝ)/z≤(R:ℝ) := (div_le_iff₀ (by positivity : 0<(z:ℝ))).mpr
        (by exact_mod_cast (show R≤R*z from Nat.le_mul_of_pos_right _ (by omega)))
      have B0 : (R:ℝ)≤3*(W:ℝ) := by exact_mod_cast Rle
      exact A.trans B0
    have v := mul_le_mul ex E (abs_nonneg _) (Real.exp_pos _).le
    exact v.trans_eq (by dsimp [C]; ring)

end SuperPolyChar2.Part55OrdinaryCalibrationSource

#print axioms SuperPolyChar2.Part55OrdinaryCalibrationSource.low_source₀_vanishes
#print axioms SuperPolyChar2.Part55OrdinaryCalibrationSource.low_source₀_bounded
