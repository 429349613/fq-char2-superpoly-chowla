import SuperPolyChar2.Part55OrdinaryRIActualRecurrence

/-! # Uniform bound for the exact low-degree terminal sources -/
namespace SuperPolyChar2.Part55OrdinaryRIActualSource

open Finset Polynomial Part47e
open Part55SwitchSieveAssembly Part55SwitchProfile Part55OrdinaryRIWindows
open Part55OrdinaryRosser Part55OrdinaryRosserMass Part55OrdinaryRINormalized
open Part55OrdinaryRILowSource Part55OrdinaryRIActualSplit Part55OrdinaryRIActualRecurrence
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

private theorem place_data {h p : K[X]} {z : ℕ} (hp : p∈sievePlaces z h) :
    p.Monic ∧ Irreducible p ∧ p.natDegree< z ∧ ¬p∣h ∧ 1< residueUnitCount p := by
  rw [sievePlaces_filter] at hp
  obtain ⟨f,a,b⟩ := mem_filter.mp hp
  obtain ⟨pm,pi,pd⟩ := mem_allPlaces.mp f
  exact ⟨pm,pi,pd,a,b⟩

theorem place_mono {h : K[X]} {u z : ℕ} (le : u≤ z) :
    sievePlaces u h ⊆ sievePlaces z h := by
  intro p hp
  obtain ⟨m,i,d,hp,u⟩ := place_data hp
  rw [sievePlaces_filter]
  exact mem_filter.mpr ⟨mem_allPlaces.mpr ⟨m,i,d.trans_le le⟩,hp,u⟩

private theorem gpos {h p : K[X]} {z : ℕ} (hp : p∈sievePlaces z h) :
    0≤ localDensity p ∧ localDensity p<1 := by
  have c : (1:ℝ)< residueUnitCount p := by exact_mod_cast (place_data hp).2.2.2.2
  exact ⟨by unfold localDensity; positivity,inv_lt_one_of_one_lt₀ c⟩

theorem Vpos (h : K[X]) (z : ℕ) : 0< localSieveProduct z h := by
  unfold localSieveProduct
  exact prod_pos fun p hp=>sub_pos.mpr (gpos hp).2

theorem prod_unit_bound {α : Type*} (L : List α) (g : α→ℝ)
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

theorem low_source_nonneg (h : K[X]) (w z R : ℕ) (P : List K[X])
    (sort : P.Pairwise (fun x y=>y.natDegree≤ x.natDegree)) (win : IsEulerWindow h z P)
    (b : Bool) : 0≤lowSource b w R P := by
  let L := lowSuffix w P
  have gl (p : K[X]) (hp : p∈L) : 0≤localDensity p ∧ localDensity p<1 :=
    gpos (win.2 (List.mem_toFinset.mpr ((low_mem sort).mp hp).1))
  have gp (p : K[X]) (hp : p∈P) : localDensity p<1 := (gpos (win.2 (List.mem_toFinset.mpr hp))).2
  have P0 := euler_pos_of_lt_one _ gp
  have L0 := euler_pos_of_lt_one _ (fun p hp=>(gl p hp).2)
  have N := normalized_pos natDegree localDensity R 0 L gl
  unfold lowSource
  change 0≤(euler localDensity L/euler localDensity P) * _
  apply mul_nonneg (div_nonneg L0.le P0.le)
  cases b
  · exact N.1
  · exact N.2

theorem low_source_vanishes (h : K[X]) (w z R : ℕ) (P : List K[X]) (nd : P.Nodup)
    (sort : P.Pairwise (fun x y=>y.natDegree≤ x.natDegree)) (win : IsEulerWindow h z P)
    (large : 3*(∑ p∈sievePlaces w h,p.natDegree)< R) (b : Bool) :
    lowSource b w R P = 0 := by
  let L := lowSuffix w P
  have ls : L.toFinset⊆sievePlaces w h := by
    intro p hp
    obtain ⟨pP,dp⟩ := (low_mem sort).mp (List.mem_toFinset.mp hp)
    obtain ⟨m,i,_,nh,u⟩ := place_data (win.2 (List.mem_toFinset.mpr pP))
    rw [sievePlaces_filter]
    exact mem_filter.mpr ⟨mem_allPlaces.mpr ⟨m,i,dp⟩,nh,u⟩
  have nL : L.Nodup := (List.nodup_append.mp ((prefix_append_suffix w P).symm ▸ nd)).2.1
  have D : (L.map natDegree).sum ≤ ∑ p∈sievePlaces w h,p.natDegree := by
    rw [←List.sum_toFinset _ nL]
    exact sum_le_sum_of_subset_of_nonneg ls (by intros; omega)
  have s := low_source_zero natDegree localDensity R 0 L (by omega)
  unfold lowSource upEval lowEval
  change _ * (if b then upper natDegree localDensity R 0 L else lower natDegree localDensity R 0 L) = 0
  simp only [s.1,s.2,ite_self,mul_zero]

theorem low_source_bounded (h : K[X]) (w : ℕ) :
    ∃ C : ℝ, 0≤ C ∧ ∀ z R : ℕ, 1≤ z → z≤ R → ∀ P : List K[X],
      P.Nodup → P.Pairwise (fun x y=>y.natDegree≤ x.natDegree) → IsEulerWindow h z P →
        ∀ b : Bool, Real.exp ((R:ℝ)/z)*|lowSource b w R P|≤ C := by
  let W := ∑ p∈sievePlaces w h, p.natDegree
  let Z := 3*W+1
  let N := (sievePlaces Z h).card
  let C := Real.exp (3*(W:ℝ))*((2:ℝ)^N+1)/localSieveProduct Z h
  have CZ : 0≤ C := div_nonneg (by positivity) (Vpos _ _).le
  refine ⟨C,CZ,?_⟩
  intro z R z1 zR P nd sort win b
  let L := lowSuffix w P
  have ls : L.toFinset⊆sievePlaces w h := by
    intro p hp
    obtain ⟨pP,dp⟩ := (low_mem sort).mp (List.mem_toFinset.mp hp)
    obtain ⟨m,i,_,nh,u⟩ := place_data (win.2 (List.mem_toFinset.mpr pP))
    rw [sievePlaces_filter]
    exact mem_filter.mpr ⟨mem_allPlaces.mpr ⟨m,i,dp⟩,nh,u⟩
  have nL : L.Nodup := (List.nodup_append.mp ((prefix_append_suffix w P).symm ▸ nd)).2.1
  have D : (L.map natDegree).sum≤ W := by
    rw [←List.sum_toFinset _ nL]
    exact sum_le_sum_of_subset_of_nonneg ls (by intros; omega)
  by_cases large : 3*W< R
  · have s := low_source_zero natDegree localDensity R 0 L (by omega)
    unfold lowSource upEval lowEval
    change Real.exp ((R:ℝ)/z) * |_ * (if b then upper natDegree localDensity R 0 L else lower natDegree localDensity R 0 L)| ≤ C
    simp only [s.1,s.2,ite_self,mul_zero,abs_zero]
    exact CZ
  · have Rle : R≤3*W := by omega
    have zz : z+1≤ Z := by dsimp [Z]; omega
    have ssub : P.toFinset⊆sievePlaces Z h := fun p hp=>place_mono zz (win.2 hp)
    have V : localSieveProduct Z h≤ euler localDensity P := by
      unfold localSieveProduct euler
      rw [←List.prod_toFinset _ nd]
      exact prod_le_prod_of_subset_of_le_one₀ ssub
        (fun p hp => sub_nonneg.mpr (gpos hp).2.le) (fun p hp _ => sub_le_self _ (gpos hp).1)
    have Vp := (Vpos h Z).trans_le V
    have gl p (hp : p∈L) : 0≤ localDensity p ∧ localDensity p≤1 :=
      let x := gpos (ls (List.mem_toFinset.mpr hp)); ⟨x.1,x.2.le⟩
    have VL := euler_pos_of_lt_one localDensity (fun p hp=>(gpos (ls (List.mem_toFinset.mpr hp))).2)
    have eve : euler localDensity L≤1 := by
      unfold euler
      exact (prod_unit_bound _ _ (fun p hp=>⟨sub_nonneg.mpr (gl p hp).2,sub_le_self _ (gl p hp).1⟩)).2
    have sl : L.toFinset⊆sievePlaces Z h :=
      fun p hp=>ssub (List.mem_toFinset.mpr ((low_mem sort).mp (List.mem_toFinset.mp hp)).1)
    have len : L.length≤ N := by rw [←List.toFinset_card_of_nodup nL]; exact card_le_card sl
    have defect (b : Bool) : |Part55OrdinaryRosserMass.defect natDegree localDensity R 0 b L|≤(2:ℝ)^N+1 := by
      unfold Part55OrdinaryRosserMass.defect
      calc _ ≤ |localMass natDegree localDensity R 0 b L| + |euler localDensity L| := abs_sub _ _
           _ ≤ _ := add_le_add ((localMass_abs _ _ _ _ _ _ gl).trans
               (pow_le_pow_right₀ (by norm_num) len)) (by rwa [abs_of_pos VL])
    have E : |lowSource b w R P| ≤ ((2:ℝ)^N+1)/localSieveProduct Z h := by
      have cancel (x : ℝ) :
          (euler localDensity L/euler localDensity P)*(x/euler localDensity L) =
            x/euler localDensity P := by field_simp [VL.ne',Vp.ne']
      have divB (x : ℝ) (hb : |x|≤(2:ℝ)^N+1) :
          |x/euler localDensity P| ≤ ((2:ℝ)^N+1)/localSieveProduct Z h := by
        rw [abs_div,abs_of_pos Vp]
        exact (div_le_div_of_nonneg_right hb Vp.le).trans
          (div_le_div_of_nonneg_left (by positivity) (Vpos h Z) V)
      unfold lowSource upEval lowEval upper lower
      change |(euler localDensity L/euler localDensity P) * _| ≤ _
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

end SuperPolyChar2.Part55OrdinaryRIActualSource

#print axioms SuperPolyChar2.Part55OrdinaryRIActualSource.low_source_bounded
