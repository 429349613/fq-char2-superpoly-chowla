import SuperPolyChar2.Part55OrdinaryRITies

/-! # Two-sided uniform Euler ratios at every late partial degree suffix -/
namespace SuperPolyChar2.Part55OrdinaryRIEulerUniform

open Filter MeasureTheory Set Polynomial Part55SwitchProfile Part55UniversalMertens
open Part55OrdinaryMertensWindow Part55SwitchSieveAssembly
open Part55OrdinaryRIWindows Part55OrdinaryRosserMass Part55OrdinaryRITies
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

/-- The lower-direction companion to the dimension-one Mertens window. -/
theorem reverse_window (h : K[X]) (hn : h≠0) (ε : ℝ) (ep : 0<ε) :
    ∃ N : ℕ, ∀ u z : ℕ, N≤u → u≤z →
      (z:ℝ)*localSieveProduct z h ≤ (1+ε)*(u:ℝ)*localSieveProduct u h := by
  let δ := min 1 (ε/3)
  have dp : 0<δ := lt_min (by norm_num) (by positivity)
  have d1 : δ≤1 := min_le_left _ _
  have de : δ≤ε/3 := min_le_right _ _
  let H := Real.exp (-Real.eulerMascheroniConstant)
  have Hp : 0<H := Real.exp_pos _
  let η := H*δ/(4*(1+δ))
  have ηp : 0<η := by dsimp [η]; positivity
  have M := (universal_mertens (K:=K)).eventually_le_const
    (show H < H+η by linarith)
  have m := (universal_mertens (K:=K)).eventually_const_le
    (show H-η < H by linarith)
  obtain ⟨b,hb⟩ := eventually_atTop.mp (M.and m)
  let C := eulerSlack h
  have c0 : 0≤C := by unfold C eulerSlack; positivity
  let a := ⌈(2+δ)*C/δ⌉₊
  refine ⟨max 1 (max a b),fun u z hu huz=>?_⟩
  have h1 : 0<u := (le_max_left 1 _).trans hu
  have ha : a≤u := (le_max_left a b).trans ((le_max_right 1 _).trans hu)
  have hbu : b≤u := (le_max_right a b).trans ((le_max_right 1 _).trans hu)
  have pu : (0:ℝ)<u := by exact_mod_cast h1
  have pc : (2+δ)*C/δ ≤ (u:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast ha)
  have pC := (div_le_iff₀ dp).mp pc
  have cu : C < (u:ℝ) := by
    by_contra! Hc
    have X := mul_le_mul_of_nonneg_right Hc dp.le
    nlinarith
  have B : (u:ℝ)+C ≤ (1+δ)*((u:ℝ)-C) := by nlinarith
  let A := fun k => localSieveProduct k h / universalMertensProduct K k
  have au : 0≤A u := div_nonneg (localSieveProduct_nonneg _ _) (universal_positive _).le
  have E : A z ≤ (1+δ)*A u := by
    have E := (uniform_euler_comparison h hn h1 huz).2.trans (mul_le_mul_of_nonneg_right B au)
    rw [mul_comm (1+δ),mul_assoc] at E
    exact le_of_mul_le_mul_left E (sub_pos.mpr cu)
  have Ulo := (hb u hbu).2
  have Uhi := (hb z (hbu.trans huz)).1
  have eta : η*(4*(1+δ))=H*δ := by
    dsimp [η]
    exact div_mul_cancel₀ _ (by positivity)
  have eu : H+η ≤ (1+δ)*(H-η) := by nlinarith [mul_nonneg ηp.le dp.le]
  have UV : (z:ℝ)*universalMertensProduct K z ≤ (1+δ)*((u:ℝ)*universalMertensProduct K u) :=
    Uhi.trans (eu.trans (mul_le_mul_of_nonneg_left Ulo (by positivity)))
  have q : (1+δ)^2 ≤ 1+ε := by nlinarith [mul_nonneg dp.le (sub_nonneg.mpr d1)]
  calc (z:ℝ)*localSieveProduct z h = A z*((z:ℝ)*universalMertensProduct K z) := by
         dsimp [A]
         field_simp [(universal_positive (K:=K) z).ne']
       _ ≤ ((1+δ)*A u)*((1+δ)*((u:ℝ)*universalMertensProduct K u)) :=
         mul_le_mul E UV (mul_nonneg (Nat.cast_nonneg _) (universal_positive _).le)
           (mul_nonneg (by positivity) au)
       _ = (1+δ)^2*((u:ℝ)*localSieveProduct u h) := by
         dsimp [A]
         field_simp [(universal_positive (K:=K) u).ne']
       _ ≤ _ := by
         rw [mul_assoc]
         exact mul_le_mul_of_nonneg_right q (mul_nonneg (by positivity) (localSieveProduct_nonneg _ _))

/-- Actual suffix Euler products, multiplied by their anchoring degree,
are asymptotically equal uniformly even if matching degree is tied and
the parent and child cutoffs range over all late integers. -/
theorem suffix_scaled_uniform (h : K[X]) (hn : h≠0) (ε : ℝ) (ep : 0<ε) :
    ∃ N : ℕ, ∀ d z : ℕ, N≤d → d≤z → ∀ {P Q : List K[X]},
      P.Nodup → Q.Nodup → IsEulerWindow h z P → IsEulerWindow h d Q →
      (d:ℝ)*euler localDensity Q ≤ (1+ε)*((z:ℝ)*euler localDensity P) ∧
      (z:ℝ)*euler localDensity P ≤ (1+ε)*((d:ℝ)*euler localDensity Q) := by
  let δ := min (1/4) (ε/4)
  have dp : 0<δ := lt_min (by norm_num) (by positivity)
  have d1 : δ≤1/4 := min_le_left _ _
  have de : δ≤ε/4 := min_le_right _ _
  obtain ⟨a,A⟩ := dimension_one_upper_window h hn δ dp
  obtain ⟨b,B⟩ := reverse_window h hn δ dp
  obtain ⟨c,C⟩ := late_degree_product h
  let M := max a (max b (max c (⌈2/δ⌉₊)))
  refine ⟨M,?_⟩
  intro d z Md dz P Q pn qn pw qw
  have ad : a≤d := (le_max_left _ _).trans Md
  have bd : b≤d := (le_max_left _ _).trans ((le_max_right _ _).trans Md)
  have cd : c≤d := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans Md))
  have Dn : (⌈2/δ⌉₊:ℕ)≤d := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans Md))
  have dd : (2:ℝ)/δ≤d := (Nat.le_ceil _).trans (by exact_mod_cast Dn)
  have dn : (0:ℝ)<d := (div_pos (by norm_num) dp).trans_le dd
  have zn : (0:ℝ)<z := dn.trans_le (by exact_mod_cast dz)
  have deltad : (2:ℝ)/d≤δ := by
    apply (div_le_iff₀ dn).mpr
    have X : (2:ℝ)≤(d:ℝ)*δ := (div_le_iff₀ dp).mp dd
    exact X.trans_eq (mul_comm _ _)
  have deltaz : (2:ℝ)/z≤δ :=
    (div_le_div_of_nonneg_left (by norm_num) dn (by exact_mod_cast dz)).trans deltad
  have comb : (1+δ)≤(1+ε)*(1-δ) := by
    nlinarith only [de,d1,dp,show 0≤ε*(1/4-δ) by positivity]
  have ratio {u : ℕ} {L : List K[X]} (co : c≤u) (del : (2:ℝ)/u≤δ)
      (Nod : L.Nodup) (W : IsEulerWindow h u L) :
      (1-δ)*localSieveProduct u h ≤ euler localDensity L :=
    ((mul_le_mul_of_nonneg_right (sub_le_sub_left del 1) (localSieveProduct_nonneg _ _)).trans
      (C u co)).trans (euler_bounds h Nod W).1
  have ratioD := ratio cd deltad qn qw
  have ratioZ := ratio (cd.trans dz) deltaz pn pw
  have enc {x y e : ℝ} (xp : 0≤x) (wp : 0≤y) (l : (1-δ)*y≤e) :
      (1+δ)*(x*y) ≤ (1+ε)*(x*e) := by
    calc _ ≤ ((1+ε)*(1-δ))*(x*y) := mul_le_mul_of_nonneg_right comb (mul_nonneg xp wp)
         _ = (1+ε)*(x*((1-δ)*y)) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l xp) (by positivity)
  constructor
  · exact ((mul_le_mul_of_nonneg_left (euler_bounds h qn qw).2 dn.le).trans (by
      simpa only [mul_assoc] using (A d z ad dz))).trans
      (enc zn.le (localSieveProduct_nonneg _ _) ratioZ)
  · exact ((mul_le_mul_of_nonneg_left (euler_bounds h pn pw).2 zn.le).trans (by
      simpa only [mul_assoc] using (B d z bd dz))).trans
      (enc dn.le (localSieveProduct_nonneg _ _) ratioD)

end SuperPolyChar2.Part55OrdinaryRIEulerUniform

#print axioms SuperPolyChar2.Part55OrdinaryRIEulerUniform.suffix_scaled_uniform
