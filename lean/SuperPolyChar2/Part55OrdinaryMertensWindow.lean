import SuperPolyChar2.Part55SwitchWindow

/-! # Uniform dimension-one Euler windows for the ordinary linear sieve -/
namespace SuperPolyChar2.Part55OrdinaryMertensWindow

open Filter Finset Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part47e Part32a Part55SwitchWindow Part55SwitchProfile Part55UniversalMertens Part55SwitchSieveAssembly
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false

noncomputable def eulerSlack (h : K[X]) : ℝ :=
  (4*(2:ℝ)^(2*((irredSuppK h).card+(allPlaces K 2).card))*Real.exp (9*(32/7)))

/-- Uniform in both cutoffs. No assumption about their ratio, and no
selection of one sequence of windows, is needed. -/
theorem uniform_euler_comparison (h : K[X]) (hn : h≠0) {u z : ℕ}
    (hu : 0<u) (huz : u≤z) :
    let A := fun k => localSieveProduct k h / universalMertensProduct K k
    ((u:ℝ)-eulerSlack h)*A u ≤ ((u:ℝ)+eulerSlack h)*A z ∧
    ((u:ℝ)-eulerSlack h)*A z ≤ ((u:ℝ)+eulerSlack h)*A u := by
  let A := fun k => localSieveProduct k h / universalMertensProduct K k
  let J := profile u (u-1) h
  let C := eulerSlack h
  have lu : u-1<u := by omega
  have lz := lu.trans_le huz
  have jpos : 0<J := (support_profile_weights u (u-1) h).1
  have E (k : ℕ) (hk : u≤k) : |J*A k-(u:ℝ)| ≤ C := by
    have p := universal_positive (K:=K) k
    have Q := switched_profile_mertens_reduction k (u-1) h hn (lu.trans_le hk)
    rw [profile_cutoff_stable h (lu.trans_le hk) lu] at Q
    rw [←Nat.cast_add_one, Nat.sub_add_cancel (show 1≤u by omega)] at Q
    change |J * (localSieveProduct k h / universalMertensProduct K k) - (u:ℝ)| ≤ C
    rw [show J * (localSieveProduct k h / universalMertensProduct K k) - (u:ℝ) =
        (J*localSieveProduct k h-(u:ℝ)*universalMertensProduct K k)/universalMertensProduct K k by
          field_simp [p.ne'], abs_div,abs_of_pos p]
    exact (div_le_iff₀ p).mpr Q
  have Eu := abs_le.mp (E u le_rfl)
  have Ez := abs_le.mp (E z huz)
  have zu : 0≤A u := div_nonneg (localSieveProduct_nonneg _ _) (universal_positive _).le
  have zz : 0≤A z := div_nonneg (localSieveProduct_nonneg _ _) (universal_positive _).le
  constructor
  · calc _ ≤ (J*A z)*A u := mul_le_mul_of_nonneg_right (by linarith only [Ez.1]) zu
       _ = (J*A u)*A z := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [Eu.2]) zz
  · calc _ ≤ (J*A u)*A z := mul_le_mul_of_nonneg_right (by linarith only [Eu.1]) zz
       _ = (J*A z)*A u := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [Ez.2]) zu

/-- True polynomial dimension-one upper window: for every ε>0,
all sufficiently late cutoffs obey V_h(u)/V_h(z) ≤ (1+ε) z/u. -/
theorem dimension_one_upper_window (h : K[X]) (hn : h≠0) (ε : ℝ) (ep : 0<ε) :
    ∃ N : ℕ, ∀ u z : ℕ, N≤u → u≤z →
      (u:ℝ)*localSieveProduct u h ≤ (1+ε)*(z:ℝ)*localSieveProduct z h := by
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
  have az : 0≤A z := div_nonneg (localSieveProduct_nonneg _ _) (universal_positive _).le
  have E : A u ≤ (1+δ)*A z := by
    have E := (uniform_euler_comparison h hn h1 huz).1.trans (mul_le_mul_of_nonneg_right B az)
    rw [mul_comm (1+δ),mul_assoc] at E
    exact le_of_mul_le_mul_left E (sub_pos.mpr cu)
  have Ulo := (hb z (hbu.trans huz)).2
  have Uhi := (hb u hbu).1
  have eta : η*(4*(1+δ))=H*δ := by
    dsimp [η]
    exact div_mul_cancel₀ _ (by positivity)
  have eu : H+η ≤ (1+δ)*(H-η) := by nlinarith [mul_nonneg ηp.le dp.le]
  have UV : (u:ℝ)*universalMertensProduct K u ≤ (1+δ)*((z:ℝ)*universalMertensProduct K z) :=
    Uhi.trans (eu.trans (mul_le_mul_of_nonneg_left Ulo (by positivity)))
  have au : 0≤A u := div_nonneg (localSieveProduct_nonneg _ _) (universal_positive _).le
  have zd : (z:ℝ)≤(z:ℝ) := le_rfl
  have q : (1+δ)^2 ≤ 1+ε := by nlinarith [mul_nonneg dp.le (sub_nonneg.mpr d1)]
  calc (u:ℝ)*localSieveProduct u h = A u*((u:ℝ)*universalMertensProduct K u) := by
         dsimp [A]
         field_simp [(universal_positive (K:=K) u).ne']
       _ ≤ ((1+δ)*A z)*((1+δ)*((z:ℝ)*universalMertensProduct K z)) :=
         mul_le_mul E UV (mul_nonneg (Nat.cast_nonneg _) (universal_positive _).le)
           (mul_nonneg (by positivity) az)
       _ = (1+δ)^2*((z:ℝ)*localSieveProduct z h) := by
         dsimp [A]
         field_simp [(universal_positive (K:=K) z).ne']
       _ ≤ _ := by
         rw [mul_assoc]
         exact mul_le_mul_of_nonneg_right q (mul_nonneg (by positivity) (localSieveProduct_nonneg _ _))

end SuperPolyChar2.Part55OrdinaryMertensWindow

#print axioms SuperPolyChar2.Part55OrdinaryMertensWindow.uniform_euler_comparison
#print axioms SuperPolyChar2.Part55OrdinaryMertensWindow.dimension_one_upper_window
