import SuperPolyChar2.Part55OrdinaryRIDiscrete
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Strict discrete two-step majorant, uniform in the degree boxes -/
namespace SuperPolyChar2.Part55OrdinaryRIDiscretePair

open Set Finset intervalIntegral Part55OrdinaryRIGrid Part55OrdinaryRIEndpoints
open Part55OrdinaryRIDiscrete

theorem inner_lattice_rescaled {R : ℝ} {w m z : ℕ} (w1 : 1≤w) (wm : w≤m)
    (mz : m≤z) (sz : (z:ℝ)≤R) (r : 3*(m:ℝ)≤R) :
    Real.exp (R/z)*(z:ℝ)*lattice w m (Part55OrdinaryRIGrid.inner R) ≤
      1+9/(w:ℝ) := by
  have wp : (0:ℝ)<w := by exact_mod_cast (show 0<w by omega)
  have wm' : (w:ℝ)≤m := by exact_mod_cast wm
  have mp := wp.trans_le wm'
  have mz' : (m:ℝ)≤z := by exact_mod_cast mz
  have zp := mp.trans_le mz'
  have Rp := zp.trans_le sz
  let T := Real.exp (R/z)*(z:ℝ)
  have H := mul_le_mul_of_nonneg_left (inner_lattice_le w1 wm (by linarith)) (show 0≤T by dsimp [T]; positivity)
  rw [mul_add] at H
  have E := outer_endpoint zp mp sz mz' r
  have E' : T*Part55OrdinaryRIGrid.inner R m ≤ 9/(w:ℝ) := by
    calc _ = ((z:ℝ)^2*Real.exp (R/z)*Part55OrdinaryRIGrid.inner R m)/(z:ℝ) := by
          dsimp [T]
          field_simp [zp.ne']
       _ ≤ 9/(z:ℝ) := div_le_div_of_nonneg_right E zp.le
       _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) wp (wm'.trans mz')
  have U : T*(Real.exp (-R/m)/R)≤1 := by
    have a : R/z≤R/m := div_le_div_of_nonneg_left Rp.le mp mz'
    have b : Real.exp (R/z)*Real.exp (-R/m)≤1 := by
      rw [←Real.exp_add,←Real.exp_zero]
      apply Real.exp_le_exp.mpr
      rw [neg_div]
      linarith
    calc _ = ((z:ℝ)/R) * (Real.exp (R/z)*Real.exp (-R/m)) := by dsimp [T]; ring
         _ ≤ (1:ℝ)*1 := mul_le_mul ((div_le_iff₀ Rp).mpr (by simpa using sz)) b
           (by positivity) (by norm_num)
         _ = _ := by norm_num
  exact H.trans (add_le_add U E')

/-- Majorant obtained after evaluating the inner lower selection; the extra
factor 1/w is its explicit right-grid endpoint error. -/
noncomputable def pairBudget (R : ℝ) (w m z : ℕ) : ℝ :=
  Real.exp (R/z)*Real.exp 1^2*(z:ℝ) *
    (lattice w m (outer R) + lattice w m (Part55OrdinaryRIGrid.inner R)/w)

theorem pairBudget_le {R : ℝ} {w m z : ℕ} (w1 : 1≤w) (wm : w≤m)
    (mz : m≤z) (sz : (z:ℝ)≤R) (r : 3*(m:ℝ)≤R) :
    pairBudget R w m z ≤ (991/1000:ℝ)+128/(w:ℝ) := by
  have wp : (0:ℝ)<w := by exact_mod_cast (show 0<w by omega)
  have wone : (1:ℝ)≤w := by exact_mod_cast w1
  let e2 := Real.exp 1^2
  have epos : 0≤e2 := by dsimp [e2]; positivity
  have eb : e2≤8 := by
    have e := Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286:ℝ)≤68/25)
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le e 2
    exact h.trans (by norm_num)
  have outer := outer_lattice_le w1 wm mz sz r
  have inner := inner_lattice_rescaled w1 wm mz sz r
  have H := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right inner wp.le) epos
  calc pairBudget R w m z =
      (Real.exp (R/z)*Real.exp 1^2*(z:ℝ))*lattice w m (Part55OrdinaryRIGrid.outer R) +
      e2*((Real.exp (R/z)*(z:ℝ)*lattice w m (Part55OrdinaryRIGrid.inner R))/w) := by
        unfold pairBudget e2
        ring
     _ ≤ ((991/1000:ℝ)+e2*9/(2*(w:ℝ))) + e2*((1+9/(w:ℝ))/w) := add_le_add outer H
     _ = (991/1000:ℝ) + (e2*(9/2+1+9/(w:ℝ)))/w := by ring
     _ ≤ _ := by
       apply add_le_add_right
       apply div_le_div_of_nonneg_right _ wp.le
       have t : 9/(w:ℝ)≤9 := (div_le_iff₀ wp).mpr (by linarith)
       have p : e2*(9/2+1+9/(w:ℝ))≤8*(9/2+1+9) :=
         mul_le_mul eb (by linarith) (by positivity) (by norm_num)
       exact p.trans (by norm_num)

theorem strict_presieve_budget {R α : ℝ} {w m z : ℕ} (wbig : 100000≤w) (wm : w≤m)
    (mz : m≤z) (sz : (z:ℝ)≤R) (r : 3*(m:ℝ)≤R)
    (α0 : 0≤α) (α1 : α≤10001/10000) :
    α^2*pairBudget R w m z < (993/1000:ℝ) := by
  have wpos : (0:ℝ)<w := by exact_mod_cast (show 0<w by omega)
  have wr : (100000:ℝ)≤w := by exact_mod_cast wbig
  have H := pairBudget_le (show 1≤w by omega) wm mz sz r
  have B : 128/(w:ℝ) ≤ 128/(100000:ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) wr
  have α2 := pow_le_pow_left₀ α0 α1 2
  calc _ ≤ α^2*((991/1000:ℝ)+128/(w:ℝ)) := mul_le_mul_of_nonneg_left H (by positivity)
       _ ≤ (10001/10000:ℝ)^2*((991/1000:ℝ)+128/(100000:ℝ)) :=
         mul_le_mul α2 (add_le_add_right B _) (by positivity) (by norm_num)
       _ < _ := by norm_num

end SuperPolyChar2.Part55OrdinaryRIDiscretePair

#print axioms SuperPolyChar2.Part55OrdinaryRIDiscretePair.pairBudget_le
#print axioms SuperPolyChar2.Part55OrdinaryRIDiscretePair.strict_presieve_budget
