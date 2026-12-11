import SuperPolyChar2.Part55OrdinaryRIOuter

/-! # Explicit two-step discrete kernel budget after a fixed presieve -/
namespace SuperPolyChar2.Part55OrdinaryRIDiscrete

open Set Finset intervalIntegral Part55OrdinaryRIGrid Part55OrdinaryRIEndpoints
open Part55OrdinaryRIOuter

noncomputable def lattice (w m : ℕ) (f : ℝ→ℝ) : ℝ :=
  ∑ j ∈ range (m-w+1), f ((w:ℝ)+j)

private theorem lattice_bound {w m : ℕ} (wm : w≤m) {f : ℝ→ℝ}
    (hf : MonotoneOn f (Icc (w:ℝ) m)) :
    lattice w m f ≤ (∫ x in (w:ℝ)..m, f x)+f m := by
  have eq : (w:ℝ)+(m-w:ℕ) = m := by exact_mod_cast (show w+(m-w)=m by omega)
  have H : MonotoneOn f (Icc (w:ℝ) ((w:ℝ)+(m-w:ℕ))) := by rwa [eq]
  simpa only [lattice,eq] using grid_endpoint H

theorem inner_lattice_le {R : ℝ} {w m : ℕ} (w1 : 1≤w) (wm : w≤m)
    (r : 2*(m:ℝ)≤R) :
    lattice w m (Part55OrdinaryRIGrid.inner R) ≤
      Real.exp (-R/m)/R + Part55OrdinaryRIGrid.inner R m := by
  have wp : (0:ℝ)<w := by exact_mod_cast (show 0<w by omega)
  have wm' : (w:ℝ)≤m := by exact_mod_cast wm
  have mp := wp.trans_le wm'
  have Rp : 0<R := by linarith
  have H := lattice_bound wm ((inner_monotone R).mono (show Icc (w:ℝ) m ⊆ Ioc 0 (R/2) from
    fun x hx => ⟨wp.trans_le hx.1,by linarith [hx.2]⟩))
  rw [inner_integral Rp wp wm'] at H
  exact H.trans (add_le_add_left (div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) Rp.le) _)

theorem inner_weighted_grid {R : ℝ} {w m : ℕ} (w1 : 1≤w) (wm : w≤m)
    (r : 2*(m:ℝ)≤R) :
    (m:ℝ)*Real.exp 1*lattice w m (Part55OrdinaryRIGrid.inner R) ≤
      Real.exp 1*Real.exp (-R/m)*(1/(R/m)+1/m) := by
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have Rp : 0<R := by linarith
  apply (mul_le_mul_of_nonneg_left (inner_lattice_le w1 wm r) (by positivity)).trans
  unfold Part55OrdinaryRIGrid.inner
  exact le_of_eq (by field_simp [mp.ne',Rp.ne'])

theorem outer_lattice_le {R : ℝ} {w m z : ℕ} (w1 : 1≤w) (wm : w≤m) (mz : m≤z)
    (sz : (z:ℝ)≤R) (r : 3*(m:ℝ)≤R) :
    (Real.exp (R/z)*Real.exp 1^2*(z:ℝ))*lattice w m (outer R) ≤
       (991/1000:ℝ) + Real.exp 1^2*9/(2*(w:ℝ)) := by
  have wp : (0:ℝ)<w := by exact_mod_cast (show 0<w by omega)
  have wm' : (w:ℝ)≤m := by exact_mod_cast wm
  have mp := wp.trans_le wm'
  have mz' : (m:ℝ)≤z := by exact_mod_cast mz
  have zp := mp.trans_le mz'
  have Rp := zp.trans_le sz
  let C := Real.exp (R/z)*Real.exp 1^2*(z:ℝ)
  have cp : 0<C := by dsimp [C]; positivity
  have grid := lattice_bound wm ((outer_monotone R).mono (show Icc (w:ℝ) m ⊆ Ioc 0 (R/3) from
    fun x hx => ⟨wp.trans_le hx.1,by linarith [hx.2]⟩))
  have integ := outer_continuous_bound wp wm' zp sz mz' r
  have endp := outer_endpoint zp mp sz mz' r
  have frac : (m:ℝ)/(R-m)≤1/2 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  have P : C*outer R m ≤ Real.exp 1^2*9/(2*(w:ℝ)) := by
    calc C*outer R m ≤ C*(Part55OrdinaryRIGrid.inner R m*(1/2)) := by
           unfold outer
           gcongr
           exact (show 0≤Part55OrdinaryRIGrid.inner R m by unfold Part55OrdinaryRIGrid.inner; positivity)
         _ = (Real.exp 1^2/(2*(z:ℝ)))*((z:ℝ)^2*Real.exp (R/z)*Part55OrdinaryRIGrid.inner R m) := by
           dsimp [C]
           field_simp [zp.ne']
         _ ≤ (Real.exp 1^2/(2*(z:ℝ)))*9 := mul_le_mul_of_nonneg_left endp (by positivity)
         _ ≤ _ := by
           rw [div_mul_eq_mul_div]
           exact div_le_div_of_nonneg_left (by positivity) (by positivity)
             (mul_le_mul_of_nonneg_left (wm'.trans mz') (by norm_num))
  have H := mul_le_mul_of_nonneg_left grid cp.le
  rw [mul_add] at H
  exact H.trans (add_le_add integ P)

end SuperPolyChar2.Part55OrdinaryRIDiscrete

#print axioms SuperPolyChar2.Part55OrdinaryRIDiscrete.inner_weighted_grid
#print axioms SuperPolyChar2.Part55OrdinaryRIDiscrete.outer_lattice_le
