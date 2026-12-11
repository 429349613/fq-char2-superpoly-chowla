import SuperPolyChar2.Part55OrdinaryRIDiscrete

/-! # Uniform small-child cut for the actual Rosser grid -/
namespace SuperPolyChar2.Part55OrdinaryRISmallChild
open Part55OrdinaryRIGrid Part55OrdinaryRIEndpoints Part55OrdinaryRIDiscrete

theorem lattice_small {R a : ℝ} {w b z : ℕ} (w1 : 1≤w) (wb : w≤b)
    (za : (z:ℝ)≤R) (ap : 0<a) (as : a≤1/3) (ba : (b:ℝ)≤a*z) :
    (Real.exp (R/z+1)*(z:ℝ))*lattice w b (inner R) ≤
      Real.exp (2-1/a)+9*Real.exp 1/z := by
  have bp : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  have zp : (0:ℝ)<z := by
    by_contra! Hz
    have H := mul_nonpos_of_nonneg_of_nonpos ap.le Hz
    linarith
  have Rp := zp.trans_le za
  have bz : (b:ℝ) ≤ z := ba.trans (by nlinarith)
  have bR : 3*(b:ℝ) ≤ R := by nlinarith
  let C := Real.exp (R/z+1)*(z:ℝ)
  have Cn : 0 ≤ C := by dsimp [C]; positivity
  have B := mul_le_mul_of_nonneg_left (inner_lattice_le w1 wb (by linarith : 2*(b:ℝ)≤R)) Cn
  rw [mul_add] at B
  refine B.trans (add_le_add ?_ ?_)
  · have r1 : 1 ≤ R/z := (le_div_iff₀ zp).mpr (by simpa using za)
    have s : (R/z)/a ≤ R/b := by
      rw [div_div]
      exact div_le_div_of_nonneg_left Rp.le bp (by simpa [mul_comm] using ba)
    have a1 : 1 ≤ 1/a := (le_div_iff₀ ap).mpr (by linarith)
    have d : (R/z)*(1-1/a) ≤ 1*(1-1/a) :=
      mul_le_mul_of_nonpos_right r1 (sub_nonpos.mpr a1)
    have e : R/z+1+ -R/b ≤ 2-1/a := by
      have e' : R/z - (R/z)/a ≤ 1-1/a := by
        calc
          _ = (R/z)*(1-1/a) := by ring
          _ ≤ 1*(1-1/a) := d
          _ = _ := one_mul _
      rw [neg_div]
      linarith only [e',s]
    have zr : (z:ℝ)/R ≤ 1 := (div_le_one Rp).mpr za
    calc
      _ = Real.exp (R/z+1+ -R/b)*((z:ℝ)/R) := by
        dsimp [C]
        rw [Real.exp_add (R/z+1) (-R/b)]
        ring
      _ ≤ Real.exp (2-1/a)*1 :=
        mul_le_mul (Real.exp_le_exp.mpr e) zr (by positivity) (Real.exp_pos _).le
      _ = _ := mul_one _
  · have E := outer_endpoint zp bp za bz bR
    calc
      _ = (Real.exp 1/z)*((z:ℝ)^2*Real.exp (R/z)*inner R b) := by
        dsimp [C]
        rw [Real.exp_add]
        field_simp [zp.ne']
      _ ≤ (Real.exp 1/z)*9 := mul_le_mul_of_nonneg_left E (by positivity)
      _ = _ := by ring

end SuperPolyChar2.Part55OrdinaryRISmallChild

#print axioms SuperPolyChar2.Part55OrdinaryRISmallChild.lattice_small
