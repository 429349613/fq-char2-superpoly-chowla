import SuperPolyChar2.Part63S94SpliceExact

/-! Exact S94 P1 windows for the actual four divisor-pair splice terms. -/

namespace SuperPolyChar2.Part63.S94Splice
open Polynomial S86CaseTwo
open scoped Classical
noncomputable section

theorem gWeight_support {n d : ℕ} (h : gWeight n d≠0) :
    (d:ℝ)/n < (4993:ℝ)/10000 := by
  apply lt_of_not_ge
  intro H
  exact h (by rw [gWeight, splice_right H, mul_zero])

theorem uWeight_support {x : ℝ} (hx : 20000<x) {n d : ℕ} (hn : 0<n)
    (h : uWeight x n d≠0) :
    (4991:ℝ)/10000 < (d:ℝ)/n ∧ (d:ℝ)/n < 1/2 := by
  have n0 : 0<(n:ℝ) := by exact_mod_cast hn
  have t0 : 0≤(d:ℝ)/n := by positivity
  constructor
  · apply lt_of_not_ge
    intro H
    have e : 2 ≤ (1/2 - (d:ℝ)/n)*x := by
      calc
        (2:ℝ) ≤ (9:ℝ)/10000*20000 := by norm_num
        _ ≤ (1/2-(d:ℝ)/n)*x := mul_le_mul (by linarith only [H]) hx.le
          (by norm_num) (by linarith only [H])
    have e' : 0≤(n:ℝ)/2-d := by
      have T := (div_le_iff₀ n0).mp H
      linarith only [T]
    have E : (n:ℝ)/2-d = (n:ℝ)*(1/2-(d:ℝ)/n) := by field_simp
    exact h (by rw [uWeight,s86SmoothDegreeWeight_eq_half_of_far _ _ _ e,gWeight,
      splice_left t0 H,halfWeight,max_eq_right e',E,sub_self])
  · apply lt_of_not_ge
    intro H
    have hp := (le_div_iff₀ n0).mp H
    have e : halfWeight n d = 0 := max_eq_left (by linarith only [hp])
    have g : splice ((d:ℝ)/n) = 0 := splice_right (by linarith only [H])
    exact h (by rw [uWeight,s86SmoothDegreeWeight,e,zero_mul,gWeight,g,mul_zero,sub_zero])

theorem reverse_uWeight_support {x : ℝ} (hx : 20000<x) {n d : ℕ} (hn : 0<n)
    (hd : d≤n) (h : reverseWeight n (uWeight x n) d≠0) :
    (1:ℝ)/2 < (d:ℝ)/n ∧ (d:ℝ)/n < 5009/10000 := by
  have n0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hu := uWeight_support hx hn h
  have E : ((n-d:ℕ):ℝ)/n = 1-(d:ℝ)/n := by rw [Nat.cast_sub hd,sub_div,div_self n0.ne']
  rw [E] at hu
  exact ⟨by linarith only [hu.2],by linarith only [hu.1]⟩

theorem hWeight_support {x : ℝ} (hx : 20000<x) {n d : ℕ} (hn : 0<n) (hd : d≤n)
    (h : hWeight x n d≠0) :
    (4999:ℝ)/10000 < (d:ℝ)/n ∧ (d:ℝ)/n < 5001/10000 := by
  let δ : ℝ := 1/x
  have x0 : 0<x := lt_trans (by norm_num) hx
  have dn : 0<(n:ℝ) := by exact_mod_cast hn
  have d0 : 0<δ := one_div_pos.mpr x0
  have db : δ<1/20000 := one_div_lt_one_div_of_lt (by norm_num) hx
  let u := ((d:ℝ)-n/2)/(δ*n)
  have E : hWeight x n d = (n:ℝ)*(δ*collarPsi u) := by
    have eq : x = 1/δ := (one_div_one_div x).symm
    unfold hWeight
    rw [show S86.kernel x n d = S86.kernel (1/δ) n d by rw [←eq],
      actual_kernel_eq hn hd d0]
  have uB : |u|<2 := by
    apply lt_of_not_ge
    intro T
    unfold collarPsi at E
    rw [Real.smoothTransition.one_of_one_le (by linarith only [T] : 1≤|u|-1),
      sub_self,mul_zero,mul_zero,mul_zero] at E
    exact h E
  have lu : (-2:ℝ)<u := (abs_lt.mp uB).1
  have ru : u<(2:ℝ) := (abs_lt.mp uB).2
  have p : 0<δ*n := mul_pos d0 dn
  have L := (lt_div_iff₀ p).mp lu
  have R := (div_lt_iff₀ p).mp ru
  have l' : (1/2-2*δ)*(n:ℝ)<d := by nlinarith only [L]
  have r' : (d:ℝ)<(1/2+2*δ)*n := by nlinarith only [R]
  constructor
  · apply (lt_div_iff₀ dn).mpr
    exact (mul_lt_mul_of_pos_right (by linarith only [db] : (4999:ℝ)/10000<1/2-2*δ) dn).trans l'
  · apply (div_lt_iff₀ dn).mpr
    exact r'.trans (mul_lt_mul_of_pos_right (by linarith only [db] : (1/2:ℝ)+2*δ<5001/10000) dn)

theorem pure_crt_margin {x : ℝ} (hx : 20000<x) {n i j : ℕ} (hn : 0<n)
    (hi : i≤n) (hI : hWeight x n i≠0) (hJ : gWeight n j≠0) :
    (i:ℝ)+j+(n/2500:ℕ)<(9998:ℝ)/10000*n := by
  have n0 : 0<(n:ℝ) := by exact_mod_cast hn
  have I := (div_lt_iff₀ n0).mp (hWeight_support hx hn hi hI).2
  have J := (div_lt_iff₀ n0).mp (gWeight_support hJ)
  have calcN : 2500*(n/2500)≤n := by omega
  have T : (2500:ℝ)*(n/2500:ℕ)≤n := by exact_mod_cast calcN
  linarith only [I,J,T]

def InCorner (n d : ℕ) : Prop := (499:ℝ)/1000 ≤ (d:ℝ)/n ∧ (d:ℝ)/n ≤ 501/1000

theorem corner_hWeight {x : ℝ} (hx : 20000<x) {n d : ℕ} (hn : 0<n) (hd : d≤n)
    (h : hWeight x n d≠0) : InCorner n d := by
  have I := hWeight_support hx hn hd h
  exact ⟨by linarith only [I.1],by linarith only [I.2]⟩

theorem corner_uWeight {x : ℝ} (hx : 20000<x) {n d : ℕ} (hn : 0<n)
    (h : uWeight x n d≠0) : InCorner n d := by
  have I := uWeight_support hx hn h
  exact ⟨by linarith only [I.1],by linarith only [I.2]⟩

theorem corner_reverse_uWeight {x : ℝ} (hx : 20000<x) {n d : ℕ} (hn : 0<n) (hd : d≤n)
    (h : reverseWeight n (uWeight x n) d≠0) : InCorner n d := by
  have I := reverse_uWeight_support hx hn hd h
  exact ⟨by linarith only [I.1],by linarith only [I.2]⟩

end
end SuperPolyChar2.Part63.S94Splice

#print axioms SuperPolyChar2.Part63.S94Splice.hWeight_support
#print axioms SuperPolyChar2.Part63.S94Splice.pure_crt_margin
#print axioms SuperPolyChar2.Part63.S94Splice.corner_reverse_uWeight
