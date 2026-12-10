import Mathlib.Tactic

/-! # Linear witness radii of either prescribed parity -/

namespace SuperPolyChar2.Part42f

/-- Adjust a linear floor to the desired axis parity by at most one. -/
def parityRadius (C n p : ℕ) := 2*(n/(2*C))+p%2

/-- A single explicit divisor gives a linear radius of either parity in
every fixed interior band. The hypothesis on B is the rational inequality
4B/n ≤ 1−2000/C; every fixed B/n ≤ 1/4−ε is covered by a large enough C. -/
theorem radius_spec {C n B : ℕ} (p : ℕ) (hC : 40000≤C) (hn : 2*C≤n)
    (hband : 2000*n≤C*(n-4*B)) :
    let r := parityRadius C n p
    1≤r ∧ r%2=p%2 ∧ n≤2*C*r ∧ 20000*r≤n ∧ 4*B+1000*r≤n := by
  intro r
  have hc : 0<2*C := by omega
  have hdiv : 1≤n/(2*C) := (Nat.le_div_iff_mul_le hc).mpr (by simpa using hn)
  have hfloor := Nat.div_mul_le_self n (2*C)
  have hlt := Nat.lt_mul_div_succ n hc
  have hrpos : 1≤r := by dsimp [r,parityRadius]; omega
  have hpar : r%2=p%2 := by dsimp [r,parityRadius]; omega
  have hhi : C*r≤2*n := by
    dsimp [r,parityRadius]
    have hpar' : p%2 ≤ 1 := by omega
    nlinarith only [hfloor,hn,Nat.mul_le_mul_left C hpar']
  have hlo : n≤2*C*r := by
    dsimp [r,parityRadius]
    have hh : 2*C ≤ (n/(2*C))*(2*C) := by simpa using Nat.mul_le_mul_right (2*C) hdiv
    nlinarith only [hlt,hh,Nat.zero_le (C*(p%2))]
  have hsmall : 20000*r≤n := by nlinarith only [hhi,Nat.mul_le_mul_right r hC]
  have hwide : 1000*r ≤ n-4*B := by
    exact Nat.le_of_mul_le_mul_left (show C*(1000*r)≤C*(n-4*B) by nlinarith only [hhi,hband]) (by omega)
  have hbpositive : 0<n-4*B := by omega
  exact ⟨hrpos,hpar,hlo,hsmall,by omega⟩

end SuperPolyChar2.Part42f
