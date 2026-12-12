import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Exact coverage of the large-square exponents

All variables are *unnormalized* real degrees. Setting n = 1 recovers the
continuous normalized region. The slack r is only for rounding the square
part of d. This module proves the arithmetic selection of estimates, not
the underlying counts or any cancellation on the other fibres.
-/

namespace SuperPolyChar2.Part58BExceptionCoverage

variable {n v x t s r : ℝ}

/-- Upper exponent from the collision energies after the second diagonal
dominates. Here s is the degree of the square root of the square part. -/
noncomputable def energy (v x t s : ℝ) : ℝ :=
  -t/4 + (v-x)/2 - s/2 + max 0 (x-v+2*s)/2

/-- Both branches are needed: the prime may divide the second Wronskian. -/
noncomputable def kernel (n v x : ℝ) : ℝ :=
  max (x - min v (2*x) + v/4) (x - min x ((n-v)/2) - min x (v/2))

/-- The first four alternatives are common, reversed, differences and
highest degree. Energy includes its side condition on the second size.
All exponents are relative to the degree-n layer. -/
def Covered (n v x t s : ℝ) : Prop :=
  max (-x) (x-t/2) ≤ -3*n/1000 ∨
  v-x ≤ -3*n/1000 ∨
  max (x-v) (max (-x) (x-(n-v)/2)) ≤ -3*n/1000 ∨
  max (x-v) ((n-v)/2-x) ≤ -3*n/1000 ∨
  (t/2-2*x+s < 0 ∧ energy v x t s ≤ -3*n/1000) ∨
  kernel n v x ≤ -3*n/1000

/-- The averaged exponent before normalization, with the two positive
parts retained. Bounded shift and floor errors are excluded here. -/
theorem energy_identity {i j : ℝ} (ht : t = n-i-j) (hv : v = j-i)
    (h : t/2-2*x+s ≤ 0) :
    let J := j-2*s
    let K := (n+v)/2-s
    let A := n-i
    let u := i+x
    let w := K-2*x
    s+J+A-K+(u+w+max 0 (u-J)+max 0 (w-J))/2 - n = energy v x t s := by
  dsimp only
  rw [max_eq_left (show (n+v)/2-s-2*x-(j-2*s) ≤ 0 by linarith),
    show i+x-(j-2*s) = x-v+2*s by linarith]
  unfold energy
  linarith

/-- Strict slack for the size condition in the energy estimate. -/
theorem second_size (ht : 31*n/1000 ≤ t) (hx : t/2-3*n/1000 ≤ x)
    (hs : s ≤ n/16000+r) :
    t/2-2*x+s ≤ -151*n/16000+r := by linarith

/-- Uniform control on both branches of the positive part near v. -/
theorem energy_near_v (hn : 0 ≤ n) (ht : 31*n/1000 ≤ t)
    (hx : v-3*n/1000 ≤ x) (hs : 0 ≤ s) (hr : 0 ≤ r) (hsr : s ≤ n/16000+r) :
    energy v x t s ≤ -n/160+r/2 := by
  unfold energy
  rcases le_total 0 (x-v+2*s) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- On the second strip the positive part vanishes without rounding.
For nonzero slack the bound below uses the same two linear pieces. -/
theorem energy_near_k (hn : 0 ≤ n) (ht : v-n/10 ≤ t) (hv : v ≤ 43*n/100)
    (hx : (n-v)/2-3*n/1000 ≤ x) (hxv : x ≤ v-3*n/1000)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hsr : s ≤ n/16000+r) :
    energy v x t s ≤ -17*n/2000+r/2 := by
  unfold energy
  rcases le_total 0 (x-v+2*s) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- Separate margins for a unit and a nonunit second Wronskian. -/
theorem kernel_strip (hn : 0 ≤ n) (hlo : 43*n/100 ≤ v) (hhi : v ≤ 11*n/20)
    (hx : (n-v)/2-3*n/1000 ≤ x) (hy : x ≤ (n-v)/2+3*n/1000) :
    x-min v (2*x)+v/4 ≤ -69*n/2000 ∧
    x-min x ((n-v)/2)-min x (v/2) ≤ -53*n/250 := by
  constructor
  · rcases le_total v (2*x) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · have a : x-3*n/1000 ≤ min x ((n-v)/2) := le_min (by linarith) (by linarith)
    have b : 215*n/1000 ≤ min x (v/2) := le_min (by linarith) (by linarith)
    linarith

/-- All real points, including all cut boundaries. The degree condition
2x ≤ (n+v)/2 is unnecessary. The allowance r ≤ n/2000 also absorbs the
rounding in the upper bound on s. -/
theorem coverage (hn : 0 < n) (ht : 31*n/1000 ≤ t) (htv : v-n/10 ≤ t)
    (htn : t+v ≤ n) (hx : 3*n/1000 ≤ x) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hrn : r ≤ n/2000) (hsr : s ≤ n/16000+r) :
    Covered n v x t s := by
  unfold Covered
  rcases le_total x (t/2-3*n/1000) with h | h
  · exact .inl (max_le (by linarith) (by linarith))
  right
  rcases le_total (v+3*n/1000) x with h' | _
  · exact .inl (by linarith)
  right
  have side : t/2-2*x+s < 0 := by linarith [second_size ht h hsr]
  rcases le_total (v-3*n/1000) x with hxv | hxv
  · right; right; left
    exact ⟨side, by linarith [energy_near_v hn.le ht hxv hs hr hsr]⟩
  rcases le_total x ((n-v)/2-3*n/1000) with hlo | hlo
  · exact .inl (max_le (by linarith) (max_le (by linarith) (by linarith)))
  right
  rcases le_total ((n-v)/2+3*n/1000) x with hhi | hhi
  · exact .inl (max_le (by linarith) (by linarith))
  right
  rcases le_total v (43*n/100) with hv | hv
  · exact .inl ⟨side, by linarith [energy_near_k hn.le htv hv hlo hxv hs hr hsr]⟩
  right
  obtain ⟨hu, hd⟩ := kernel_strip hn.le hv (by linarith) hlo hhi
  exact max_le (by linarith) (by linarith)

/-- Natural degree version with exactly the original floor and ceiling
operations. The common divisor of b and d has already been removed. -/
theorem degree_coverage {n i j ℓ s : ℕ} (hn : 250 ≤ n) (hij : i ≤ j)
    (hj : j < n - 9*n/20) (ht : 1000*(i+j) ≤ 969*n)
    (hx : (3*n+999)/1000 < ℓ) (hs : 2*s ≤ ((n-i-j+1999)/2000)/4) :
    Covered n (j-i : ℕ) ℓ (n-i-j : ℕ) s := by
  have a : (250 : ℝ) ≤ n := by exact_mod_cast hn
  have b : 31*(n : ℝ) ≤ 1000*((n-i-j : ℕ) : ℝ) := by
    exact_mod_cast (show 31*n ≤ 1000*(n-i-j) by omega)
  have c : 10*((j-i : ℕ) : ℝ) ≤ 10*((n-i-j : ℕ) : ℝ)+n := by
    exact_mod_cast (show 10*(j-i) ≤ 10*(n-i-j)+n by omega)
  have d : ((n-i-j : ℕ) : ℝ)+((j-i : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (show (n-i-j)+(j-i) ≤ n by omega)
  have e : 3*(n : ℝ) ≤ 1000*(ℓ : ℝ) := by
    exact_mod_cast (show 3*n ≤ 1000*ℓ by omega)
  have f : 16000*(s : ℝ) ≤ (n : ℝ)+1999 := by
    exact_mod_cast (show 16000*s ≤ n+1999 by omega)
  apply coverage (r := 1999/16000) (by linarith) (by linarith) (by linarith) d
    (by linarith) (Nat.cast_nonneg _)
  all_goals linarith

/-- Transfer any common additive error on the six available estimates.
The input y is a relative exponent, not a signed sum. -/
theorem Covered.transfer {y err : ℝ} (cov : Covered n v x t s)
    (common : y ≤ max (-x) (x-t/2) + err)
    (reverse : y ≤ v-x + err)
    (difference : y ≤ max (x-v) (max (-x) (x-(n-v)/2)) + err)
    (highest : y ≤ max (x-v) ((n-v)/2-x) + err)
    (collision : t/2-2*x+s < 0 → y ≤ energy v x t s + err)
    (derivative : y ≤ kernel n v x + err) :
    y ≤ -3*n/1000 + err := by
  rcases cov with h | h | h | h | ⟨side,h⟩ | h
  · exact common.trans (add_le_add_left h err)
  · exact reverse.trans (add_le_add_left h err)
  · exact difference.trans (add_le_add_left h err)
  · exact highest.trans (add_le_add_left h err)
  · exact (collision side).trans (add_le_add_left h err)
  · exact derivative.trans (add_le_add_left h err)

/-- Near the diagonal, even a loss with tail exponent D/4 pays for
completion with a linear margin, up to the removed common degree g. -/
theorem near_margin {n i j g : ℕ} (hij : j ≤ i) (hs : i+j < n)
    (hnear : 969*n < 1000*(i+j)) :
    32000*(n-i-j)+39*n ≤ 8000*((n-j-g+3)/4)+2000*g := by
  omega

/-- The endpoints of the small-power accumulation interval fit inside
the available bits. The other two conclusions give the free-coordinate
margin and the smallest power-part saving including all roundings. -/
theorem cutoff_margins {n m : ℕ} (hn : 20000000 ≤ n) (ht : 31*n ≤ 1000*m) :
    let T := (m+1999)/2000
    let R := m/40000
    let L := (3*n+999)/1000
    T+3*L ≤ m/2 ∧
    77313*n+10000000*(T+4*R) ≤ 10000000*((m+3)/4) ∧
    n ≤ 10000000*(R/4) := by
  dsimp only
  constructor
  · omega
  constructor
  · omega
  · omega

end SuperPolyChar2.Part58BExceptionCoverage

#print axioms SuperPolyChar2.Part58BExceptionCoverage.energy_identity
#print axioms SuperPolyChar2.Part58BExceptionCoverage.coverage
#print axioms SuperPolyChar2.Part58BExceptionCoverage.degree_coverage
#print axioms SuperPolyChar2.Part58BExceptionCoverage.Covered.transfer
#print axioms SuperPolyChar2.Part58BExceptionCoverage.near_margin
#print axioms SuperPolyChar2.Part58BExceptionCoverage.cutoff_margins
