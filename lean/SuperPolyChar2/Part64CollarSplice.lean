import SuperPolyChar2.Part64CollarEuler

/-!
# Every true divisor corner of the unequal smooth splice

Both orientations are included. The five partners are the actual
fixed splice, smooth divisor, remainder, reflected remainder and
collar weight. No instance of the equal-degree transpose is used.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S94Ch3 SuperPolyChar2.Part63.S94Splice
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option maxHeartbeats 800000

inductive DivisorWeightKind
  | low | fixed | rem | rev | collar

def divisorWeight (s : DivisorWeightKind) (x : ℝ) (k : ℕ) : ℕ→ℝ :=
  match s with
  | .low => s86SmoothDegreeWeight x k
  | .fixed => gWeight k
  | .rem => uWeight x k
  | .rev => reverseWeight k (uWeight x k)
  | .collar => hWeight x k

theorem companion_divisorWeight (s : DivisorWeightKind) {x : ℝ} (hx : 20000<x)
    {k : ℕ} (hk : 0<k) : Companion k (divisorWeight s x k) := by
  cases s
  · exact companion_w x k
  · exact companion_g hk
  · exact companion_u x hk
  · exact companion_reverse_u hx hk
  · exact companion_H hx hk

private theorem ne_clip {k i : ℕ} {w : ℕ→ℝ} (h : clip k w i≠0) :
    i≤k ∧ w i≠0 := by
  by_cases hi : i≤k
  · exact ⟨hi,by simpa only [clip,ite_eq_left hi] using h⟩
  · exact (h (ite_eq_right hi)).elim

private theorem low_nonzero {x : ℝ} {k d : ℕ} (h : s86SmoothDegreeWeight x k d≠0) :
    2*d<k := by
  by_contra! B
  have z : (k:ℝ)≤2*d := by exact_mod_cast B
  exact h (by unfold s86SmoothDegreeWeight halfWeight
              rw [max_eq_left (by linarith only [z] : (k:ℝ)/2-d≤0),zero_mul])

private theorem low_early {x : ℝ} (hx : 20000<x) {n k i : ℕ}
    (hn : 5000≤n) (hk : n-1≤k) (h : i<n/5) :
    EulerSummation.diff (clip k (s86SmoothDegreeWeight x k)) i = 1 := by
  unfold EulerSummation.diff
  rw [clip,ite_eq_left (show i≤k by omega), clip,ite_eq_left (show i+1≤k by omega)]
  exact ch2_smooth_early_diff (by linarith only [hx]) (by omega) (by omega)

private theorem collar_early {x : ℝ} (hx : 20000<x) {n k i : ℕ}
    (hn : 5000≤n) (hk : n-1≤k) (h : i<n/5) :
    EulerSummation.diff (clip k (hWeight x k)) i = 0 := by
  unfold EulerSummation.diff
  rw [clip,ite_eq_left (show i≤k by omega), clip,ite_eq_left (show i+1≤k by omega)]
  exact hDiff_zero_left hx (by omega) (by omega)

/-- The low-low rectangle: its genuinely long cells cannot leave the
declared centered angular window. -/
theorem two_low_support {x : ℝ} {n k l : ℕ} (hn : 5000≤n)
    (hk : k≤n) (hl : l≤n) :
    PairSupport n (clip k (s86SmoothDegreeWeight x k)) (clip l (s86SmoothDegreeWeight x l)) := by
  intro i j _ _ hi hj
  have L := low_nonzero (ne_clip hi).2
  have U := low_nonzero (ne_clip hj).2
  by_cases h : i+j+n/2500≤n-1
  · exact Or.inl h
  · exact Or.inr ⟨by omega,by omega,by omega,by omega⟩

theorem pair_support_symm {n : ℕ} {w v : ℕ→ℝ} (h : PairSupport n w v) :
    PairSupport n v w := by
  intro i j hi hj vi wj
  rcases h j i hj hi wj vi with a | ⟨l₁,r₁,l₂,r₂⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨l₂,r₂,l₁,r₁⟩

theorem collar_partner_support (s : DivisorWeightKind) {x : ℝ} (hx : 20000<x)
    {n k l : ℕ} (hn : 5000≤n) (hk : n-1≤k ∧ k≤n) (hl : n-1≤l ∧ l≤n) :
    PairSupport n (clip k (hWeight x k)) (clip l (divisorWeight s x l)) := by
  intro i j _ _ wi vj
  obtain ⟨ik,wi⟩ := ne_clip wi
  obtain ⟨jl,vj⟩ := ne_clip vj
  have n0 : 0<n := by omega
  have k0 : 0<k := by omega
  have I := corner_to_mul n0 (collar_in_corner hx hn hk ik wi)
  cases s
  · change s86SmoothDegreeWeight x l j≠0 at vj
    have D := low_nonzero vj
    let U := (hWeight_support hx k0 ik wi).2
    have kR : 0<(k:ℝ) := by exact_mod_cast k0
    have kN : (k:ℝ)≤n := by exact_mod_cast hk.2
    have IR := (div_lt_iff₀ kR).mp U
    have In : 10000*i≤5001*n := by
      exact_mod_cast (show (10000:ℝ)*i≤5001*n by linarith only [IR,kN])
    by_cases h : i+j+n/2500≤n-1
    · exact Or.inl h
    · exact Or.inr ⟨I.1,I.2,by omega,by omega⟩
  · exact Or.inl (collar_splice_pure hx hn hk hl ik wi vj)
  · have J := corner_to_mul n0 (remainder_in_corner hx hn hl vj)
    exact Or.inr ⟨I.1,I.2,J.1,J.2⟩
  · have J := corner_to_mul n0 (reversed_remainder_in_corner hx hn hl jl vj)
    exact Or.inr ⟨I.1,I.2,J.1,J.2⟩
  · have J := corner_to_mul n0 (collar_in_corner hx hn hl jl vj)
    exact Or.inr ⟨I.1,I.2,J.1,J.2⟩

/-- Limits for genuine divisor pairs, with coefficients at their own
degrees. No rate in x is required for these negligible terms. -/
def DivisorPairLimit (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (p r : DivisorWeightKind) (target : ℝ) : Prop :=
  ∀ x : ℝ, 20000<x → ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
    ∀ H : K[X], Admissible n H →
      dist (movingGatedBracket (n-1) H
        (movingSmoothDivisor (n-1) (divisorWeight p x (n-1)))
        (movingSmoothDivisor n (divisorWeight r x n))/scale n H) target < ε

theorem unequal_ch1 : DivisorPairLimit K .low .low 1 := by
  intro x hx ε e
  filter_upwards [unequal_pair_plateau_limit K ε e, eventually_ge_atTop 5000] with n U N
  intro H ha
  let w := clip (n-1) (s86SmoothDegreeWeight x (n-1))
  let v := clip n (s86SmoothDegreeWeight x n)
  have p : EulerPlateau n w v 1 := by
    intro i j h
    change EulerSummation.diff (clip (n-1) (s86SmoothDegreeWeight x (n-1))) i *
      EulerSummation.diff (clip n (s86SmoothDegreeWeight x n)) j=1
    rw [low_early hx N (show n-1≤n-1 by omega) (show i<n/5 by omega),
      low_early hx N (show n-1≤n by omega) (show j<n/5 by omega),one_mul]
  have L := U H ha w v 1
    (clip_companion (by omega) (companion_w x (n-1)))
    (clip_companion (by omega) (companion_w x n))
    (two_low_support N (by omega) (by omega)) (by norm_num) p
  rw [show movingSmoothDivisor n w = movingSmoothDivisor (n-1) (s86SmoothDegreeWeight x (n-1)) from
      funext (clip_divisor (by omega) _),
    show movingSmoothDivisor n v = movingSmoothDivisor n (s86SmoothDegreeWeight x n) from
      funext (clip_divisor (by omega) _)] at L
  exact L

theorem unequal_collar_left (s : DivisorWeightKind) : DivisorPairLimit K .collar s 0 := by
  intro x hx ε e
  filter_upwards [unequal_pair_plateau_limit K ε e, eventually_ge_atTop 5000] with n U N
  intro H ha
  let w := clip (n-1) (hWeight x (n-1))
  let v := clip n (divisorWeight s x n)
  have p : EulerPlateau n w v 0 := by
    intro i j h
    change EulerSummation.diff (clip (n-1) (hWeight x (n-1))) i * EulerSummation.diff v j=0
    rw [collar_early hx N (show n-1≤n-1 by omega) (show i<n/5 by omega),zero_mul]
  have L := U H ha w v 0
    (clip_companion (by omega) (companion_H hx (by omega)))
    (clip_companion (by omega) (companion_divisorWeight s hx (by omega)))
    (collar_partner_support s hx N ⟨by omega,by omega⟩ ⟨by omega,by omega⟩) (by norm_num) p
  rw [show movingSmoothDivisor n w = movingSmoothDivisor (n-1) (hWeight x (n-1)) from
      funext (clip_divisor (by omega) _),
    show movingSmoothDivisor n v = movingSmoothDivisor n (divisorWeight s x n) from
      funext (clip_divisor (by omega) _)] at L
  exact L

theorem unequal_collar_right (s : DivisorWeightKind) : DivisorPairLimit K s .collar 0 := by
  intro x hx ε e
  filter_upwards [unequal_pair_plateau_limit K ε e, eventually_ge_atTop 5000] with n U N
  intro H ha
  let w := clip (n-1) (divisorWeight s x (n-1))
  let v := clip n (hWeight x n)
  have p : EulerPlateau n w v 0 := by
    intro i j h
    change EulerSummation.diff w i * EulerSummation.diff (clip n (hWeight x n)) j=0
    rw [collar_early hx N (show n-1≤n by omega) (show j<n/5 by omega),mul_zero]
  have L := U H ha w v 0
    (clip_companion (by omega) (companion_divisorWeight s hx (by omega)))
    (clip_companion (by omega) (companion_H hx (by omega)))
    (pair_support_symm (collar_partner_support s hx N ⟨by omega,by omega⟩ ⟨by omega,by omega⟩))
    (by norm_num) p
  rw [show movingSmoothDivisor n w = movingSmoothDivisor (n-1) (divisorWeight s x (n-1)) from
      funext (clip_divisor (by omega) _),
    show movingSmoothDivisor n v = movingSmoothDivisor n (hWeight x n) from
      funext (clip_divisor (by omega) _)] at L
  exact L

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.companion_divisorWeight
#print axioms SuperPolyChar2.Part64.two_low_support
#print axioms SuperPolyChar2.Part64.collar_partner_support
#print axioms SuperPolyChar2.Part64.DivisorPairLimit
#print axioms SuperPolyChar2.Part64.unequal_ch1
#print axioms SuperPolyChar2.Part64.unequal_collar_left
#print axioms SuperPolyChar2.Part64.unequal_collar_right