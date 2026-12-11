import SuperPolyChar2.Part48a3VaughanBlocks
import Mathlib.Tactic

namespace SuperPolyChar2.Part55SieveLevel

/-- The full two-layer large-sieve exponent saves the minimum of the
    conductor depth, half the shorter side, and the distance to half-level. -/
theorem typeII_exponent {s t d e : ℝ}
    (hd : e ≤ d) (hs : 2 * e ≤ s) (ht : 2 * e ≤ t)
    (hc : d + e ≤ (s + t) / 2) :
    s + t - d + max 0 (2 * d - s) / 2 + max 0 (2 * d - t) / 2
      ≤ s + t - e := by
  rcases le_total 0 (2 * d - s) with h | h <;>
    rcases le_total 0 (2 * d - t) with h' | h' <;>
    first
      | rw [max_eq_right h, max_eq_right h']; linarith
      | rw [max_eq_right h, max_eq_left h']; linarith
      | rw [max_eq_left h, max_eq_right h']; linarith
      | rw [max_eq_left h, max_eq_left h']; linarith

/-- Exponent with a single surviving prime factor in the imprimitive error,
    after Cauchy--Schwarz against the total weight of primitive characters. -/
theorem single_factor_exponent {n t d e : ℝ}
    (he : 0 ≤ e) (ht : t ≤ n - 2 * e) (hd : d ≤ n / 2) :
    t / 2 + max t (2 * d) / 2 ≤ n - e := by
  rcases le_total t (2 * d) with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

/-- Match the real exponent to the actual residue-unit-normalized bound in
    the imported bilinear large sieve. -/
theorem repository_block_exponent {s t d : ℕ} {e : ℝ}
    (hd : e ≤ d) (hs : 2 * e ≤ s) (ht : 2 * e ≤ t)
    (hc : (d : ℝ) + e ≤ ((s : ℝ) + t) / 2) :
    Part48a.blockExponent d s t ≤ (s : ℝ) + t - e := by
  have h := typeII_exponent hd hs ht hc
  have id (u v : ℝ) : max u v = v + max 0 (u-v) := by
    rcases le_total u v with h | h
    · rw [max_eq_right h, max_eq_left (by linarith : u-v ≤ 0)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith : 0 ≤ u-v)]
      ring
  unfold Part48a.blockExponent
  push_cast
  rw [id (2 * (d : ℝ)) s, id (2 * (d : ℝ)) t]
  linarith

end SuperPolyChar2.Part55SieveLevel

#print axioms SuperPolyChar2.Part55SieveLevel.typeII_exponent
#print axioms SuperPolyChar2.Part55SieveLevel.single_factor_exponent

#print axioms SuperPolyChar2.Part55SieveLevel.repository_block_exponent

