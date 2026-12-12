import SuperPolyChar2.Part58BExceptionCollision
import SuperPolyChar2.Part58BExceptionCoverage

/-! # Part 58B: rounding and normalization for the collision bound -/

namespace SuperPolyChar2.Part58B.Collision
open Polynomial Finset Filter Part58
open scoped Classical
noncomputable section

/-- Shortening the modulus to remove the common factor with h does not hurt:
J + (u-J)₊ is increasing in J. -/
private theorem diagonal_cost {u J : ℕ} {w m : ℝ}
    (hu : (u : ℝ) ≤ w) (hJ : (J : ℝ) ≤ m) :
    ((u + J + (u - J) : ℕ) : ℝ) ≤ w + m + max 0 (w - m) := by
  rcases le_total u J with h | h
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_add]
    linarith [le_max_left (0 : ℝ) (w - m)]
  · rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub h]
    linarith [le_max_right (0 : ℝ) (w - m)]

/-- Including the square-root choice 2^s and the exact Wronskian fibre
cost. The floor in K costs at most one bit, independently of the shift. -/
theorem rounded_exponent {n i j s ℓ A m J k : ℕ}
    (ha : A + i = n) (hm : m + 2*s = j) (hj : J ≤ m) (hma : m ≤ A)
    (hk : k + 2*ℓ = (A+m)/2)
    (hside : ((n : ℝ) - i - j)/2 - 2*ℓ + s ≤ 0) :
    (s : ℝ) + ((A - (A+m)/2 : ℕ) : ℝ) +
      (((i + ℓ + J + (i + ℓ - J) : ℕ) : ℝ) + ((k + J + (k - J) : ℕ) : ℝ))/2 - n ≤
      Part58BExceptionCoverage.energy ((j : ℝ) - i) ℓ ((n : ℝ) - i - j) s + 1 := by
  have h1 : (A : ℝ) + i = n := by exact_mod_cast ha
  have h2 : (m : ℝ) + 2*s = j := by exact_mod_cast hm
  have h3 : (J : ℝ) ≤ m := by exact_mod_cast hj
  have h4 : 2*(k : ℝ) + 4*ℓ ≤ (A : ℝ) + m := by exact_mod_cast (show 2*k + 4*ℓ ≤ A+m by omega)
  have h5 : 2*(((A-(A+m)/2 : ℕ) : ℝ)) + m ≤ (A : ℝ) + 1 := by
    exact_mod_cast (show 2*(A-(A+m)/2) + m ≤ A + 1 by omega)
  have hJ : (J : ℝ) ≤ (j : ℝ) - 2*s := by linarith
  have hU := diagonal_cost (show ((i+ℓ : ℕ) : ℝ) ≤ (i : ℝ) + ℓ by simp) hJ
  have hW := diagonal_cost (show (k : ℝ) ≤ ((n : ℝ) + (j - (i : ℝ)))/2 - s - 2*ℓ by linarith) hJ
  have hi := Part58BExceptionCoverage.energy_identity
    (i := (i : ℝ)) (j := (j : ℝ)) (n := (n : ℝ)) rfl rfl hside
  dsimp only at hi
  linarith only [h1,h2,h5,hU,hW,hi]

private theorem sqrt_cost (u v : ℕ) (z : ℝ) :
    Real.sqrt ((6 * (2 : ℝ)^z * 2^u) * (6 * (2 : ℝ)^z * 2^v)) ≤
      2 ^ (3 + z + ((u : ℝ) + v)/2) := by
  have h2 : 0 < (2 : ℝ) := by norm_num
  have aux (a : ℕ) : 6 * (2 : ℝ)^z * 2^a ≤ 2^(3+z+(a : ℝ)) := by
    rw [Real.rpow_add h2, Real.rpow_add h2, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : 6 ≤ (2 : ℝ)^(3 : ℝ)) (by positivity))
      (by positivity)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  rw [← Real.rpow_mul_natCast h2.le,
    show (3 + z + ((u : ℝ) + v)/2) * ((2 : ℕ) : ℝ) =
      (3 + z + (u : ℝ)) + (3 + z + (v : ℝ)) by push_cast; ring, Real.rpow_add h2]
  exact mul_le_mul (aux u) (aux v) (by positivity) (by positivity)

private theorem normalize {s a u v n : ℕ} {T e : ℝ} (hn : 16000 ≤ n)
    (ht : T ≤ 2 ^ a *
      Real.sqrt ((6 * (2 : ℝ)^((1/2000 : ℝ) * n) * 2^u) *
        (6 * (2 : ℝ)^((1/2000 : ℝ) * n) * 2^v)))
    (hr : (s : ℝ) + a + ((u : ℝ) + v)/2 - n ≤ e + 1) :
    2^s * T / 2^n ≤ 2^(e + n/1000 - 3) := by
  have h2 : 0 < (2 : ℝ) := by norm_num
  have hn' : (16000 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity : 0 < (2 : ℝ)^n)]
  refine (mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left
    (sqrt_cost u v _) (by positivity))) (by positivity : 0 ≤ (2 : ℝ)^s)).trans ?_
  rw [← Real.rpow_natCast (2 : ℝ) s, ← Real.rpow_natCast (2 : ℝ) a,
    ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add h2, ← Real.rpow_add h2,
    ← Real.rpow_add h2]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- A whole (i,j,ℓ,s,deg h₀) block including all choices of g. The shift gcd h₀
is held fixed; the admissible d₀ may depend on g, and M and d on both.
No rounding or divisor errors remain in this normalized block estimate. -/
theorem normalized_rows (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (i j ℓ s A m J k : ℕ) (G Ps Bs Vs : Finset R)
      (Ds : R → Finset R) (h : R) (d M : R → R → R),
    A + i = n → m + 2*s = j → J ≤ m → m ≤ A → k + 2*ℓ = (A+m)/2 →
    ((n : ℝ) - i - j)/2 - 2*ℓ + s ≤ 0 →
    4 * ℓ + i ≤ C * n → 2 * k ≤ C * n →
    (∀ g ∈ G, g.Monic ∧ g.natDegree = s) →
    (∀ g ∈ G, ∀ D ∈ Ds g, D.Monic ∧ D.natDegree = J ∧ IsCoprime h D ∧
      D ∣ M g D ∧ Squarefree (M g D)) →
    (∀ g ∈ G, ∀ D ∈ Ds g, D ∣ d g D ∧ (M g D).natDegree = m) →
    (∀ p ∈ Ps, p.Monic ∧ p.natDegree = ℓ) →
    (∀ b ∈ Bs, b.Monic ∧ b.natDegree = i) →
    (∀ V ∈ Vs, V.Monic ∧ V.natDegree ≤ k) →
    (∑ g ∈ G, ∑ D ∈ Ds g, ∑ x ∈ Ps ×ˢ Bs, ∑ V ∈ Vs,
      ((rows A h (d g D) (M g D) x V).card : ℝ)) / 2^n ≤
      2^(Part58BExceptionCoverage.energy ((j : ℝ) - i) ℓ ((n : ℝ) - i - j) s + n/1000 - 3) := by
  filter_upwards [rows_exponent C (by norm_num : (0 : ℝ) < 1/2000),
    eventually_ge_atTop (16000 : ℕ)] with n ht hn
  intro i j ℓ s A m J k G Ps Bs Vs Ds h d M ha hm hj hma hk hside hL hR hG hD hd hp hb hv
  have hs : (G.card : ℝ) ≤ (2 : ℝ)^s := by
    have hsub : G ⊆ Part58BExceptionWronskian.layer (ZMod 2) true s :=
      fun g hg => Part58BExceptionWronskian.mem_top.mpr (hG g hg)
    have hcard := card_le_card hsub
    simp only [Part58BExceptionWronskian.card_layer, Char2Chowla.Part27a1.qK, ZMod.card] at hcard
    exact_mod_cast hcard
  have hsum := sum_le_sum (s := G) fun g hg =>
    ht J ℓ i k A m (Ds g) Ps Bs Vs h (d g) (M g) hL hR (hD g hg) (hd g hg) hp hb hv
  rw [sum_const, nsmul_eq_mul] at hsum
  exact (div_le_div_of_nonneg_right
    (hsum.trans (mul_le_mul_of_nonneg_right hs (by positivity))) (by positivity)).trans
      (normalize hn le_rfl (rounded_exponent ha hm hj hma hk hside))

end
end SuperPolyChar2.Part58B.Collision

#print axioms SuperPolyChar2.Part58B.Collision.normalized_rows
#print axioms SuperPolyChar2.Part58B.Collision.rows_iff
