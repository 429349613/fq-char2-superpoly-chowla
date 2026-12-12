import SuperPolyChar2.Part61Split

/-! # Critical polynomials in the square coordinates

The derivative depends only on the odd coefficients. Simple prime factors
of the multiplier cannot be critical for a primitive affine form.
-/

namespace SuperPolyChar2.Part61

open Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The fixed part of the square root of the derivative. -/
noncomputable def criticalBase (M A : K[X]) (L : ℕ) : K[X] :=
  split1K (M * (A + M * X ^ L))

theorem criticalBase_degree {M A : K[X]} {n L : ℕ} (hm : M.natDegree ≤ n)
    (ha : A.natDegree ≤ n) (hl : L ≤ n) :
    (criticalBase M A L).natDegree ≤ 2 * n := by
  have hx : (M * X ^ L).natDegree ≤ 2 * n := by
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    omega
  have hs := (natDegree_add_le A (M * X ^ L)).trans (max_le (ha.trans (by omega)) hx)
  have hd : (M * (A + M * X ^ L)).natDegree ≤ 3 * n :=
    natDegree_mul_le.trans (by omega)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [criticalBase, coeff_split1K, coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

/-- Changing all the even coefficients leaves the critical polynomial fixed. -/
theorem critical_derivative (M A u w : K[X]) (L : ℕ) :
    derivative (M * (A + M * (X ^ L + X * u ^ 2 + w ^ 2))) =
      (criticalBase M A L + M * u) ^ 2 := by
  have e : M * (A + M * (X ^ L + X * u ^ 2 + w ^ 2)) =
      M * (A + M * X ^ L) + ((M * w) ^ 2 + X * (M * u) ^ 2) := by ring
  rw [e, derivative_eq_split1K_sq, split1K_add, split1K_frob, criticalBase]

/-- A simple prime divisor of M cannot divide the critical polynomial.
The remaining prime factors of M may have arbitrary multiplicities. -/
theorem simple_root_avoidance {M A P : K[X]} (hc : IsCoprime A M)
    (hp : Irreducible P) (hm : P ∣ M) (hs : ¬ P ^ 2 ∣ M) (L : ℕ) (u : K[X]) :
    ¬ P ∣ criticalBase M A L + M * u := by
  intro hv
  let F := M * (A + M * X ^ L)
  have h1 : P ∣ split1K F := (dvd_add_left (dvd_mul_of_dvd_left hm u)).mp hv
  have hf : P ∣ F := dvd_mul_of_dvd_left hm _
  have h0 : P ∣ split0K F := by
    apply hp.prime.dvd_of_dvd_pow (n := 2)
    apply (dvd_add_left (dvd_mul_of_dvd_right (dvd_pow h1 (by decide : 2 ≠ 0)) X)).mp
    rwa [← frobenius_split_exists_K F]
  have h2 : P ^ 2 ∣ F := (Part32a.irred_sq_dvd_iff_splits hp).mpr ⟨h0, h1⟩
  have hc' : IsCoprime P (A + M * X ^ L) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hA := (dvd_add_left (dvd_mul_of_dvd_left hm (X ^ L))).mp hd
    exact hp.not_isUnit (hc.isUnit_of_dvd' hA hm)
  exact hs (hc'.pow_left.dvd_of_dvd_mul_right h2)

private theorem critical_leading (M A u : K[X]) (L : ℕ) :
    criticalBase M A L + M * u = split1K (M * A) +
      M * (if L % 2 = 1 then X ^ (L / 2) + u else u) := by
  rw [criticalBase, mul_add, split1K_add]
  by_cases hl : L % 2 = 1
  · have he : M * (M * X ^ L) = (0 : K[X]) ^ 2 + X * (M * X ^ (L / 2)) ^ 2 := by
      nth_rw 1 [show L = L / 2 * 2 + 1 by omega]
      rw [pow_succ, pow_mul]
      ring
    rw [ite_eq_left hl, he, split1K_frob, mul_add, add_assoc]
  · have he : M * (M * X ^ L) = (M * X ^ (L / 2)) ^ 2 + X * (0 : K[X]) ^ 2 := by
      nth_rw 1 [show L = L / 2 * 2 by omega]
      rw [pow_mul]
      ring
    rw [ite_eq_right hl, he, split1K_frob, add_zero]

/-- The odd leading monomial survives at odd L. At even L the top degree
is determined by the variable u once the fixed term is strictly shorter. -/
theorem critical_exact_degree {M A : K[X]} {L k : ℕ} (hm : M.Monic)
    (ha : A.natDegree ≤ max (M.natDegree - 1) 2) (hk : 2 ≤ L / 2 - k)
    (u : degreeLT K (L / 2)) (hu : ¬ u.val.degree < ↑(L / 2 - k)) :
    (criticalBase M A L + M * u.val).natDegree =
      M.natDegree + (if L % 2 = 1 then L / 2 else u.val.natDegree) := by
  have un : u.val ≠ 0 := by
    intro hz
    simp [hz] at hu
  have ul : L / 2 - k ≤ u.val.natDegree :=
    le_of_not_gt (fun h => hu ((natDegree_lt_iff_degree_lt un).mp h))
  have us := natDegree_lt_of_mem_degreeLTK u.property un
  have base : (split1K (M * A)).natDegree ≤ M.natDegree + 1 := by
    have hd : (M * A).natDegree ≤ M.natDegree + A.natDegree := natDegree_mul_le
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_split1K, coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  let v : K[X] := if L % 2 = 1 then X ^ (L / 2) + u.val else u.val
  have vd : v.natDegree = if L % 2 = 1 then L / 2 else u.val.natDegree := by
    unfold v
    split
    · rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact us),
        natDegree_X_pow]
    · rfl
  have vl : 2 ≤ v.natDegree := by rw [vd]; split <;> omega
  have vn : v ≠ 0 := by
    intro hz
    simp [hz] at vl
  have md := natDegree_mul hm.ne_zero vn
  have lt : (split1K (M * A)).natDegree < (M * v).natDegree := by omega
  rw [critical_leading, natDegree_add_eq_right_of_natDegree_lt lt, md, vd]

theorem critical_top {M A : K[X]} {L k : ℕ} (hm : M.Monic)
    (ha : A.natDegree ≤ max (M.natDegree - 1) 2) (hk : 2 ≤ L / 2 - k)
    (u : degreeLT K (L / 2)) (hu : ¬ u.val.degree < ↑(L / 2 - k)) :
    M.natDegree + (L / 2 - k) ≤ (criticalBase M A L + M * u.val).natDegree := by
  rw [critical_exact_degree hm ha hk u hu]
  apply Nat.add_le_add_left
  split
  · exact Nat.sub_le ..
  · have un : u.val ≠ 0 := by
      intro hz
      simp [hz] at hu
    exact le_of_not_gt (fun hv => hu ((natDegree_lt_iff_degree_lt un).mp hv))

end SuperPolyChar2.Part61
