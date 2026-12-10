import SuperPolyChar2.Part43gHighShift

/-! # The explicit sign of the eighth-power shift in every odd degree -/

namespace SuperPolyChar2.Part43g

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B
open scoped Classical

local notation "𝔽" => ZMod 2
local notation "A" => Polynomial 𝔽

private theorem cn_period (n : ℕ) : cnConst (n+8) = cnConst n := by
  have hpow : (X+1:A)^8 = X^8+1 := by
    rw [show (8:ℕ)=2^3 by decide, add_pow_expChar_pow, one_pow]
  have hcoeff (k : ℕ) (hk : k < 8) : ((n+8).choose k : 𝔽) = n.choose k := by
    rw [← coeff_X_add_one_pow, ← coeff_X_add_one_pow, pow_add, hpow, mul_add,
      mul_one, coeff_add, coeff_mul_X_pow', ite_eq_right (by omega), zero_add]
  simp only [cnConst, Nat.cast_add, hcoeff 2 (by decide), hcoeff 3 (by decide),
    hcoeff 4 (by decide)]

private theorem cn_blocks (a b : ℕ) : cnConst (8*a+b) = cnConst b := by
  induction a with
  | zero => simp
  | succ a ih => rw [show 8*(a+1)+b=8*a+b+8 by omega,cn_period,ih]

private theorem trace_binary (x : 𝔽) : trK x = x := by
  have h1 : trK (1:𝔽) ≠ 0 := by
    obtain ⟨y,hy⟩ := trK_ne_zero (K := 𝔽)
    fin_cases y
    · exact (hy (map_zero _)).elim
    · exact hy
  fin_cases x
  · exact map_zero _
  · exact ((by decide : ∀ z : 𝔽, z=0 ∨ z=1) _).resolve_left h1

theorem large_sign_four (m : ℕ) : largeSign (4*m) = 1 := by
  have hc : cnConst (2*(4*m)) = 0 := by
    rw [show 2*(4*m)=8*m+0 by omega,cn_blocks]; decide
  simp [largeSign,hc,show (2:𝔽) = 0 from rfl,Char2Chowla.Part1.signZ2_zero]

/-- Sigma depends only on the congruence class of the original odd degree modulo eight. -/
def oddLayerSign (n : ℕ) : ℤ := if n%8=1 ∨ n%8=7 then -1 else 1

theorem odd_sign_residues (d : ℕ) : oddInfSignK 𝔽 d = oddLayerSign (2*d+1) := by
  let j := d%4
  let a := d/4
  have hd : d=4*a+j := by dsimp [a,j]; omega
  have hj : j<4 := Nat.mod_lt _ (by decide)
  rw [hd]
  have hn : 2*(4*a+j)+1=8*a+(2*j+1) := by omega
  simp only [oddInfSignK,hn,cn_blocks,trace_binary,oddLayerSign,Nat.cast_add,Nat.cast_mul,
    show ((8:ℕ):𝔽)=0 from rfl,show ((4:ℕ):𝔽)=0 from rfl,show ((2:ℕ):𝔽)=0 from rfl,
    zero_mul,zero_add,Nat.mul_add_mod_self_left]
  interval_cases j <;> decide

theorem eighth_power_sign {d : ℕ} (hd : 1 ≤ d) (F : MonicDegK 𝔽 (2*d+1)) :
    muK (F.1+layerLCM d^8) = oddLayerSign (2*d+1) * muK F.1 := by
  rw [layer_eighth_power hd F,large_sign_four,one_mul,odd_sign_residues]

theorem eighth_power_prime_sum {d : ℕ} (hd : 1 ≤ d) :
    (∑ P ∈ monicIrredFinsetK 𝔽 (2*d+1), muK (P+layerLCM d^8)) =
      -oddLayerSign (2*d+1) * (monicIrredFinsetK 𝔽 (2*d+1)).card := by
  calc
    _ = ∑ _P ∈ monicIrredFinsetK 𝔽 (2*d+1), -oddLayerSign (2*d+1) := by
      apply Finset.sum_congr rfl
      intro P hp
      obtain ⟨hm,hn,hi⟩ := mem_monicIrredFinsetK.mp hp
      have h := eighth_power_sign hd (⟨P,hm,hn⟩ : MonicDegK 𝔽 (2*d+1))
      simpa [muK_irreducible hi] using h
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The common multiple also includes every monic polynomial of lower degree. -/
theorem dvd_layerLCM_of_natDegree_le {G : A} (hG : G.Monic) {d : ℕ} (hd : G.natDegree ≤ d) :
    G ∣ layerLCM d := by
  let F : MonicDegK 𝔽 d := ⟨G*X^(d-G.natDegree), hG.mul (monic_X.pow _), by
    rw [natDegree_mul hG.ne_zero (pow_ne_zero _ X_ne_zero),natDegree_X_pow]
    omega⟩
  exact (dvd_mul_right G _).trans (dvd_layerLCM F)

theorem eighth_power_above_window {d : ℕ} (hd : 1 ≤ d) :
    2*d+2 < (layerLCM d^8).natDegree := by
  have hdiv := dvd_layerLCM_of_natDegree_le (monic_X.pow d : (X^d:A).Monic)
    (by rw [natDegree_X_pow] : (X^d:A).natDegree ≤ d)
  have hle := natDegree_le_of_dvd hdiv (layerLCM_monic d).ne_zero
  rw [natDegree_X_pow] at hle
  rw [(layerLCM_monic d).natDegree_pow]
  omega

/-- On a bilinear rectangle the signed high-shift test reduces to squarefreeness of the product. -/
theorem eighth_power_bilinear_entry {d : ℕ} (hd : 1 ≤ d) {a b : A}
    (ha : a.Monic) (hb : b.Monic) (hn : a.natDegree+b.natDegree = 2*d+1) :
    muK a * muK b * muK (a*b+layerLCM d^8) =
      oddLayerSign (2*d+1) * (if Squarefree (a*b) then 1 else 0) := by
  have he : (a*b).natDegree = 2*d+1 := (natDegree_mul ha.ne_zero hb.ne_zero).trans hn
  have h := eighth_power_sign hd (⟨a*b,ha.mul hb,he⟩ : MonicDegK 𝔽 (2*d+1))
  change muK (a*b+layerLCM d^8) = _ * muK (a*b) at h
  rw [h]
  by_cases hs : Squarefree (a*b)
  · have hc := isRelPrime_iff_isCoprime.mp (squarefree_mul_iff.mp hs).1
    rw [← muK_mul_coprime hc, ite_eq_left hs, mul_one]
    have htwo : muK (a*b) ^ 2 = 1 := by
      simp [muK,hs]
      exact neg_one_pow_eq_or ..
    linear_combination oddLayerSign (2*d+1)*htwo
  · simp [muK_of_not_squarefree hs,hs]

end SuperPolyChar2.Part43g
