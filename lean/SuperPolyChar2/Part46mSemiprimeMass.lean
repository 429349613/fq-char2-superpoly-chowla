import SuperPolyChar2.Part32c1DirSelectionAndMertens
import SuperPolyChar2.Part46dSemiprimeStrip

/-! # The semiprime degree mass at the one-third boundary -/

namespace SuperPolyChar2.Part46m
open Finset Char2Chowla.Part27a1
open scoped Classical

/-- Sum over the smaller degree. In even total degree the central layer is
included in full, which is safe also for repeated irreducibles. -/
theorem semiprime_harmonic {n z : ℕ} (hz : 1≤z) (hzn : 2*z≤n) :
    ∑ d ∈ Icc z (n/2), (n:ℝ)/((d:ℝ)*(n-d:ℕ)) ≤
      Real.log (((n-z:ℕ):ℝ)/z) + 2/(z:ℝ) := by
  have dz (d : ℕ) (hd : d ∈ Icc z (n/2)) : d ≤ n ∧ 0<d ∧ 0<n-d := by
    obtain ⟨a,b⟩ := mem_Icc.mp hd
    omega
  have term (d : ℕ) (hd : d ∈ Icc z (n/2)) :
      (n:ℝ)/((d:ℝ)*(n-d:ℕ)) = 1/(d:ℝ)+1/((n-d:ℕ):ℝ) := by
    obtain ⟨h₁,h₂,h₃⟩ := dz d hd
    have : ((n-d:ℕ):ℝ)+(d:ℝ)=n := by exact_mod_cast (Nat.sub_add_cancel h₁)
    field_simp
    linarith
  have reflection :
      ∑ d ∈ Icc z (n/2), 1/((n-d:ℕ):ℝ) =
        ∑ j ∈ Icc (n-n/2) (n-z), 1/(j:ℝ) := by
    refine sum_bij (fun d _ => n-d) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro d hd
      obtain ⟨a,b⟩ := mem_Icc.mp hd
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro d hd k hk he
      obtain ⟨a,b⟩ := mem_Icc.mp hd
      obtain ⟨c,e⟩ := mem_Icc.mp hk
      omega
    · intro j hj
      obtain ⟨a,b⟩ := mem_Icc.mp hj
      exact ⟨n-j,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  rw [sum_congr rfl term,sum_add_distrib,reflection]
  have first := Part32c.sum_inv_Icc_le_log hz (by omega : z≤n/2)
  have second := Part32c.sum_inv_Icc_le_log (by omega : 1≤n-n/2) (by omega : n-n/2≤n-z)
  have z0 : (0:ℝ)<z := by exact_mod_cast (by omega : 0<z)
  have bot : (0:ℝ)<((n-n/2:ℕ):ℝ) := by exact_mod_cast (by omega : 0<n-n/2)
  have top : (0:ℝ)<((n-z:ℕ):ℝ) := by exact_mod_cast (by omega : 0<n-z)
  have mid : (0:ℝ)<((n/2:ℕ):ℝ) := by exact_mod_cast (by omega : 0<n/2)
  have hm : ((n/2:ℕ):ℝ) ≤ ((n-n/2:ℕ):ℝ) := by exact_mod_cast (by omega : n/2≤n-n/2)
  have hz' : (z:ℝ) ≤ ((n-n/2:ℕ):ℝ) := by exact_mod_cast (by omega : z≤n-n/2)
  have hlog := Real.log_le_log mid hm
  have hf := one_div_le_one_div_of_le z0 hz'
  rw [Real.log_div mid.ne' z0.ne'] at first
  rw [Real.log_div top.ne' bot.ne'] at second
  rw [Real.log_div top.ne' z0.ne']
  simp only [div_eq_mul_inv,one_mul] at first second hf ⊢
  linarith only [first,second,hlog,hf]

variable (K : Type*) [Field K] [Fintype K] [CharP K 2]

/-- The total number of ordered pairs with the smaller degree first,
in the q^n/n normalization. The leading logarithm approaches log 2 as
z/n approaches one third. -/
theorem semiprime_mass {n z : ℕ} (hz : 1≤z) (hzn : 2*z≤n) :
    (n:ℝ)* (∑ d ∈ Icc z (n/2), (Iq K d:ℝ)*Iq K (n-d))/(qK K:ℝ)^n ≤
      Real.log (((n-z:ℕ):ℝ)/z) + 2/(z:ℝ) := by
  rw [mul_sum, div_eq_mul_inv, sum_mul]
  apply (sum_le_sum ?_).trans (semiprime_harmonic hz hzn)
  intro d hd
  obtain ⟨lo,hi⟩ := mem_Icc.mp hd
  have d0 : 0<d := by omega
  have e0 : 0<n-d := by omega
  have hdq := Iq_upper_bound (K:=K) d0
  have heq := Iq_upper_bound (K:=K) e0
  have pair := Nat.mul_le_mul hdq heq
  rw [← pow_add,Nat.add_sub_of_le (by omega : d≤n)] at pair
  have pd : 0<(d:ℝ) := by exact_mod_cast d0
  have pe : 0<((n-d:ℕ):ℝ) := by exact_mod_cast e0
  rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos (qK_cast_pos (K:=K)) n) (mul_pos pd pe)]
  have H : ((d:ℝ)*Iq K d)*(((n-d:ℕ):ℝ)*Iq K (n-d)) ≤ (qK K:ℝ)^n := by exact_mod_cast pair
  linarith only [mul_le_mul_of_nonneg_left H (Nat.cast_nonneg n)]

end SuperPolyChar2.Part46m
