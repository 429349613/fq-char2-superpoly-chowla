import SuperPolyChar2.Part62Cells

/-!
# Repeated factors in a denominator times the short multiplier

Use the original joint square-divisor estimate with a constant second
factor. Multiplication by a fixed monic polynomial preserves injectivity.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter Part46f Part46h1 Part59 Char2Chowla.Part27a1
open scoped Classical Topology

private theorem badY_inject (n v : ℕ) {D : Pol} (hm : D.Monic) :
    (badY n v D).card ≤ (badMultipliers K (50*n) (v+D.natDegree) 0).card := by
  refine card_le_card_of_injOn (fun Y : Pol => (Y*D,(1:Pol))) ?_ ?_
  · intro Y hy
    obtain ⟨hY, hr⟩ := mem_filter.mp hy
    obtain ⟨hmon,hdeg⟩ := mem_monic_layer.mp hY
    apply mem_coe.mpr
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact mem_monic_layer.mpr ⟨hmon.mul hm, by rw [hmon.natDegree_mul hm,hdeg]⟩
    · exact mem_monic_layer.mpr ⟨monic_one,natDegree_one⟩
    · change 50*n < 1000*(rho (Y*D) + rho (1:Pol))
      omega
  · intro Y _ Z _ eq
    exact mul_right_cancel₀ hm.ne_zero (congrArg Prod.fst eq)

private theorem badY_scaled (n v : ℕ) {D : Pol} (hm : D.Monic) :
    (badY n v D).card * 2^(50*n/3000+1) ≤ (v+D.natDegree+1)*2^(v+D.natDegree) := by
  have hq : qK K = 2 := by simp [qK,K,ZMod.card]
  have h := badMultipliers_card_nat K (50*n) (v+D.natDegree) 0
  rw [hq,zero_add,mul_one,add_zero] at h
  exact (Nat.mul_le_mul_right _ (badY_inject n v hm)).trans h

/-- The squarefull tail retains an exponential saving after the extra
degree of the short multiplier and the polynomial counting factor. -/
theorem badY_card : ∀ᶠ n : ℕ in atTop, ∀ (v : ℕ) (D : Pol),
    v ≤ n → D.Monic → 100000*D.natDegree ≤ n →
    ((badY n v D).card:ℝ) ≤ (2:ℝ)^v / (2:ℝ)^(n/100) := by
  filter_upwards [exp_pay 2 999] with n pay
  intro v D hv hm hd
  have poly : v+D.natDegree+1 ≤ 2^(n/1000) := by
    have h : (n+1)^2 ≤ 2^(n/1000) := by exact_mod_cast pay
    have hle : v+D.natDegree+1 ≤ (n+1)^2 := by
      have hdn : D.natDegree ≤ n := by omega
      nlinarith
    exact hle.trans h
  have bound : (badY n v D).card * 2^(n/100) ≤ 2^v := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (by decide : 0<2) (50*n/3000+1))
    calc
      _ = (badY n v D).card * 2^(50*n/3000+1) * 2^(n/100) := by ring
      _ ≤ (2^(n/1000) * 2^(v+D.natDegree)) * 2^(n/100) :=
        Nat.mul_le_mul_right _ ((badY_scaled n v hm).trans (Nat.mul_le_mul_right _ poly))
      _ ≤ _ := by
        rw [←pow_add,←pow_add,←pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast bound

end SuperPolyChar2.Part62
