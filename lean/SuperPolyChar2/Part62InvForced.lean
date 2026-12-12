import SuperPolyChar2.Part62Inv

/-! # Inverse sums with a forced divisor

A monic divisor prime to the modulus is removed by an exact change of
variables. Its inverse scales the phase numerator by a unit, preserving
the available common-divisor bound.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter Part46f Part46h1
open scoped Classical Topology
noncomputable section

private theorem inv_forced_gcd {M L : Pol} (hm : M.Monic) (hl : IsCoprime L M) (C : Pol) :
    (gcd (C * modInv L M) M).natDegree ≤ (gcd C M).natDegree := by
  have hu : IsUnit (AdjoinRoot.mk M (modInv L M)) :=
    isUnit_iff_dvd_one.mpr ⟨AdjoinRoot.mk M L, by rw [mul_comm, modInv_mk hm hl]⟩
  have hcop := (Part46l4.unit_mk_iff M (modInv L M)).mp hu
  have hd := gcd_dvd_right (C * modInv L M) M
  apply natDegree_le_of_dvd _ (gcd_ne_zero_of_right hm.ne_zero)
  exact dvd_gcd ((hcop.symm.of_isCoprime_of_dvd_left hd).dvd_of_dvd_mul_right
    (gcd_dvd_left _ _)) hd

private theorem inv_forced_phase {M L x : Pol} (hm : M.Monic)
    (hl : IsCoprime L M) (hx : IsCoprime x M) (C : Pol) :
    invSign M C (L*x) = invSign M (C*modInv L M) x := by
  have hprod := hl.mul_left hx
  have e : AdjoinRoot.mk M (modInv (L*x) M) =
      AdjoinRoot.mk M (modInv L M * modInv x M) := by
    apply ((Part46l4.unit_mk_iff M (L*x)).mpr hprod).mul_left_cancel
    rw [modInv_mk hm hprod, map_mul, map_mul, mul_mul_mul_comm,
      modInv_mk hm hl, modInv_mk hm hx, one_mul]
  rw [invSign, invSign, map_mul, e, ←map_mul, mul_assoc]

/-- Exact removal of a prescribed monic divisor. The quotient is free to
share further prime factors with that divisor. -/
theorem inverse_forced_eq {M L : Pol} (hm : M.Monic) (hL : L.Monic)
    (hl : IsCoprime L M) (C : Pol) {u : ℕ} (hu : L.natDegree ≤ u) :
    (∑ x ∈ monics K u, if L ∣ x ∧ IsCoprime x M then invSign M C x else 0) =
      ∑ z ∈ monics K (u-L.natDegree),
        if IsCoprime z M then invSign M (C*modInv L M) z else 0 := by
  have seteq : ((monics K u).filter (fun x => L ∣ x ∧ IsCoprime x M)) =
      ((monics K (u-L.natDegree)).filter (fun z => IsCoprime z M)).image (fun z => L*z) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hv,ht,hcop⟩ := mem_filter.mp hx
      obtain ⟨z,rfl⟩ := ht
      obtain ⟨hmul,hd⟩ := mem_monic_layer.mp hv
      have hz : z.Monic := hL.of_mul_monic_left hmul
      rw [hL.natDegree_mul hz] at hd
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_monic_layer.mpr ⟨hz,by omega⟩,
        hcop.of_isCoprime_of_dvd_left (dvd_mul_left _ _)⟩,rfl⟩
    · intro hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨hv,hcop⟩ := mem_filter.mp hz
      obtain ⟨hzm,hd⟩ := mem_monic_layer.mp hv
      exact mem_filter.mpr ⟨mem_monic_layer.mpr ⟨hL.mul hzm,
        by rw [hL.natDegree_mul hzm]; omega⟩, dvd_mul_right _ _, hl.mul_left hcop⟩
  rw [←sum_filter, ←sum_filter, seteq, sum_image (fun _ _ _ _ h => mul_left_cancel₀ hL.ne_zero h)]
  exact sum_congr rfl fun z hz => inv_forced_phase hm hl (mem_filter.mp hz).2 C

/-- Uniform estimate with a forced monic divisor. Divisors of excessive
degree or sharing a prime with the modulus give empty sums. -/
theorem inverse_forced_bound :
    ∀ᶠ n : ℕ in atTop, ∀ (M C L : Pol) (u : ℕ), M.Monic → L.Monic →
      48*n ≤ 100*M.natDegree → 100*M.natDegree ≤ 52*n →
      20*Part59.rho M ≤ n → 100*(gcd C M).natDegree ≤ n → u ≤ 52*n/100 →
      |∑ x ∈ monics K u, if L ∣ x ∧ IsCoprime x M then invSign M C x else 0| ≤
        (2:ℝ)^(n/3) := by
  filter_upwards [inverse_box_bound] with n h
  intro M C L u hm hL hlo hhi hr hg hu
  by_cases ok : IsCoprime L M ∧ L.natDegree ≤ u
  · rw [inverse_forced_eq hm hL ok.1 C ok.2]
    have hd := inv_forced_gcd hm ok.1 C
    exact h M (C*modInv L M) (u-L.natDegree) hm hlo hhi hr
      ((Nat.mul_le_mul_left 100 hd).trans hg) ((Nat.sub_le _ _).trans hu)
  · rw [sum_eq_zero, abs_zero]
    · positivity
    intro x hx
    rw [ite_eq_right]
    rintro ⟨hd,hxM⟩
    obtain ⟨hxm,hdx⟩ := mem_monic_layer.mp hx
    exact ok ⟨hxM.of_isCoprime_of_dvd_left hd, (natDegree_le_of_dvd hd hxm.ne_zero).trans_eq hdx⟩

end
end SuperPolyChar2.Part62
