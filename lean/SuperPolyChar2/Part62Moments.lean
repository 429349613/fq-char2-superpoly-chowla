import SuperPolyChar2.Part62MarkRows
import SuperPolyChar2.Part62ZeroCoeff

/-! # Polynomial moments of the complete monic divisor count -/

namespace SuperPolyChar2.Part62
open Polynomial Finset Part46f Part46h1 Part36b1b Char2Chowla.Part27a1
open scoped Classical
noncomputable section

theorem sign_abs {f : Pol → ℤ} (hf : SignFn f) (F : Pol) : |(f F:ℝ)| ≤ 1 := by
  exact_mod_cast mark_sign_bound hf F

theorem one_le_divs {F : Pol} (hm : F.Monic) : 1 ≤ divs F := by
  have h : (1:Pol) ∈ monicDivisorsK F :=
    (mem_monicDivisorsK hm.ne_zero).mpr ⟨monic_one, one_dvd _⟩
  unfold divs
  exact_mod_cast (show 1 ≤ (monicDivisorsK F).card from card_pos.mpr ⟨1,h⟩)

theorem mono_binary {F : Pol} (hf : F ≠ 0) : F.Monic := by
  have hx : ∀ x : K, x = 0 ∨ x = 1 := by decide
  exact (hx F.leadingCoeff).resolve_left (leadingCoeff_ne_zero.mpr hf)

theorem divs_nonneg (F : Pol) : 0 ≤ divs F := by unfold divs; positivity

theorem divs_mul_le {F G : Pol} (hf : F.Monic) (hg : G.Monic) :
    divs (F*G) ≤ divs F * divs G := by
  have sub : monicDivisorsK (F*G) ⊆
      ((monicDivisorsK F) ×ˢ (monicDivisorsK G)).image (fun p => p.1*p.2) := by
    intro B hb
    have hd := ((mem_monicDivisorsK (hf.mul hg).ne_zero).mp hb).2
    obtain ⟨a,b,ha,hb',hab⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have ha₁ : a ∈ monicDivisorsK F := (mem_monicDivisorsK hf.ne_zero).mpr
      ⟨mono_binary (ne_zero_of_dvd_ne_zero hf.ne_zero ha),ha⟩
    have hb₁ : b ∈ monicDivisorsK G := (mem_monicDivisorsK hg.ne_zero).mpr
      ⟨mono_binary (ne_zero_of_dvd_ne_zero hg.ne_zero hb'),hb'⟩
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha₁,hb₁⟩,hab.symm⟩
  have h := (card_le_card sub).trans card_image_le
  rw [card_product] at h
  unfold divs
  exact_mod_cast h

private theorem moment_pointwise {n : ℕ} {F : Pol} (hf : F ∈ monics K n) (a : ℕ) :
    divs F ^ (a+1) ≤ ∑ j ∈ range (n+1),
      markLong j (fun X => divs X ^ a) (fun X => divs X ^ a) F := by
  obtain ⟨hm,hd⟩ := mem_monic_layer.mp hf
  have s : (∑ D ∈ monicDivisorsK F, divs D ^ a * divs (F/D)^a) =
      ∑ j ∈ range (n+1), markLong j (fun X => divs X ^ a) (fun X => divs X ^ a) F := by
    change (∑ D ∈ (monicDegLeFinsetK K F.natDegree).filter (· ∣ F),
      divs D ^ a * divs (F/D)^a) = _
    rw [hd, sum_filter,zero_sum_layers]
    simp only [markLong,sum_filter]
  rw [←s]
  calc
    _ = ∑ _D ∈ monicDivisorsK F, divs F^a := by
      rw [sum_const,nsmul_eq_mul,pow_succ,mul_comm]
      rfl
    _ ≤ _ := by
      apply sum_le_sum
      intro D hD
      obtain ⟨dm,C,hC⟩ := (mem_monicDivisorsK hm.ne_zero).mp hD
      have cm := Monic.of_mul_monic_left dm (hC ▸ hm)
      have q : F/D=C := by rw [hC,mul_div_cancel_left₀ _ dm.ne_zero]
      rw [q,hC,←mul_pow]
      exact pow_le_pow_left₀ (divs_nonneg _) (divs_mul_le dm cm) a

private theorem moment_row (n j a : ℕ) (hj : j ≤ n) :
    (∑ F ∈ monics K n, markLong j (fun A => divs A ^ a) (fun A => divs A ^ a) F) =
      (∑ A ∈ monics K j, divs A ^ a) * (∑ B ∈ monics K (n-j), divs B ^ a) := by
  rw [Finset.sum_mul]
  simpa only [mul_one,mul_sum] using
    (markLong_sum (Nat.add_sub_of_le hj) (fun A => divs A ^ a)
      (fun A => divs A ^ a) (fun _ => 1))

theorem divs_moment (n a : ℕ) : (∑ F ∈ monics K n, divs F ^ a) ≤
    (2:ℝ)^n * ((n:ℝ)+1)^(2^a-1) := by
  induction a generalizing n with
  | zero => simp [zero_monics_card]
  | succ a ih =>
    let k := 2^a-1
    calc
      _ ≤ ∑ F ∈ monics K n, ∑ j ∈ range (n+1),
          markLong j (fun X => divs X ^ a) (fun X => divs X ^ a) F :=
        sum_le_sum fun _ hF => moment_pointwise hF a
      _ = ∑ j ∈ range (n+1), ∑ F ∈ monics K n,
          markLong j (fun X => divs X ^ a) (fun X => divs X ^ a) F := sum_comm
      _ ≤ ∑ _j ∈ range (n+1), (2:ℝ)^n * ((n:ℝ)+1)^(k+k) := by
        apply sum_le_sum
        intro j hj
        have h : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [moment_row n j a h]
        have R (t : ℕ) (ht : t ≤ n) : (∑ F ∈ monics K t, divs F^a) ≤
            (2:ℝ)^t * ((n:ℝ)+1)^k := by
          refine (ih t).trans ?_
          dsimp only [k]
          gcongr
        apply (mul_le_mul (R j h) (R (n-j) (Nat.sub_le _ _))
          (sum_nonneg fun F _ => pow_nonneg (divs_nonneg F) a) (by positivity)).trans
        rw [mul_mul_mul_comm,←pow_add,Nat.add_sub_of_le h,←pow_add]
      _ = _ := by
        have h : 2^(a+1)-1=k+k+1 := by
          dsimp [k]
          rw [pow_succ]
          have : 0<2^a := by positivity
          omega
        rw [h,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,pow_succ _ (k+k)]
        ring

end
end SuperPolyChar2.Part62
