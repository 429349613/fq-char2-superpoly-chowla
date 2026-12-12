import SuperPolyChar2.Part62Schedule

/-!
# Signed marked sieve at the upper degree endpoint

Each mark is counted once for each distinct prime divisor, regardless of
its multiplicity. After splitting both degrees the only remaining costs
are the numbers of degrees of the mark and of the small divisor.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Filter UniqueFactorizationMonoid
open Part46a Part46b Part46d Part46f Part46h1 Part47d Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section
open Part46i Part47a Char2Chowla.Part27b2A

local instance markedDecidableEqK : DecidableEq K := fun a b => Classical.propDecidable (a = b)

private theorem band_degrees (F : Pol) (hF : F.Monic) (lo hi : ℕ)
    (w : Pol → ℝ) :
    (∑ P ∈ band lo hi F, w (F/P)) =
      ∑ D ∈ Icc lo hi, ∑ P ∈ monicIrredFinsetK K D, if P ∣ F then w (F /ₘ P) else 0 := by
  have maps (P : Pol) (hp : P ∈ band lo hi F) : P.natDegree ∈ Icc lo hi :=
    mem_Icc.mpr (mem_filter.mp hp).2
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro D hD
  rw [← sum_filter]
  have he : (band lo hi F).filter (fun P => P.natDegree = D) =
      (monicIrredFinsetK K D).filter (fun P => P ∣ F) := by
    ext P
    simp only [band, mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_normalizedFactors_iff hF.ne_zero, mem_monicIrredFinsetK_iff]
    obtain ⟨hl,hu⟩ := mem_Icc.mp hD
    aesop
  rw [he]
  apply sum_congr rfl
  intro P hP
  rw [divByMonic_eq_div _ (mem_monicIrredFinsetK_iff.mp (mem_filter.mp hP).1).1]

private theorem marked_cost {n a b m : ℕ} (hn : 28 ≤ n) (ha : a ≤ n) (hb : b ≤ n)
    (hm : m ≤ n) (hs : ((2:ℝ)^m)⁻¹ ≤ ((n:ℝ)^12)⁻¹) :
    (a:ℝ)*b*(28*(n:ℝ)^3*(2:ℝ)^(n-m)) ≤ (2:ℝ)^n/(n:ℝ)^6 := by
  have h28 : (28:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := by linarith
  have hpow : (2:ℝ)^(n-m) ≤ (2:ℝ)^n*((n:ℝ)^12)⁻¹ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 2^n))
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← pow_add, Nat.sub_add_cancel hm]
  calc
    _ ≤ (n:ℝ)*n*(28*(n:ℝ)^3*((2:ℝ)^n*((n:ℝ)^12)⁻¹)) := by gcongr
    _ = 28/(n:ℝ)*((2:ℝ)^n/(n:ℝ)^6) := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one h0).mpr h28)

/-- The signed marked Bonferroni sum with all prime marks between
the third-degree cutoff and the edge of the balanced strip. -/
theorem outer_marked {h : Pol} (hh : h ≠ 0) (hdeg : h.natDegree ≤ 2) :
    ∀ᶠ n : ℕ in atTop, ∀ f : Pol → ℤ, SignFn f →
      |∑ F ∈ monics K n,
        (∑ P ∈ band (third n) (edge n) F, roughWeight K (cut n) (depth n) (F/P)) *
          (f (F+h):ℝ)| ≤ (2:ℝ)^n/(n:ℝ)^6 := by
  filter_upwards [range_data,Part49d.averaged_typeI hh] with n hr bri
  intro f hf
  have hn := hr.big
  have hx : h.natDegree < n := by omega
  have hmark := hr.mark
  have hlen := hr.len
  have hsmall := Nat.mul_le_mul_left (depth n) hr.mid.le
  have rows (D : ℕ) (hD : D ∈ Icc (third n) (edge n)) (l : ℕ)
      (hl : l ∈ range (depth n * cut n + 1)) :
      |∑ P ∈ monicIrredFinsetK K D, ∑ d ∈ Part49c.smallModuli K (cut n) (depth n) l,
        Part49c.smallSign d * (progressionSum n (P*d) h f:ℝ)| ≤
          28*(n:ℝ)^3*(qK K:ℝ)^(n-Part49c.bvMargin (qK K) n) := by
    have hi := (mem_Icc.mp hD).2
    have hdl := mem_range.mp hl
    apply bri D l (by omega) (by omega) _ _ _ _ f hf
    · intro d hd
      have hprop := Part49c.small_modulus_properties hd
      exact mem_monic_layer.mpr ⟨hprop.1,hprop.2.2.1⟩
    · exact fun d _ => (Part49c.smallSign_abs d).le
  have hs := Part49c.marked_layers_bound f hx (cut n) (depth n) (third n) (edge n) rows
  have hc : (Icc (third n) (edge n)).card ≤ n := by
    rw [Nat.card_Icc]
    have := hr.short.trans hr.side
    omega
  have hbudget := marked_cost (n:=n) (by omega) hc (show depth n * cut n + 1 ≤ n by omega)
    (show Part49c.bvMargin (qK K) n ≤ n by omega)
    (by
      simpa only [show qK K = 2 by decide, Nat.cast_ofNat] using
        Part49c.margin_saving (two_le_qK (K:=K)) (by omega : 0 < n))
  apply le_trans _ hbudget
  push_cast
  rw [sum_comm (s:=Icc (third n) (edge n)) (t:=monics K n)] at hs
  have he (F) (hF : F ∈ monics K n) :=
    band_degrees F (mem_monic_layer.mp hF).1 (third n) (edge n) (roughWeight K (cut n) (depth n))
  have he' (F) (hF : F ∈ monics K n) := congrArg (fun x : ℝ => x * (f (F+h):ℝ)) (he F hF)
  rw [sum_congr rfl he']
  simp_rw [sum_mul]
  simpa only [show qK K = 2 by decide, Nat.cast_ofNat, sum_mul] using hs

end
end SuperPolyChar2.Part62
