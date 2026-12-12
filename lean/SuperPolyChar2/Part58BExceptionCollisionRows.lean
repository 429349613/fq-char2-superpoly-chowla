import SuperPolyChar2.Part58BExceptionCollisionMargin
import SuperPolyChar2.Part58BExceptionAssembly

/-! # Part 58B: collision bound on the actual residual square screen -/

namespace SuperPolyChar2.Part58B.Collision
open Polynomial Finset Filter Part58 Part58BExceptionWronskian Part58BExceptions
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part36b1b Part46f
open scoped Classical
noncomputable section

private theorem mono {p : R} (hp : p ≠ 0) : p.Monic := by
  have hx : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact (hx p.leadingCoeff).resolve_left (leadingCoeff_ne_zero.mpr hp)

private theorem monics_spec {K : Type*} [Field K] [Fintype K] {a : K[X]} {m : ℕ}
    (ha : a ∈ monics K m) : a.Monic ∧ a.natDegree = m := by
  simpa [monics, MonicDegK] using ha

private def Ds (H h₀ : R) (m : ℕ) : Finset R :=
  (layer (ZMod 2) true (m - h₀.natDegree)).filter fun D =>
    IsCoprime H D ∧ Squarefree (h₀ * D) ∧ (h₀ * D).natDegree = m

private def triples (H h₀ g D : R) (i ℓ k A : ℕ) : Finset (R × R × R × R) :=
  ((layer (ZMod 2) true ℓ) ×ˢ (layer (ZMod 2) true i)).biUnion fun x =>
    (monicDegLeFinsetK (ZMod 2) k).biUnion fun V =>
      let d := g ^ 2 * (h₀ * D)
      (rows A H d (h₀ * D) x V).image fun a => (a, x.2, (a * x.2 + H) / d, d)

private def family (H : R) (n i j ℓ s : ℕ) : Finset (R × R × R × R) :=
  (monicDegLeFinsetK (ZMod 2) 2).biUnion fun h₀ =>
    (layer (ZMod 2) true s).biUnion fun g =>
      (Ds H h₀ (j-2*s)).biUnion fun D =>
        triples H h₀ g D i ℓ (((n-i+(j-2*s))/2)-2*ℓ) (n-i)

private theorem split_modulus {M H : R} (h0 : H ≠ 0) (hh : H.natDegree ≤ 2)
    (hs : Squarefree M) :
    ∃ h₀ ∈ monicDegLeFinsetK (ZMod 2) 2, ∃ D ∈ Ds H h₀ M.natDegree, M = h₀ * D := by
  let h₀ := gcd M H
  have hh₀ : h₀ ∣ H := gcd_dvd_right M H
  have hne := ne_zero_of_dvd_ne_zero h0 hh₀
  obtain ⟨D, hD⟩ := gcd_dvd_left M H
  change M = h₀ * D at hD
  have hs' : Squarefree (h₀ * D) := hD ▸ hs
  have hdne : D ≠ 0 := right_ne_zero_of_mul hs'.ne_zero
  have hc : IsCoprime H D := by
    apply isRelPrime_iff_isCoprime.mp
    intro p hp hd
    have hpM : p ∣ M := hD.symm ▸ dvd_mul_of_dvd_right hd h₀
    exact (squarefree_mul_iff.mp hs').1 (dvd_gcd hpM hp) hd
  have hdeg : D.natDegree = M.natDegree - h₀.natDegree := by
    rw [hD, natDegree_mul hne hdne, Nat.add_sub_cancel_left]
  refine ⟨h₀, mem_monicDegLeFinsetK.mpr ⟨mono hne, (natDegree_le_of_dvd hh₀ h0).trans hh⟩,
    D, mem_filter.mpr ⟨Part58BExceptionWronskian.mem_top.mpr ⟨mono hdne, hdeg⟩,
      hc, hs', congrArg natDegree hD.symm⟩, hD⟩

private theorem remove_g {P g M b H a : R} (hp : Irreducible P)
    (hnd : ¬ P ∣ b * (g ^ 2 * M) * H) (hw : W (g ^ 2 * M) a ≠ 0)
    (hd : P ^ 2 ∣ W (g ^ 2 * M) a) :
    ∃ V : R, V ≠ 0 ∧ W M a = P ^ 2 * V ∧
      2 * P.natDegree + V.natDegree ≤ (a.natDegree + M.natDegree) / 2 := by
  rw [W_sq_mul] at hw hd
  have hg : ¬P ∣ g := fun hpg =>
    hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (hpg.trans (dvd_pow_self g (by decide : 2 ≠ 0))) _) _) _)
  have hcop : IsCoprime (P^2) g := (hp.coprime_iff_not_dvd.mpr hg).pow_left
  obtain ⟨V,hV⟩ := hcop.dvd_of_dvd_mul_left hd
  have hvn : V ≠ 0 := right_ne_zero_of_mul (show P ^ 2 * V ≠ 0 from
    hV ▸ right_ne_zero_of_mul hw)
  have hdeg := natDegree_derivative_le (M * a)
  rw [← W_sq, hV, natDegree_pow, natDegree_mul (pow_ne_zero _ hp.ne_zero) hvn,
    natDegree_pow] at hdeg
  have hl := natDegree_mul_le (p := M) (q := a)
  exact ⟨V,hvn,hV,by omega⟩

/-- No prime-square witness need be chosen canonically. Every actual row
is an image of some tuple; hence the union bound is in the safe direction. -/
private theorem coverage_row {H : R} {n i j ℓ s : ℕ} (h0 : H ≠ 0) (hh : H.natDegree ≤ 2)
    {r : R × R × R × R} (hr : r ∈ squareRows H n i j ℓ s) :
    2*s ≤ j ∧ 2*ℓ ≤ (n-i+(j-2*s))/2 ∧ r ∈ family H n i j ℓ s := by
  obtain ⟨a,b,c,d⟩ := r
  simp only [squareRows, mem_filter, mem_product] at hr
  obtain ⟨⟨ha,hb,_,hd⟩,he,_,hw,_,⟨g,M,hg,hgs,hs,hdg⟩,P,hp,hir,hℓ,hnd,hdv⟩ := hr
  obtain ⟨ha,ha'⟩ := monics_spec ha
  obtain ⟨hd,hd'⟩ := monics_spec hd
  subst d
  rw [natDegree_mul (pow_ne_zero 2 hg.ne_zero) hs.ne_zero, natDegree_pow, hgs] at hd'
  have hM : M.natDegree = j - 2*s := by omega
  obtain ⟨V,hvn,hW,hdeg⟩ := remove_g hir hnd hw hdv
  rw [hℓ,ha',hM] at hdeg
  obtain ⟨h₀,hm,D,hmD,hfac⟩ := split_modulus h0 hh hs
  rw [hM] at hmD
  refine ⟨by omega, by omega, mem_biUnion.mpr ⟨h₀,hm,mem_biUnion.mpr
    ⟨g,Part58BExceptionWronskian.mem_top.mpr ⟨hg,hgs⟩,mem_biUnion.mpr
    ⟨D,hmD,mem_biUnion.mpr ⟨(P,b),mem_product.mpr
    ⟨Part58BExceptionWronskian.mem_top.mpr ⟨hp,hℓ⟩,
      Part58BExceptionWronskian.mem_top.mpr (monics_spec hb)⟩,
    mem_biUnion.mpr ⟨V,mem_monicDegLeFinsetK.mpr ⟨mono hvn,by omega⟩,
      mem_image.mpr ⟨a,?_,?_⟩⟩⟩⟩⟩⟩⟩
  · rw [← hfac]
    exact mem_filter.mpr ⟨Part58BExceptionWronskian.mem_top.mpr ⟨ha,ha'⟩,
      hW, ⟨c,he.trans (mul_comm _ _)⟩⟩
  · dsimp only
    rw [← hfac, he, mul_comm c, mul_div_cancel_left₀ _ hd.ne_zero]

private theorem union_cost {α β : Type*} [DecidableEq β] {A : Finset α} {B : α → Finset β}
    {f : α → ℝ} (hf : ∀ a ∈ A, ((B a).card : ℝ) ≤ f a) :
    ((A.biUnion B).card : ℝ) ≤ ∑ a ∈ A, f a := by
  refine le_trans (Nat.cast_le.mpr (show (A.biUnion B).card ≤ ∑ a ∈ A, (B a).card from card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  exact sum_le_sum hf

private theorem sum_rows (H h₀ : R) (A m ℓ i k s : ℕ) :
    (((layer (ZMod 2) true s).biUnion fun g =>
      (Ds H h₀ m).biUnion fun D => triples H h₀ g D i ℓ k A).card : ℝ) ≤
      ∑ g ∈ layer (ZMod 2) true s, ∑ D ∈ Ds H h₀ m,
        ∑ x ∈ (layer (ZMod 2) true ℓ) ×ˢ (layer (ZMod 2) true i),
          ∑ V ∈ monicDegLeFinsetK (ZMod 2) k,
            ((rows A H (g ^ 2 * (h₀ * D)) (h₀ * D) x V).card : ℝ) := by
  refine union_cost fun g _ => union_cost fun D _ => ?_
  unfold triples
  refine union_cost fun x _ => union_cost fun V _ => ?_
  exact Nat.cast_le.mpr card_image_le

private theorem eight (e : ℝ) :
    ((monicDegLeFinsetK (ZMod 2) 2).card : ℝ) * (2 : ℝ)^(e - 3) ≤ (2 : ℝ)^e := by
  have hc := Part47e.small_moduli_count (K := ZMod 2) 2
  simp only [qK, ZMod.card, Nat.cast_ofNat] at hc
  have hh : ((monicDegLeFinsetK (ZMod 2) 2).card : ℝ) ≤ (2 : ℝ)^(3 : ℝ) := by
    norm_num at hc ⊢
    exact hc
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (2 : ℝ)^(e - 3))).trans_eq ?_
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show 3 + (e - 3) = e by ring]

/-- The collision component of SixBounds on the original squareRows.
All witnesses, including all common factors of the shift, are summed here. -/
theorem squareRows_collision {H : R} (h0 : H ≠ 0) (hh : H.natDegree ≤ 2) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≤ n, ∀ j ≤ n, ∀ ℓ ≤ n, ∀ s ≤ n, squareRange n i j ℓ s →
    ((↑(n-i-j : ℕ) : ℝ) / 2 - 2*ℓ + s < 0) →
    ((squareRows H n i j ℓ s).card : ℝ) / 2^n ≤
      2^(Part58BExceptionCoverage.energy (j-i : ℕ) ℓ (n-i-j : ℕ) s + (n : ℝ)/1000) := by
  filter_upwards [normalized_rows 5] with n hnorm
  intro i hi j hj ℓ hℓ s _ hr hside
  obtain ⟨hij,_,hij',_,_⟩ := hr
  rcases (squareRows H n i j ℓ s).eq_empty_or_nonempty with he | ⟨r,hmem⟩
  · rw [he,card_empty, Nat.cast_zero,zero_div]
    positivity
  obtain ⟨hs, hx, _⟩ := coverage_row h0 hh hmem
  have hjn : j ≤ n-i := by omega
  rw [Nat.cast_sub hjn, Nat.cast_sub hi] at hside
  rw [Nat.cast_sub hij, Nat.cast_sub hjn, Nat.cast_sub hi]
  let e := Part58BExceptionCoverage.energy ((j : ℝ)-i) ℓ ((n : ℝ)-i-j) s + (n : ℝ)/1000
  have hsub : squareRows H n i j ℓ s ⊆ family H n i j ℓ s :=
    fun _ hr' => (coverage_row h0 hh hr').2.2
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub))
    (by positivity : 0 < (2 : ℝ)^n).le).trans ?_
  unfold family
  have hpos : 0 < (2 : ℝ)^n := by positivity
  rw [div_le_iff₀ hpos]
  refine le_trans (union_cost (f := fun _ => 2^(e-3) * 2^n) ?_) ?_
  · intro h₀ _
    refine (sum_rows H h₀ (n-i) (j-2*s) ℓ i (((n-i+(j-2*s))/2)-2*ℓ) s).trans ?_
    apply (div_le_iff₀ hpos).mp
    apply hnorm i j ℓ s (n-i) (j-2*s) (j-2*s-h₀.natDegree) (((n-i+(j-2*s))/2)-2*ℓ)
      _ _ _ _ (fun _ => Ds H h₀ (j-2*s)) H (fun g D => g ^ 2 * (h₀ * D)) (fun _ D => h₀ * D)
      (by omega) (by omega) (by omega) (by omega) (by omega) hside.le (by omega) (by omega)
    · exact fun _ hg => Part58BExceptionWronskian.mem_top.mp hg
    · intro _ _ D hD
      obtain ⟨hl,hc,hf,_⟩ := mem_filter.mp hD
      obtain ⟨hd,hd'⟩ := Part58BExceptionWronskian.mem_top.mp hl
      exact ⟨hd,hd',hc,dvd_mul_left _ _,hf⟩
    · intro _ _ D hD
      exact ⟨dvd_mul_of_dvd_right (dvd_mul_left _ _) _, (mem_filter.mp hD).2.2.2⟩
    · exact fun _ hp => Part58BExceptionWronskian.mem_top.mp hp
    · exact fun _ hb => Part58BExceptionWronskian.mem_top.mp hb
    · exact fun _ hv => mem_monicDegLeFinsetK.mp hv
  · rw [sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (eight e) hpos.le

end
end SuperPolyChar2.Part58B.Collision
#print axioms SuperPolyChar2.Part58B.Collision.squareRows_collision
