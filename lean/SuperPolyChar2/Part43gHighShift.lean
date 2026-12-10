import SuperPolyChar2.Part32aAxisFrobeniusAndXC
import Mathlib.Algebra.GCDMonoid.Finset

/-! # High polynomial shifts preserving the binary Möbius table up to one sign -/

namespace SuperPolyChar2.Part43g

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B
open scoped Classical

local notation "𝔽" => ZMod 2
local notation "A" => Polynomial 𝔽
attribute [local instance] fintypeMonicDegK

/-- The least common multiple of the monic binary degree-d layer. -/
noncomputable def layerLCM (d : ℕ) : A :=
  Finset.univ.lcm fun G : MonicDegK 𝔽 d => G.1

theorem dvd_layerLCM {d : ℕ} (G : MonicDegK 𝔽 d) : G.1 ∣ layerLCM d :=
  Finset.dvd_lcm (Finset.mem_univ G)

theorem layerLCM_monic (d : ℕ) : (layerLCM d).Monic := by
  have h : layerLCM d ≠ 0 := by
    unfold layerLCM
    rw [ne_eq, Finset.lcm_eq_zero_iff]
    rintro ⟨G,_,h0⟩
    exact G.2.1.ne_zero h0
  have hn := leadingCoeff_ne_zero.mpr h
  change (layerLCM d).leadingCoeff = 1
  generalize hv : (layerLCM d).leadingCoeff = v at *
  fin_cases v
  · exact (hn rfl).elim
  · rfl

private theorem numPsi_degree {E D : A} {m d : ℕ}
    (hE : E.natDegree = m) (hD : D.natDegree = d)
    (hEd : E.derivative.natDegree ≤ d-1) (hd : 1 ≤ d) (hm : d+1 ≤ m) :
    (numPsiK E D).natDegree + 2 ≤ 2*m+2*d := by
  have hDd : D.derivative.natDegree ≤ d-1 := hD ▸ natDegree_derivative_le D
  let S := E.derivative^2 + X*D.derivative^2
  let G := E*E.derivative + X*D*D.derivative
  have hx : (X:A).natDegree = 1 := natDegree_X
  have hS : S.natDegree ≤ 2*d-1 := by
    apply (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_pow_le.trans (by omega)
    · exact natDegree_mul_le.trans ((Nat.add_le_add_left natDegree_pow_le _).trans (by omega))
  have hXD : (X*D).natDegree ≤ 1+d := natDegree_mul_le.trans (by omega)
  have hG : G.natDegree ≤ m+d-1 := by
    apply (natDegree_add_le _ _).trans (max_le ?_ ?_) <;> exact natDegree_mul_le.trans (by omega)
  have hXS : (X*S).natDegree ≤ 2*d := natDegree_mul_le.trans (by omega)
  have hXE : (X*E).natDegree ≤ 1+m := natDegree_mul_le.trans (by omega)
  have hXEd : (X*E*E.derivative).natDegree ≤ m+d := natDegree_mul_le.trans (by omega)
  have hXEdD : (X*E*E.derivative*D).natDegree ≤ m+2*d := natDegree_mul_le.trans (by omega)
  have hnum : (numPsiK E D).natDegree ≤ m+3*d-1 := by
    change (X*S*G + X*E*E.derivative*D*D.derivative).natDegree ≤ _
    apply (natDegree_add_le _ _).trans (max_le ?_ ?_) <;> exact natDegree_mul_le.trans (by omega)
  omega

/-- The degree-dependent sign at infinity for a dominant square in the even coordinate. -/
noncomputable def largeSign (m : ℕ) : ℤ :=
  Char2Chowla.Part1.signZ2 (((2*m:ℕ) : ZMod 2) +
    (if cnConst (2*m) = 1 then trK (1:𝔽) else 0))

private theorem high_inf_sign {E D : A} {m d : ℕ} (hEm : E.Monic) (hDm : D.Monic)
    (hE : E.natDegree = m) (hD : D.natDegree = d)
    (hEd : E.derivative.natDegree ≤ d-1) (hd : 1 ≤ d) (hm : d+1 ≤ m) :
    infSignK E D = largeSign m := by
  have h0 : (E^2).natDegree = 2*m := by rw [hEm.natDegree_pow, hE]
  have h1 : (X*D^2).natDegree = 1+2*d := by
    rw [natDegree_mul X_ne_zero (hDm.pow 2).ne_zero, natDegree_X, hDm.natDegree_pow,hD]
  have hF : (E^2+X*D^2).natDegree = 2*m :=
    (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h0
  have hFn : E^2+X*D^2 ≠ 0 := by rintro h; rw [h,natDegree_zero] at hF; omega
  have hden : ((E^2+X*D^2)*D^2).natDegree = 2*m+2*d := by
    rw [natDegree_mul hFn (hDm.pow 2).ne_zero, hF,hDm.natDegree_pow,hD]
  have hz := resInfK_eq_zero_of_deg_le (N := numPsiK E D) (D := (E^2+X*D^2)*D^2)
    (by rw [hden]; exact numPsi_degree hE hD hEd hd hm)
  unfold infSignK largeSign
  dsimp only
  rw [hF,hz,map_zero, add_zero]

/-- The finite-place character is identical on a fourth-power shift divisible by the
odd Frobenius coordinate. The remaining multiplier depends only on the two degrees. -/
theorem fourth_power_shift {d : ℕ} (hd : 1 ≤ d) {E D H : A} (hE : E.natDegree ≤ d)
    (hDm : D.Monic) (hD : D.natDegree = d) (hH : H.Monic) (hdiv : D ∣ H) :
    muK ((E^2+X*D^2)+H^4) =
      (largeSign (2*H.natDegree) * oddInfSignK 𝔽 d) * muK (E^2+X*D^2) := by
  let U := E+H^2
  have hz : (2:A) = 0 := CharP.cast_eq_zero A 2
  have hrew : (E^2+X*D^2)+H^4 = U^2+X*D^2 := by
    dsimp [U]
    rw [add_sq,hz]
    ring
  have h01 := natDegree_le_of_dvd hdiv hH.ne_zero
  have hm : d+1 ≤ 2*H.natDegree := by omega
  have hH2 : (H^2).natDegree = 2*H.natDegree := hH.natDegree_pow 2
  have hU : U.natDegree = 2*H.natDegree :=
    (natDegree_add_eq_right_of_natDegree_lt (by omega)).trans hH2
  have hUm : U.Monic := (hH.pow 2).add_of_right (by
    rw [degree_eq_natDegree (hH.pow 2).ne_zero]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (by omega : E.natDegree < (H^2).natDegree)))
  have hUd : U.derivative = E.derivative := by
    simp [U, derivative_pow]
    exact Or.inl (Or.inl (CharP.cast_eq_zero _ 2))
  have hEd : U.derivative.natDegree ≤ d-1 := hUd ▸ (natDegree_derivative_le E).trans (by omega)
  obtain ⟨V,hV⟩ := pow_dvd_pow_of_dvd hdiv 2
  have hplus : IsCoprime U D ↔ IsCoprime E D := by
    dsimp [U]
    rw [hV, show D^2 * V = D*(D*V) by ring, IsCoprime.add_mul_left_left_iff]
  rw [hrew]
  by_cases hc : IsCoprime E D
  · obtain ⟨W,B,hB⟩ := (hc.pow_right : IsCoprime E (D^2))
    have hW : D^2 ∣ E*W-1 := ⟨-B, by linear_combination hB⟩
    have hUW : D^2 ∣ U*W-1 := by
      obtain ⟨w,hw⟩ := hW
      refine ⟨w+V*W,?_⟩
      dsimp [U]
      rw [add_mul,hV]
      linear_combination hw
    have hOdd := muK_frob_single_odd hd hE hDm hD hc hW
    have hF : (U^2+X*D^2).Monic := (hUm.pow 2).add_of_left (by
      rw [degree_eq_natDegree (hUm.pow 2).ne_zero,hUm.natDegree_pow,hU]
      apply degree_le_natDegree.trans_lt
      have ht : (X*D^2).natDegree ≤ 1+2*d := natDegree_mul_le.trans (by
        rw [natDegree_X,hDm.natDegree_pow,hD])
      exact WithBot.coe_lt_coe.mpr (by omega : (X*D^2).natDegree < 2*(2*H.natDegree)))
    have hEven := muK_eq_infSignK_mul_phiDFK (c := (1:𝔽)) one_ne_zero hDm
      (show D=C (1:𝔽)*D by simp) hF (hplus.mpr hc) (by simpa using hUW)
    simp only [inv_one,map_one,one_mul] at hEven
    have hphi : phiDFK D U W = phiDFK D E W := by simp only [phiDFK,hUd]
    rw [hEven, high_inf_sign hUm hDm hU hD hEd hd hm, hphi, hOdd]
    have habs := abs_oddInfSignK (K := 𝔽) d
    rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp habs with h | h <;> rw [h] <;> ring
  · rw [muK_of_not_squarefree (fun hs => hc ((frobenius_split_squarefree_iff_isCoprime_K E D).mp hs)),
      muK_of_not_squarefree (fun hs => hc (hplus.mp ((frobenius_split_squarefree_iff_isCoprime_K U D).mp hs))),
      mul_zero]

theorem fourth_power_on_monic_layer {d : ℕ} (hd : 1 ≤ d) (F : MonicDegK 𝔽 (2*d+1))
    {H : A} (hm : H.Monic) (hcommon : layerLCM d ∣ H) :
    muK (F.1+H^4) = (largeSign (2*H.natDegree) * oddInfSignK 𝔽 d) * muK F.1 := by
  let p := frobSplitEquivOddK d F
  have he : p.1.1.natDegree ≤ d := by
    by_cases h : p.1.1 = 0
    · simp [h]
    · have ht := natDegree_lt_of_mem_degreeLTK p.1.2 h
      omega
  have hrep : F.1 = p.1.1^2+X*p.2.1^2 := frobenius_split_exists_K F.1
  rw [hrep]
  exact fourth_power_shift hd he p.2.2.1 p.2.2.2 hm ((dvd_layerLCM p.2).trans hcommon)

theorem layer_eighth_power {d : ℕ} (hd : 1 ≤ d) (F : MonicDegK 𝔽 (2*d+1)) :
    muK (F.1+layerLCM d^8) =
      (largeSign (4*(layerLCM d).natDegree) * oddInfSignK 𝔽 d) * muK F.1 := by
  have h := fourth_power_on_monic_layer hd F ((layerLCM_monic d).pow 2)
    (show layerLCM d ∣ layerLCM d^2 from dvd_pow_self _ (by decide))
  rw [← pow_mul, (layerLCM_monic d).natDegree_pow] at h
  simpa only [show 2*4=8 by decide, show 2*(2*(layerLCM d).natDegree)=4*(layerLCM d).natDegree by omega] using h

end SuperPolyChar2.Part43g
