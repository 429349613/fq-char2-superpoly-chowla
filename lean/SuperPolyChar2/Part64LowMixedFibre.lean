import SuperPolyChar2.Part64EvenRowActual
import SuperPolyChar2.Part64LowEvenConductor
import SuperPolyChar2.Part63LowDiagonalFrozenCubic

/-! The actual odd/even pair on a retained low diagonal fibre.
The long row has precisely one additional frozen coefficient. -/
namespace SuperPolyChar2.Part64

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A Char2Chowla.Part27b2A Char2Chowla.Part27b2C
open SuperPolyChar2.Part32a SuperPolyChar2.Part63 SuperPolyChar2.Part39a
open SuperPolyChar2.Part50SwanBridge
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
private theorem low_mul_degree_lt {f g : K[X]} {a b : ℕ} (hf : f.natDegree ≤ a)
    (hg : g.degree < (b:WithBot ℕ)) : (f*g).degree < ((a+b:ℕ):WithBot ℕ) := by
  by_cases h₀ : f=0
  · simp [h₀]
  by_cases h₁ : g=0
  · simp [h₁]
  rw [degree_eq_natDegree h₁] at hg
  have h : g.natDegree < b := WithBot.coe_lt_coe.mp hg
  have hd : f.natDegree+g.natDegree<a+b := by omega
  rw [degree_eq_natDegree (mul_ne_zero h₀ h₁),natDegree_mul h₀ h₁]
  exact WithBot.coe_lt_coe.mpr hd

omit [Fintype K] [CharP K 2] in
private theorem low_square_fibre_monic {a r m : ℕ} {π Z W : K[X]}
    (hπ : π.IsMonicOfDegree r) (hZ : Z.IsMonicOfDegree a)
    (ha : r+2*m=a+1) (hw : W.degree < (m:WithBot ℕ)) :
    (Z+π*W^2).IsMonicOfDegree a := by
  by_cases hW : W=0
  · simpa [hW] using hZ
  have hwm : W.natDegree < m := by
    rw [degree_eq_natDegree hW] at hw
    exact WithBot.coe_lt_coe.mp hw
  have hh : (π*W^2).degree < Z.degree := by
    rw [degree_eq_natDegree hZ.monic.ne_zero,degree_eq_natDegree
      (mul_ne_zero hπ.monic.ne_zero (pow_ne_zero 2 hW)),
      natDegree_mul hπ.monic.ne_zero (pow_ne_zero 2 hW),natDegree_pow,hZ.natDegree_eq,hπ.natDegree_eq]
    have h' : r+2*W.natDegree < a := by omega
    exact WithBot.coe_lt_coe.mpr h'
  exact ⟨(natDegree_add_eq_left_of_degree_lt hh).trans hZ.natDegree_eq,hZ.monic.add_of_left hh⟩

theorem goldbachLow_odd_shape {a r k : ℕ} {π s Q e Z : K[X]}
    (hπ : π.IsMonicOfDegree r) (hZ : Z.IsMonicOfDegree a)
    (hs : s.Monic) (hQ : Q.Monic) (hk : r+a=2*k+1)
    (he : e.degree < ((2*s.natDegree+Q.natDegree+a:ℕ):WithBot ℕ)) :
    (compactLowOdd π s Q e Z).Monic ∧
      (compactLowOdd π s Q e Z).natDegree=k+s.natDegree+Q.natDegree ∧
      (compactLowEven π s Q e Z).natDegree≤k+s.natDegree+Q.natDegree := by
  have hm := ((hs.pow 2).mul hQ).mul hZ.monic
  have hd : (s^2*Q*Z).natDegree=2*s.natDegree+Q.natDegree+a := by
    rw [((hs.pow 2).mul hQ).natDegree_mul hZ.monic,(hs.pow 2).natDegree_mul hQ,
      natDegree_pow,hZ.natDegree_eq]
  have hlt : e.degree<(s^2*Q*Z).degree := by rwa [degree_eq_natDegree hm.ne_zero,hd]
  have hx : (compactLowActualRow s Q e Z).IsMonicOfDegree (2*s.natDegree+Q.natDegree+a) :=
    ⟨(natDegree_add_eq_left_of_degree_lt hlt).trans hd,hm.add_of_left hlt⟩
  have hπx : ((π*Q)*compactLowActualRow s Q e Z).natDegree=2*(k+s.natDegree+Q.natDegree)+1 := by
    rw [(hπ.monic.mul hQ).natDegree_mul hx.monic,hπ.monic.natDegree_mul hQ,hπ.natDegree_eq,hx.natDegree_eq]
    omega
  exact axisD_monic_and_deg_of_odd_prod (hπ.monic.mul hQ) hx.monic hπx

omit [Fintype K] [CharP K 2] in
private theorem low_true_coprime_row {π s Q e Z W : K[X]} (hπ : Irreducible π)
    (hP : ¬ π ∣ compactLowActualRow s Q e Z) (he : IsCoprime (s^2*Q) e) :
    IsCoprime (π*Q) (compactLowActualRow s Q e (Z+π*W^2)) := by
  let Y := compactLowActualRow s Q e (Z+π*W^2)
  have h₁ : IsCoprime π Y := hπ.coprime_iff_not_dvd.mpr fun hd =>
    hP (by
      have hh : compactLowActualRow s Q e Z=Y-π*(s^2*Q*W^2) := by unfold Y compactLowActualRow; ring
      rw [hh]
      exact dvd_sub hd (dvd_mul_right ..))
  have h₂ := he.of_isCoprime_of_dvd_left (dvd_mul_left Q (s^2))
  obtain ⟨a,b,hh⟩ := h₂
  refine h₁.mul_left ⟨a-b*s^2*(Z+π*W^2),b,?_⟩
  unfold Y compactLowActualRow
  linear_combination hh

omit [Fintype K] [CharP K 2] in
private theorem low_mu_sq {P : K[X]} (hP : Squarefree P) : muK P^2=1 := by
  unfold muK
  rw [ite_eq_left hP,←pow_mul,mul_comm,pow_mul]
  norm_num

set_option maxHeartbeats 1100000 in
/-- Mixed finite phases with the real cofactor Möbius signs and actual
non-monic conductor. The variable over the residual box changes
neither the finite frozen class nor the one needed top coefficient. -/
theorem goldbachLow_mixed_frozen_product {a r k m : ℕ} {π Z R : K[X]}
    (hπ : π.IsMonicOfDegree r) (hir : Irreducible π)
    (hZ : Z.IsMonicOfDegree a) (ha : r+2*m=a+1) (hk : r+a=2*k+1) (hk₀ : 1≤k)
    (s Q e : Fin 2 → K[X])
    (hs : ∀ i, (s i).Monic) (hQm : ∀ i, (Q i).Monic) (hQsq : ∀ i, Squarefree (Q i))
    (hπQ : ∀ i, ¬ π ∣ Q i)
    (hπA : ∀ i, ¬ π ∣ compactLowActualRow (s i) (Q i) (e i) Z)
    (heC : ∀ i, IsCoprime ((s i)^2*Q i) (e i))
    (he₀ : (e 0).degree < ((2*(s 0).natDegree+(Q 0).natDegree+a:ℕ):WithBot ℕ))
    (he₁ : (e 1).IsMonicOfDegree (2*(s 1).natDegree+(Q 1).natDegree+a+1))
    (hTrace : coeffTrace π ≠ lowForbiddenTrace (Q 1) (e 1)) (hR : R.Monic)
    (hFit : (compactLowFreeze (fun i => compactLowOdd π (s i) (Q i) (e i) Z) R).natDegree+1 ≤ m) :
    let C := fun i => compactLowOdd π (s i) (Q i) (e i) Z
    let Rf := compactLowFreeze C R
    let ℓ := m-Rf.natDegree-1
    ∀ (w : degreeLT K Rf.natDegree) (t : K),
    let w₀ := w.val+Rf*(Polynomial.C t*X^ℓ)
    let Z₀ := Z+π*w₀^2
    let U := fun i => compactLowEven π (s i) (Q i) (e i) Z₀
    let L := fun i => (π*s i*Q i)*Rf
    ∃ b : ℤ, |b|≤1 ∧ ∀ x : degreeLT K ℓ,
      (∏ i, muK (compactLowActualRow (s i) (Q i) (e i) (Z+π*(w₀+Rf*x.val)^2))) =
        b * (∏ i, ∏ P ∈ irredSuppK (sqfreePartK (C i)),
          chiMultiPK (C i) {0} P (splitPairK (U i+L i*x.val))) := by
  intro C Rf ℓ w t w₀ Z₀ U L
  let d (i : Fin 2) := k+(s i).natDegree+(Q i).natDegree
  have hFit' : Rf.natDegree+1≤ m := hFit
  have hRm := compactLowFreeze_monic C hR
  have hℓ : Rf.natDegree+(ℓ+1)=m := by unfold ℓ; omega
  have hwd : w.val.degree < (m:WithBot ℕ) := (Polynomial.mem_degreeLT.mp w.2).trans_le
    (by exact_mod_cast (show Rf.natDegree≤ m by omega))
  have ht : (Polynomial.C t*X^ℓ : K[X]).degree < ((ℓ+1:ℕ):WithBot ℕ) :=
    (degree_C_mul_X_pow_le ℓ t).trans_lt (by exact_mod_cast Nat.lt_succ_self ℓ)
  have hw₀ : w₀.degree < (m:WithBot ℕ) := by
    have ht' := low_mul_degree_lt (f := Rf) le_rfl ht
    rw [hℓ] at ht'
    exact (degree_add_le ..).trans_lt (max_lt hwd ht')
  have hZ₀ := low_square_fibre_monic hπ hZ ha hw₀
  have hCr (i : Fin 2) : compactLowOdd π (s i) (Q i) (e i) Z₀ = C i :=
    (compactLow_actual_row_translate π (s i) (Q i) (e i) Z w₀).1
  have hbase₀ := goldbachLow_odd_shape hπ hZ₀ (hs 0) (hQm 0) hk he₀
  change (compactLowOdd π (s 0) (Q 0) (e 0) Z₀).Monic ∧
    (compactLowOdd π (s 0) (Q 0) (e 0) Z₀).natDegree=d 0 ∧ (U 0).natDegree≤d 0 at hbase₀
  rw [hCr 0] at hbase₀
  have hbase₁ := goldbachLow_even_actual_split hπ (hs 1) (hQm 1) he₁ hZ₀ hk hTrace
  have hshape₁ : (U 1).IsMonicOfDegree (d 1+1) ∧ C 1≠0 ∧ (C 1).natDegree+1=d 1+1 := by
    change (U 1).IsMonicOfDegree ((s 1).natDegree+(Q 1).natDegree+k+1) ∧
      compactLowOdd π (s 1) (Q 1) (e 1) Z₀ ≠ 0 ∧
      (compactLowOdd π (s 1) (Q 1) (e 1) Z₀).natDegree =
        (s 1).natDegree+(Q 1).natDegree+k ∧ _ at hbase₁
    rw [hCr 1] at hbase₁
    refine ⟨?_,hbase₁.2.1,?_⟩
    · simpa only [d,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hbase₁.1
    · rw [hbase₁.2.2.1]
      unfold d
      omega
  let γ₀ := oddInfSignK K (d 0)*chiSingleHcanK (C 0) 0 (splitPairK (U 0))
  let γ₁ := infSignK (U 1) (C 1) *
    chiSingleHcanK (oddModulus (C 1)) 0 (splitPairK (Polynomial.C (C 1).leadingCoeff⁻¹*(U 1)))
  let V (i : Fin 2) := π*Q i
  let b := (muK (V 0)*γ₀)*(muK (V 1)*γ₁)
  refine ⟨b,?_,?_⟩
  · have hb₀ : |γ₀| ≤ 1 := by
      unfold γ₀
      rw [abs_mul,abs_oddInfSignK,one_mul]
      exact abs_chiSingleHcanK_le_one ..
    have hb₁ : |γ₁| ≤ 1 := by
      unfold γ₁
      rw [abs_mul,abs_infSignK,one_mul]
      exact abs_chiSingleHcanK_le_one ..
    have hb_i (i : Fin 2) (z : ℤ) (hz : |z| ≤ 1) : |muK (V i)*z| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_muK_le_one (V i)) hz (abs_nonneg z) zero_le_one).trans_eq (one_mul _)
    unfold b
    rw [abs_mul]
    exact (mul_le_mul (hb_i 0 γ₀ hb₀) (hb_i 1 γ₁ hb₁)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  intro x
  let W := w₀+Rf*x.val
  let Y i := compactLowActualRow (s i) (Q i) (e i) (Z+π*W^2)
  let D' i := ∏ P ∈ irredSuppK (sqfreePartK (C i)), chiMultiPK (C i) {0} P (splitPairK (U i+L i*x.val))
  have hw : W.degree < (m:WithBot ℕ) := by
    have hx := low_mul_degree_lt (f := Rf) le_rfl (Polynomial.mem_degreeLT.mp x.2)
    have h := show Rf.natDegree+ℓ ≤ m by omega
    exact (degree_add_le ..).trans_lt (max_lt hw₀ (hx.trans_le (by exact_mod_cast h)))
  have hZw := low_square_fibre_monic hπ hZ ha hw
  have hTrans (i : Fin 2) : compactLowEven π (s i) (Q i) (e i) (Z+π*W^2)=U i+L i*x.val := by
    rw [(compactLow_actual_row_translate π (s i) (Q i) (e i) Z W).2]
    have hu : U i=compactLowEven π (s i) (Q i) (e i) Z+π*s i*Q i*w₀ :=
      (compactLow_actual_row_translate π (s i) (Q i) (e i) Z w₀).2
    rw [hu]; unfold W L; ring
  have hFrob (i : Fin 2) : V i*Y i=(U i+L i*x.val)^2+X*(C i)^2 := by
    calc
      _ = (compactLowEven π (s i) (Q i) (e i) (Z+π*W^2))^2 +
          X*(compactLowOdd π (s i) (Q i) (e i) (Z+π*W^2))^2 := axis_frob_identity _ _
      _ = _ := by rw [hTrans i,(compactLow_actual_row_translate π (s i) (Q i) (e i) Z W).1]
  have hMu (i : Fin 2) : muK (Y i)=muK (V i)*muK ((U i+L i*x.val)^2+X*(C i)^2) := by
    rw [←hFrob,muK_mul_coprime (low_true_coprime_row hir (hπA i) (heC i)),
      ←mul_assoc,←pow_two,low_mu_sq (squarefree_mul_of_isCoprime
        (hir.coprime_iff_not_dvd.mpr (hπQ i)) hir.squarefree (hQsq i)),one_mul]
  have hFreeze (i : Fin 2) : Part41e.freezeMod C ∣ L i*x.val :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_lcm_left (Part41e.freezeMod C) R) _) _
  have hOdd : muK ((U 0+L 0*x.val)^2+X*(C 0)^2) = γ₀*D' 0 := by
    have hh := (goldbachLow_odd_shape hπ hZw (hs 0) (hQm 0) hk he₀).2.2
    rw [hTrans 0] at hh
    obtain ⟨v,hv⟩ := hFreeze 0
    unfold γ₀ D'
    rw [hv] at hh ⊢
    exact Part41e.odd_row_on_class C 0 (U 0) v hbase₀.1 hbase₀.2.1
      (by unfold d; omega) hh
  have hEven : muK ((U 1+L 1*x.val)^2+X*(C 1)^2) = γ₁*D' 1 := by
    have hL : (L 1).natDegree = r+(s 1).natDegree+(Q 1).natDegree+Rf.natDegree := by
      unfold L
      rw [((hπ.monic.mul (hs 1)).mul (hQm 1)).natDegree_mul hRm,
        (hπ.monic.mul (hs 1)).natDegree_mul (hQm 1),hπ.monic.natDegree_mul (hs 1),hπ.natDegree_eq]
    have hx := low_mul_degree_lt (f := L 1) hL.le (Polynomial.mem_degreeLT.mp x.2)
    have hJ : r+(s 1).natDegree+(Q 1).natDegree+Rf.natDegree+ℓ=d 1+1-1 := by unfold d; omega
    rw [hJ] at hx
    have hf : (sqfullPartK (C 1))^2 ∣ Part41e.freezeMod C := by
      unfold Part41e.freezeMod
      exact dvd_mul_of_dvd_right
        (dvd_prod_of_mem (fun j => (sqfullPartK (C j))^2) (mem_univ 1)) _
    exact goldbachEvenRow_actual_on_class hshape₁.1 (by omega) hshape₁.2.1 hshape₁.2.2 hx
      (hf.trans (hFreeze 1))
  change (∏ i, muK (Y i)) = b*(∏ i,D' i)
  rw [Fin.prod_univ_two,Fin.prod_univ_two,hMu 0,hMu 1,hOdd,hEven]
  unfold b
  ring

end
end SuperPolyChar2.Part64
