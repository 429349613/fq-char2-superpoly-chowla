import SuperPolyChar2.Part41eFrozenRows
import SuperPolyChar2.Part41n2DilatedFibre
import SuperPolyChar2.Part63LowDiagonalWitnessCRT
import SuperPolyChar2.Part63ConductorCongruence
import SuperPolyChar2.Part39aWitnessVariance

/-! S68 low-diagonal actual two-row frozen Möbius factors. The slope
L_i=s_i²Q_i is not required to be a square. Multiplying its actual row
by πQ_i makes the square fibre vary only in the even coordinate. -/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B Char2Chowla.Part27a3A Char2Chowla.Part27b2A Char2Chowla.Part27b2C
open Part32a Part39a
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

def compactLowActualRow (s Q e Z : K[X]) : K[X] := s^2*Q*Z+e

abbrev compactLowOdd (π s Q e Z : K[X]) : K[X] :=
  axisD (π*Q) (compactLowActualRow s Q e Z)

abbrev compactLowEven (π s Q e Z : K[X]) : K[X] :=
  axisE (π*Q) (compactLowActualRow s Q e Z)

omit [Fintype K] [CharP K 2] in
private theorem compactLow_actual_row_monic {a : ℕ} {s Q e Z : K[X]}
    (hZ : IsMonicOfDegree Z a) (hs : s.Monic) (hQ : Q.Monic)
    (he : e.degree < ((2*s.natDegree+Q.natDegree+a:ℕ):WithBot ℕ)) :
    IsMonicOfDegree (compactLowActualRow s Q e Z) (2*s.natDegree+Q.natDegree+a) := by
  have hmon := ((hs.pow 2).mul hQ).mul hZ.monic
  have hdeg : (s^2*Q*Z).natDegree = 2*s.natDegree+Q.natDegree+a := by
    rw [((hs.pow 2).mul hQ).natDegree_mul hZ.monic,(hs.pow 2).natDegree_mul hQ,
      hZ.natDegree_eq,natDegree_pow]
  have hh : e.degree < (s^2*Q*Z).degree := by rwa [degree_eq_natDegree hmon.ne_zero,hdeg]
  exact ⟨(natDegree_add_eq_left_of_degree_lt hh).trans hdeg,hmon.add_of_left hh⟩

private theorem compactLow_actual_row_shape {a r k : ℕ} {π s Q e Z : K[X]}
    (hπ : IsMonicOfDegree π r) (hZ : IsMonicOfDegree Z a)
    (hs : s.Monic) (hQ : Q.Monic) (hk : r+a=2*k+1)
    (he : e.degree < ((2*s.natDegree+Q.natDegree+a:ℕ):WithBot ℕ)) :
    (compactLowOdd π s Q e Z).Monic ∧
      (compactLowOdd π s Q e Z).natDegree = k+s.natDegree+Q.natDegree ∧
      (compactLowEven π s Q e Z).natDegree ≤ k+s.natDegree+Q.natDegree := by
  have hY := compactLow_actual_row_monic hZ hs hQ he
  have hdeg : ((π*Q)*compactLowActualRow s Q e Z).natDegree =
      2*(k+s.natDegree+Q.natDegree)+1 := by
    rw [(hπ.monic.mul hQ).natDegree_mul hY.monic,hπ.monic.natDegree_mul hQ,
      hπ.natDegree_eq,hY.natDegree_eq]
    omega
  exact axisD_monic_and_deg_of_odd_prod (hπ.monic.mul hQ) hY.monic hdeg

/-- Actual low-diagonal square fibre: the odd conductor is constant, and
the even coordinate translates by πsQW. No field linearity of the square
root is assumed. -/
theorem compactLow_actual_row_translate (π s Q e Z W : K[X]) :
    compactLowOdd π s Q e (Z+π*W^2) = compactLowOdd π s Q e Z ∧
    compactLowEven π s Q e (Z+π*W^2) = compactLowEven π s Q e Z+π*s*Q*W := by
  have h : (π*Q)*compactLowActualRow s Q e (Z+π*W^2) =
      (π*Q)*compactLowActualRow s Q e Z+(π*s*Q*W)^2 := by
    unfold compactLowActualRow
    ring
  have h₀ : split0K ((π*s*Q*W)^2) = π*s*Q*W := by
    simpa using split0K_frob (π*s*Q*W) 0
  have h₁ : split1K ((π*s*Q*W)^2) = 0 := by
    simpa using split1K_frob (π*s*Q*W) 0
  simp only [compactLowOdd,compactLowEven,axisD,axisE,h,split1K_add,split0K_add,h₀,h₁,add_zero,and_self]

omit [Fintype K] [CharP K 2] in
private theorem compactLow_square_fibre_monic {a r m : ℕ} {π Z W : K[X]}
    (hπ : IsMonicOfDegree π r) (hZ : IsMonicOfDegree Z a)
    (ha : r+2*m=a+1) (hw : W.degree < (m:WithBot ℕ)) :
    IsMonicOfDegree (Z+π*W^2) a := by
  by_cases hW : W=0
  · simpa [hW] using hZ
  · have hwm : W.natDegree < m := by
      rw [degree_eq_natDegree hW] at hw
      exact WithBot.coe_lt_coe.mp hw
    have hltN : r+2*W.natDegree < a := by omega
    have hh : (π*W^2).degree < Z.degree := by
      rw [degree_eq_natDegree hZ.monic.ne_zero,degree_eq_natDegree
        (mul_ne_zero hπ.monic.ne_zero (pow_ne_zero 2 hW)),
        Polynomial.natDegree_mul hπ.monic.ne_zero (pow_ne_zero 2 hW),
        Polynomial.natDegree_pow,hZ.natDegree_eq,hπ.natDegree_eq]
      exact WithBot.coe_lt_coe.mpr hltN
    exact ⟨(natDegree_add_eq_left_of_degree_lt hh).trans hZ.natDegree_eq,hZ.monic.add_of_left hh⟩

omit [Fintype K] [CharP K 2] in
private theorem compactLow_true_coprime_row {π s Q e Z W : K[X]} (hπ : Irreducible π)
    (hP : ¬ π ∣ compactLowActualRow s Q e Z) (he : IsCoprime (s^2*Q) e) :
    IsCoprime (π*Q) (compactLowActualRow s Q e (Z+π*W^2)) := by
  let Y := compactLowActualRow s Q e (Z+π*W^2)
  have h₁ : IsCoprime π Y := hπ.coprime_iff_not_dvd.mpr fun hd =>
    hP (by
      have hh : compactLowActualRow s Q e Z = Y-π*(s^2*Q*W^2) := by
        unfold Y compactLowActualRow
        ring
      rw [hh]
      exact dvd_sub hd (dvd_mul_right ..))
  have h₂ := he.of_isCoprime_of_dvd_left (dvd_mul_left Q (s^2))
  obtain ⟨a,b,hh⟩ := h₂
  refine h₁.mul_left ⟨a-b*s^2*(Z+π*W^2),b,?_⟩
  unfold Y compactLowActualRow
  linear_combination hh

omit [Fintype K] [CharP K 2] in
private theorem compactLow_mu_sq {P : K[X]} (hP : Squarefree P) : muK P ^ 2 = 1 := by
  unfold muK
  rw [ite_eq_left hP,← pow_mul,mul_comm,pow_mul]
  norm_num

private theorem compactLow_frozen_sign_of_odd {D : Fin 2 → K[X]} {i : Fin 2} {V Y U S : K[X]}
    {d : ℕ} (hmon : (D i).Monic) (hdeg : (D i).natDegree = d) (hd : 1 ≤ d)
    (hV : Squarefree V) (hco : IsCoprime V Y) (hS : Part41e.freezeMod D ∣ S)
    (hU : (U+S).natDegree ≤ d)
    (he : V*Y = (U+S)^2+X*(D i)^2) :
    muK Y = (muK V * oddInfSignK K d * chiSingleHcanK (D i) 0 (splitPairK U)) *
      ∏ P ∈ irredSuppK (sqfreePartK (D i)),
        chiMultiPK (D i) {0} P (splitPairK (U+S)) := by
  obtain ⟨v,rfl⟩ := hS
  have h := Part41e.odd_row_on_class D i U v hmon hdeg hd hU
  rw [← he,muK_mul_coprime hco] at h
  calc
    _ = muK V * (muK V * muK Y) := by
      rw [←mul_assoc,←pow_two,compactLow_mu_sq hV,one_mul]
    _ = _ := by rw [h]; ring

/-- Freeze only X², the squared squarefull conductors, and the retained
short gate tag R. In particular h is not a parameter of this modulus. -/
def compactLowFreeze (C : Fin 2 → K[X]) (R : K[X]) : K[X] :=
  lcm (Part41e.freezeMod C) R

omit [Fintype K] [CharP K 2] in
theorem compactLowFreeze_monic (C : Fin 2 → K[X]) {R : K[X]} (hR : R.Monic) :
    (compactLowFreeze C R).Monic := by
  have hfc : (Part41e.freezeMod C).Monic := by
    unfold Part41e.freezeMod
    exact monic_X.pow 2 |>.mul
      (monic_prod_of_monic _ _ (fun j _ => (sqfullPartK_monic (C j)).pow _))
  unfold compactLowFreeze
  rw [← _root_.normalize_lcm]
  exact monic_normalize (ne_zero_of_dvd_ne_zero (mul_ne_zero hfc.ne_zero hR.ne_zero)
    (lcm_dvd_mul ..))

omit [Fintype K] [CharP K 2] in
theorem compactLowFreeze_degree (C : Fin 2 → K[X]) {R : K[X]} {H : ℕ}
    (hR : R.Monic) (hRh : R.natDegree ≤ H) (hCh : ∀ i, (sqfullPartK (C i)).natDegree ≤ H) :
    (compactLowFreeze C R).natDegree ≤ 5*H+2 := by
  have hfc : (Part41e.freezeMod C).Monic := by
    unfold Part41e.freezeMod
    exact monic_X.pow 2 |>.mul
      (monic_prod_of_monic _ _ (fun j _ => (sqfullPartK_monic (C j)).pow _))
  have hl := natDegree_le_of_dvd (lcm_dvd_mul (Part41e.freezeMod C) R)
    (mul_ne_zero hfc.ne_zero hR.ne_zero)
  rw [hfc.natDegree_mul hR] at hl
  have hd := Part41e.freeze_degree C hCh
  unfold compactLowFreeze
  omega

omit [Fintype K] [CharP K 2] in
theorem compactLowFreeze_target_unit {P R : K[X]} (C : Fin 2 → K[X]) {H : ℕ}
    (hp : Irreducible P) (hH : 1 ≤ H) (hpH : H < P.natDegree)
    (hR : R.Monic) (hRh : R.natDegree ≤ H) (hCh : ∀ i, (sqfullPartK (C i)).natDegree ≤ H) :
    ¬ P ∣ compactLowFreeze C R := by
  have hsmall (F : K[X]) (hf : F.Monic) (hh : F.natDegree ≤ H) : IsCoprime P F := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hh' := natDegree_le_of_dvd h hf.ne_zero
    omega
  have hx : IsCoprime P (X : K[X]) := hsmall _ monic_X (natDegree_X.trans_le hH)
  have hF : IsCoprime P (Part41e.freezeMod C) := by
    unfold Part41e.freezeMod
    exact (hx.pow_right).mul_right (IsCoprime.prod_right
      fun j _ => (hsmall _ (sqfullPartK_monic _) (hCh j)).pow_right)
  intro h
  exact (hp.coprime_iff_not_dvd.mp (hF.mul_right (hsmall _ hR hRh)))
    (h.trans (lcm_dvd_mul ..))

omit [Fintype K] [CharP K 2] in
private theorem compactLow_class_mem {R : K[X]} (hR : R.Monic) {m : ℕ} (hfit : R.natDegree ≤ m)
    (w : degreeLT K R.natDegree) (v : degreeLT K (m-R.natDegree)) :
    w.val+R*v.val ∈ degreeLT K m := by
  apply add_mem
  · rw [Polynomial.mem_degreeLT]
    exact (Polynomial.mem_degreeLT.mp w.2).trans_le (WithBot.coe_le_coe.mpr hfit)
  · by_cases hz : v.val=0
    · simp [hz]
    · apply mem_degreeLTK_of_natDegree_lt
      rw [Polynomial.natDegree_mul hR.ne_zero hz]
      have := natDegree_lt_of_mem_degreeLTK v.2 hz
      omega

/-- Exact actual Möbius product on a fixed low-diagonal residue class.
Only the simple local signs still vary. The scalar factor contains
the real squarefull and odd infinity signs of the two multiplied rows. -/
theorem compactLow_frozen_pair_product {a r k m : ℕ} {π Z R : K[X]}
    (hp : IsMonicOfDegree π r) (hir : Irreducible π)
    (hZ : IsMonicOfDegree Z a) (ha : r+2*m=a+1) (hk : r+a=2*k+1) (hk₀ : 1 ≤ k)
    (s Q e : Fin 2 → K[X]) (hs : ∀ i, (s i).Monic) (hQm : ∀ i, (Q i).Monic)
    (hQsq : ∀ i, Squarefree (Q i)) (hπQ : ∀ i, ¬ π ∣ Q i)
    (hπA : ∀ i, ¬ π ∣ compactLowActualRow (s i) (Q i) (e i) Z)
    (heC : ∀ i, IsCoprime ((s i)^2*Q i) (e i))
    (he : ∀ i, (e i).degree < ((2*(s i).natDegree+(Q i).natDegree+a:ℕ):WithBot ℕ))
    (hR : R.Monic)
    (hCut : (compactLowFreeze (fun i => compactLowOdd π (s i) (Q i) (e i) Z) R).natDegree ≤ m) :
    let C := fun i => compactLowOdd π (s i) (Q i) (e i) Z
    let Rf := compactLowFreeze C R
    ∀ w : degreeLT K Rf.natDegree,
    ∃ b : ℝ, |b| ≤ 1 ∧ ∀ x : degreeLT K (m-Rf.natDegree),
      (∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) (Z+π*(w.val+Rf*x.val)^2)):ℝ)) =
        b * (∏ i, ∏ P ∈ irredSuppK (sqfreePartK (C i)),
          (chiMultiPK (C i) {0} P (splitPairK
            (compactLowEven π (s i) (Q i) (e i) Z + (π*s i*Q i)*w.val +
              ((π*s i*Q i)*Rf)*x.val)):ℝ)) := by
  intro C Rf w
  let d (i : Fin 2) := k+(s i).natDegree+(Q i).natDegree
  let U (i : Fin 2) := compactLowEven π (s i) (Q i) (e i) Z + (π*s i*Q i)*w.val
  let L (i : Fin 2) := (π*s i*Q i)*Rf
  let c (i : Fin 2) : ℤ :=
    muK (π*Q i) * oddInfSignK K (d i) * chiSingleHcanK (C i) 0 (splitPairK (U i))
  let b : ℝ := ∏ i, (c i:ℝ)
  refine ⟨b,?_,?_⟩
  · unfold b
    rw [Finset.abs_prod]
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro i _
    exact_mod_cast (show |c i| ≤ 1 by
      unfold c
      rw [abs_mul,abs_mul,abs_oddInfSignK,mul_one]
      exact (mul_le_mul (abs_muK_le_one _) (abs_chiSingleHcanK_le_one ..)
        (abs_nonneg _) zero_le_one).trans_eq (by norm_num))
  · intro x
    let W := w.val+Rf*x.val
    have hRm : Rf.Monic := compactLowFreeze_monic C hR
    have hW : W.degree < (m:WithBot ℕ) :=
      Polynomial.mem_degreeLT.mp (compactLow_class_mem hRm hCut w x)
    have hZm := compactLow_square_fibre_monic hp hZ ha hW
    unfold b
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have h₀ := compactLow_actual_row_shape hp hZ (hs i) (hQm i) hk (he i)
    have h₁ := compactLow_actual_row_shape hp hZm (hs i) (hQm i) hk (he i)
    have ht := compactLow_actual_row_translate π (s i) (Q i) (e i) Z W
    have hU : compactLowEven π (s i) (Q i) (e i) (Z+π*W^2) = U i + L i*x.val := by
      rw [ht.2]
      unfold U L W
      ring
    have hfreeze : Part41e.freezeMod C ∣ L i*x.val :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_lcm_left (Part41e.freezeMod C) R) _) _
    have hSq : Squarefree (π*Q i) := squarefree_mul_of_isCoprime
      (hir.coprime_iff_not_dvd.mpr (hπQ i)) hir.squarefree (hQsq i)
    have hCo : IsCoprime (π*Q i) (compactLowActualRow (s i) (Q i) (e i) (Z+π*W^2)) :=
      compactLow_true_coprime_row hir (hπA i) (heC i)
    have heq : (π*Q i)*compactLowActualRow (s i) (Q i) (e i) (Z+π*W^2) =
        (U i+L i*x.val)^2+X*(C i)^2 := by
      calc
        _ = (compactLowEven π (s i) (Q i) (e i) (Z+π*W^2))^2 +
            X*(compactLowOdd π (s i) (Q i) (e i) (Z+π*W^2))^2 := axis_frob_identity _ _
        _ = _ := by rw [hU,ht.1]
    have hd : 1 ≤ d i := by unfold d; omega
    have hUF : (U i+L i*x.val).natDegree ≤ d i := by rw [← hU]; exact h₁.2.2
    have hμ := compactLow_frozen_sign_of_odd h₀.1 h₀.2.1 hd hSq hCo hfreeze hUF heq
    exact_mod_cast hμ


omit [Fintype K] [CharP K 2] in
private theorem compactLow_mark_simple {P C : K[X]} (hp : P.Monic) (hir : Irreducible P)
    (hC : C.Monic) (hdiv : P ∣ C) (hS : ¬ P^2 ∣ C) :
    P ∈ irredSuppK (sqfreePartK C) := by
  have h0 := (dvd_iff_multK_pos hp hir.prime hC.ne_zero).mp hdiv
  have h1 : ¬ 2 ≤ multK C P := fun hh => hS ((pow_dvd_iff_multK_le hp hir.prime hC.ne_zero 2).mpr hh)
  exact mem_irredSuppK_sqfreePartK.mpr
    ⟨(mem_irredSuppK_iff hC.ne_zero).mpr ⟨hp,hir,hdiv⟩,by omega⟩

/-- The actual low-diagonal two-row Möbius product on each retained
good frozen class. All assumptions are algebraic/degree support, not
an assumed analytic estimate. The historical marked-box proof performs
three non-target bin removals, hence nine binary differences. -/
theorem compactLow_good_fibre_cubic {a r k m H : ℕ} {π Z R : K[X]}
    (hp : IsMonicOfDegree π r) (hπ : Irreducible π)
    (hZ : IsMonicOfDegree Z a) (ha : r+2*m=a+1) (hk : r+a=2*k+1)
    (hk₀ : 1 ≤ k) (hH : 1 ≤ H)
    (s Q e P : Fin 2 → K[X]) (ρ : Fin 2 → ℕ)
    (hs : ∀ i, (s i).Monic) (hQm : ∀ i, (Q i).Monic)
    (hQsq : ∀ i, Squarefree (Q i))
    (hπQ : ∀ i, ¬ π ∣ Q i)
    (hπA : ∀ i, ¬ π ∣ compactLowActualRow (s i) (Q i) (e i) Z)
    (heC : ∀ i, IsCoprime ((s i)^2*Q i) (e i))
    (he : ∀ i, (e i).degree < ((2*(s i).natDegree+(Q i).natDegree+a:ℕ):WithBot ℕ))
    (hPw : ∀ i, P i ∈ compactLowWitnessPool (ρ i) ((s 1)^2*Q 1) ((s 0)^2*Q 0))
    (hρ : Function.Injective ρ)
    (hR : R.Monic) (hRh : R.natDegree ≤ H)
    (hGood :
      let C := fun i => compactLowOdd π (s i) (Q i) (e i) Z
      (∀ i, P i ∣ C i ∧ ¬(P i)^2 ∣ C i) ∧ ¬ P 0 ∣ C 1 ∧
        (∀ i, (sqfullPartK (C i)).natDegree ≤ H))
    (hGap : ∀ i, 2*(s i).natDegree+(Q i).natDegree+r+6*H+2 ≤ ρ i)
    (hRoom : 2*ρ 0+5*H+2 ≤ m) (hOther : ρ 1+6*H+2 ≤ m) :
    let C := fun i => compactLowOdd π (s i) (Q i) (e i) Z
    let Rf := compactLowFreeze C R
    ∀ w : degreeLT K Rf.natDegree,
    |wAvg (fun x : degreeLT K (m-Rf.natDegree) =>
        ∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) (Z+π*(w.val+Rf*x.val)^2)):ℝ))|^(512:ℕ) ≤
      2 / Real.sqrt ((qK K:ℝ)^(ρ 0)) + 511*((qK K:ℝ)^H)⁻¹ := by
  intro C Rf w
  have hGs : (∀ i, P i ∣ C i ∧ ¬(P i)^2 ∣ C i) ∧ ¬ P 0 ∣ C 1 ∧
        (∀ i, (sqfullPartK (C i)).natDegree ≤ H) := hGood
  obtain ⟨hMarkers,hIso,hFull⟩ := hGs
  have hRf : Rf.natDegree ≤ 5*H+2 := compactLowFreeze_degree C hR hRh hFull
  have hfit : Rf.natDegree ≤ m := by omega
  obtain ⟨b,hb,hSign⟩ :=
    compactLow_frozen_pair_product hp hπ hZ ha hk hk₀ s Q e hs hQm hQsq hπQ hπA heC he hR hfit w
  let U (i : Fin 2) := compactLowEven π (s i) (Q i) (e i) Z+(π*s i*Q i)*w.val
  let L (i : Fin 2) := (π*s i*Q i)*Rf
  let g (x : degreeLT K (m-Rf.natDegree)) : ℝ :=
    ∏ i, ∏ Q' ∈ irredSuppK (sqfreePartK (C i)),
      (chiMultiPK (C i) {0} Q' (splitPairK (U i+L i*x.val)):ℝ)
  have hPC (i : Fin 2) := compactLowWitnessPool_spec.mp (hPw i)
  have hPi : Function.Injective P := by
    intro i j h
    exact hρ ((hPC i).2.2.1.symm.trans ((congrArg natDegree h).trans (hPC j).2.2.1))
  have hC' (i : Fin 2) := compactLow_actual_row_shape hp hZ (hs i) (hQm i) hk (he i)
  have hmark (i : Fin 2) : P i ∈ irredSuppK (sqfreePartK (C i)) :=
    compactLow_mark_simple (hPC i).1 (hPC i).2.1 (hC' i).1 (hMarkers i).1 (hMarkers i).2
  have hIso' (i : Fin 2) (hi : i ≠ 0) : ¬ P 0 ∣ C i := by
    have h : i = 1 := by fin_cases i <;> simp_all
    rwa [h]
  have hpdeg : (P 0).natDegree = ρ 0 := (hPC 0).2.2.1
  have hg0 := hGap 0
  have hg1 := hGap 1
  have hpdegH : H < (P 0).natDegree := by omega
  have hnoRf : ¬ P 0 ∣ Rf := compactLowFreeze_target_unit C (hPC 0).2.1 hH hpdegH hR hRh hFull
  have hnoπ : ¬ P 0 ∣ π := by
    intro hd
    have hn := natDegree_le_of_dvd hd hp.monic.ne_zero
    rw [hp.natDegree_eq,hpdeg] at hn
    omega
  have hnoL₀ : ¬ P 0 ∣ s 0*Q 0 := by
    intro hd
    apply (hPC 0).2.2.2
    exact hd.trans ⟨((s 1)^2*Q 1)*s 0,by ring⟩
  have hUnit : ¬ P 0 ∣ L 0 := by
    intro hL
    rcases (hPC 0).2.1.prime.dvd_or_dvd hL with h | h
    · rw [mul_assoc] at h
      exact ((hPC 0).2.1.prime.dvd_or_dvd h).elim hnoπ hnoL₀
    · exact hnoRf h
  have hGeom (i : Fin 2) :
      (C i).natDegree+H ≤ m-Rf.natDegree+(P i).natDegree := by
    have h := hGap i
    rw [(hC' i).2.1,(hPC i).2.2.1]
    omega
  have hErase : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have hTail : (∑ i ∈ univ.erase (0:Fin 2), (P i).natDegree)+H ≤ m-Rf.natDegree := by
    rw [hErase,sum_singleton,(hPC 1).2.2.1]
    omega
  have hLeaf := Part41n.marked_dilated_walsh (m := m-Rf.natDegree) (J := H) (0 : Fin 2)
    C P U L (fun i => (hC' i).1) (fun i => (hPC i).1) (fun i => (hPC i).2.1)
    hPi hmark hIso' (hMarkers 0).1 (hMarkers 0).2 hUnit hpdegH.le
    (by omega) hGeom hTail 0 0
  have hG : |wAvg g|^(512:ℕ) ≤
      2 / Real.sqrt ((qK K:ℝ)^(ρ 0)) + 511*((qK K:ℝ)^H)⁻¹ := by
    rw [hpdeg] at hLeaf
    simp only [AddMonoidHom.zero_apply,add_zero,Char2Chowla.Part1.signZ2_zero,
      Int.cast_one,one_mul] at hLeaf
    change |wAvg g|^(512:ℕ) ≤ 2 / Real.sqrt ((qK K:ℝ)^(ρ 0)) +
      ((2:ℝ)^9-1)*((qK K:ℝ)^H)⁻¹ at hLeaf
    rw [show (2:ℝ)^9-1 = 511 by norm_num] at hLeaf
    exact hLeaf
  let u (x : degreeLT K (m-Rf.natDegree)) :=
    ∏ i, (muK (compactLowActualRow (s i) (Q i) (e i) (Z+π*(w.val+Rf*x.val)^2)):ℝ)
  have hEq (x : degreeLT K (m-Rf.natDegree)) : u x = b*g x := hSign x
  have hAvg : wAvg u = b*wAvg g := by
    unfold wAvg
    simp only [hEq,← Finset.mul_sum,mul_div_assoc]
  change |wAvg u|^(512:ℕ) ≤ _
  rw [hAvg,abs_mul]
  exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_le_of_le_one_left (abs_nonneg _) hb) _).trans hG


end
end SuperPolyChar2.Part63
