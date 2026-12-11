import SuperPolyChar2.Part51BadAverage
import SuperPolyChar2.Part51Anchor
import SuperPolyChar2.Part51BinSetup
import SuperPolyChar2.Part51TypeITransfer
import SuperPolyChar2.Part51MobiusMoment
import SuperPolyChar2.Part51Obstruction
import SuperPolyChar2.Part51BoundaryHeight

/-! Uniform outer parameters for the genuine linearized Möbius average. -/

namespace SuperPolyChar2.Part51Main

set_option maxHeartbeats 2000000
set_option maxRecDepth 2048

open Filter Finset Polynomial
open SuperPolyChar2.Part51Schedule SuperPolyChar2.Part51BadAverage
open Char2Chowla.Part27a1
open SuperPolyChar2.Part39a SuperPolyChar2.Part50SwanBridge
open Char2Chowla.Part27a3A
open scoped Classical

/-- Uniform, deliberately loose integer budgets. The conductor bound is
formulated in terms of the complete coefficient height. -/
theorem small_height_windows {n h qdeg N t ell H a b : ℕ}
    (hn : 1024 ≤ n) (hHeight : 32*(h+1) ≤ ell)
    (hEll : 32*ell ≤ n) (hH : 128*(H+1) ≤ n) (hHL : H ≤ ell)
    (hq : qdeg ≤ h) (ha : a ≤ h) (hb : b ≤ h)
    (hN : N = (n+qdeg)/2) (ht : t = (n+1-qdeg)/2) :
    let Dmax := N+h
    let Fbudget := frozenWidth a H
    2 ≤ N ∧ (n:ℝ)/4 ≤ N ∧ 2*ell ≤ N ∧ 4*H+1 ≤ N ∧
    2*ell+Fbudget ≤ t ∧ 2*(2*ell+Fbudget+(N-t)) ≤ N ∧
    2*(Dmax-N) ≤ N ∧ Dmax+2*H ≤ 2*N ∧
    2*Dmax ≤ 3*(t-2*ell-Fbudget) ∧
    N-t ≤ h ∧ a ≤ h ∧ b ≤ N-H+1 ∧
    2*H ≤ 2*ell ∧ a+2*ell ≤ n ∧ h ≤ n-2*ell ∧ 4*ell ≤ n := by
  dsimp only [frozenWidth]
  have hN' : n ≤ 4*N := by omega
  refine ⟨by omega, ?_, by omega, by omega, ?_, ?_, by omega, by omega, ?_,
    by omega, ha, by omega, by omega, by omega, by omega, by omega⟩
  · have hr : (n:ℝ) ≤ 4*(N:ℝ) := by exact_mod_cast hN'
    linarith
  · omega
  · omega
  · omega

/-- For small enough relative height, the analytic cutoffs have all the
integer slack required by the physical bins. Larger height is paid for
by the trivial bound; no coefficient-dependent start point is needed. -/
theorem eventually_small_height_windows {q C : ℝ} (hq : 1 < q) (hC : 32 ≤ C)
    (hCQ : 2/Real.log q+1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, 1024 ≤ n ∧ ∀ h : ℕ,
      ((h+1:ℕ):ℝ) ≤ n/(64*(C+1)) →
      let ell := pivotCutoff C (h+1) n
      let H := tailCutoff q n
      32*(h+1) ≤ ell ∧ 32*ell ≤ n ∧ 128*(H+1) ≤ n ∧ H ≤ ell := by
  have hcp : 0 < C+1 := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hlog := Real.log_pos hq
  filter_upwards [eventually_log_add_one_le (Real.log q / 65536) (by positivity),
    eventually_scale_le (1/(128*(C+1))) (by positivity),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1,
    eventually_ge_atTop (1024:ℕ)] with n hln hscale hlg0 hn
  refine ⟨hn,?_⟩
  intro h hh
  dsimp only
  let ell := pivotCutoff C (h+1) n
  let H := tailCutoff q n
  have hn' : (1024:ℝ) ≤ n := by exact_mod_cast hn
  have hbot := (pivotCutoff_bounds hC0 (h+1) n).1
  have htop := (pivotCutoff_bounds hC0 (h+1) n).2
  have hs0 := scale_nonneg n
  have hell0 : 32*((h+1:ℕ):ℝ) ≤ ell := by
    change C*(((h+1:ℕ):ℝ)+scale n) ≤ ell at hbot
    nlinarith only [mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (h+1) (α := ℝ)),
      mul_nonneg hC0 hs0,hbot]
  have hch : C*(((h+1:ℕ):ℝ)) ≤ (n:ℝ)/64 := by
    have hm := (le_div_iff₀ (show 0 < 64*(C+1) by positivity)).mp hh
    nlinarith only [hm,Nat.cast_nonneg (h+1) (α := ℝ)]
  have hcs : C*scale n ≤ (n:ℝ)/128 := by
    have hm : scale n * (128*(C+1)) ≤ (n:ℝ) := by
      have hp : (1:ℝ)/(128*(C+1))*(n:ℝ) = n/(128*(C+1)) := by ring
      rw [hp] at hscale
      exact (le_div_iff₀ (by positivity)).mp hscale
    nlinarith only [hm,hs0]
  have hell1 : (32:ℝ)*(ell:ℝ) ≤ n := by
    change (ell:ℝ) < C*(((h+1:ℕ):ℝ)+scale n)+1 at htop
    linarith only [hch,hcs,htop,hn']
  have hHtop := (tailCutoff_bounds hq n).1
  have haux : 2*Real.log ((n:ℝ)+1)/Real.log q ≤ (n:ℝ)/32768 := by
    apply (div_le_iff₀ hlog).mpr
    linarith only [hln]
  have hH1 : (128:ℝ)*((H:ℝ)+1) ≤ n := by
    change (H:ℝ) < 2*Real.log ((n:ℝ)+1)/Real.log q + 1 at hHtop
    linarith only [haux,hHtop,hn']
  have hH2 : (H:ℝ) ≤ ell := by
    have hp : (0:ℝ) < n := by linarith
    have hlg : 1 ≤ Real.log ((n:ℝ)+1) :=
      hlg0.trans (Real.log_le_log hp (by linarith))
    have hlgN : Real.log ((n:ℝ)+1) ≤ n := by
      have hr := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity)
      linarith
    have hproduct : Real.log ((n:ℝ)+1) ≤ scale n := by
      unfold scale
      apply (Real.le_sqrt (by linarith) (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hlgN (show 0 ≤ Real.log ((n:ℝ)+1) by linarith)]
    have hHscale : (H:ℝ) ≤ (2/Real.log q+1)*scale n := by
      change (H:ℝ) < 2*Real.log ((n:ℝ)+1)/Real.log q+1 at hHtop
      have h' := mul_le_mul_of_nonneg_left hproduct (show 0 ≤ 2/Real.log q by positivity)
      rw [div_mul_eq_mul_div] at h'
      have h'' : 1 ≤ scale n := hlg.trans hproduct
      linarith only [hHtop,h',h'']
    change C*(((h+1:ℕ):ℝ)+scale n) ≤ ell at hbot
    nlinarith only [hHscale,hbot,mul_le_mul_of_nonneg_right hCQ hs0,
      mul_nonneg hC0 (Nat.cast_nonneg (h+1) (α := ℝ))]
  exact ⟨by exact_mod_cast hell0,by exact_mod_cast hell1,by exact_mod_cast hH1,by exact_mod_cast hH2⟩

section MonicLayer

open Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open SuperPolyChar2.Part51 SuperPolyChar2.Part51Mobius
open SuperPolyChar2.Part32a Part51APFibres

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] SuperPolyChar2.Part51Mobius.sumBoxFintype
attribute [local instance] SuperPolyChar2.Part51Mobius.sumMonicFintype

/-- Fibre cardinality with the classical decidability used by the
pushforward counting API. -/
noncomputable def monicFibreCard {n N : ℕ} (p : MonicDegK K n → degreeLT K N)
    (b : degreeLT K N) : ℕ :=
  @Fintype.card {F // p F = b}
    (@Subtype.fintype (MonicDegK K n) (fun F => p F = b)
      (fun a => Classical.propDecidable (p a = b)) (sumMonicFintype n))

/-- Both parities have the same affine homogeneous odd-coordinate
parameter, with the correct number of monic inputs above every value. -/
theorem monic_odd_layer_box {n N : ℕ} {Q : K[X]} (hQ : Q.Monic)
    (hQs : Squarefree Q) (hQn : Q.natDegree ≤ n) (hN : N = (n+Q.natDegree)/2) :
    ∃ (lead : K[X]) (p : MonicDegK K n → degreeLT K N),
      (lead = 0 ∨ lead = X^N) ∧
      (∀ F, split1K (Q*F.1) = lead+(p F).1) ∧
      ∀ b, monicFibreCard p b = qK K^((n+1-Q.natDegree)/2) := by
  classical
  by_cases hpar : n+Q.natDegree = 2*N
  · let M (F : MonicDegK K n) : MonicDegK K (2*N) :=
      ⟨Q*F.1,hQ.mul F.2.1,by rw [natDegree_mul hQ.ne_zero F.2.1.ne_zero,F.2.2,add_comm,hpar]⟩
    let p (F : MonicDegK K n) := ((frobSplitEquivEvenK (K := K) N) (M F)).2
    have hp (F : MonicDegK K n) : (p F).1 = split1K (Q*F.1) := rfl
    refine ⟨0,p,Or.inl rfl,fun F => by simp [hp F],?_⟩
    exact odd_coordinate_uniform hQ hQs hQn p Subtype.val Subtype.val_injective hp
      (by rw [card_degreeLTK,←hN])
  · have hpar' : n+Q.natDegree = 2*N+1 := by omega
    let M (F : MonicDegK K n) : MonicDegK K (2*N+1) :=
      ⟨Q*F.1,hQ.mul F.2.1,by rw [natDegree_mul hQ.ne_zero F.2.1.ne_zero,F.2.2,add_comm,hpar']⟩
    let e := degreeLTEquivMonicDegK K N
    let p (F : MonicDegK K n) := e.symm (((frobSplitEquivOddK (K := K) N) (M F)).2)
    let v (x : degreeLT K N) : K[X] := X^N+x.1
    have hp (F : MonicDegK K n) : v (p F) = split1K (Q*F.1) :=
      congrArg Subtype.val (e.apply_symm_apply (((frobSplitEquivOddK (K := K) N) (M F)).2))
    refine ⟨X^N,p,Or.inr rfl,fun F => (hp F).symm,?_⟩
    exact odd_coordinate_uniform hQ hQs hQn p v
      (fun _ _ h => Subtype.ext (add_left_cancel h)) hp (by rw [card_degreeLTK,←hN])

/-- Exact normalization: there is no loss from the odd-coordinate
projection or the shift to the homogeneous box. -/
theorem monic_odd_box_bad_mass {n N : ℕ} {Q : K[X]}
    (p : MonicDegK K n → degreeLT K N)
    (hp : ∀ b, monicFibreCard p b = qK K^((n+1-Q.natDegree)/2))
    (bad : degreeLT K N → Prop) :
    (((univ : Finset (MonicDegK K n)).filter (fun a => bad (p a))).card:ℝ) /
      Fintype.card (MonicDegK K n) =
      (((univ : Finset (degreeLT K N)).filter bad).card:ℝ)/(qK K:ℝ)^N := by
  classical
  have hq := pow_pos (qK_pos (K := K)) ((n+1-Q.natDegree)/2)
  simpa only [card_degreeLTK,Nat.cast_pow] using uniform_bad_density p bad _ hq hp

end MonicLayer

section GoodFibre

open Char2Chowla.Part27b1A Char2Chowla.Part27b2A Char2Chowla.Part27a3A
open SuperPolyChar2.Part51 SuperPolyChar2.Part51Mobius SuperPolyChar2.Part51VdC
open SuperPolyChar2.Part51GoodParameters SuperPolyChar2.Part51BinSetup SuperPolyChar2.Part51Anchor
open SuperPolyChar2.Part41a
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] SuperPolyChar2.Part51Mobius.sumBoxFintype
attribute [local instance] SuperPolyChar2.Part51Mobius.sumMonicFintype

/-- For a genuinely good reduced derivative, the complete average on the
monic input fibre decays. The proof constructs the pivot, frozen part,
two direction boxes, and the actual infinity budget. -/
theorem good_fibre_small_height {d n N t ell H dMax h : ℕ} (S Q B g D₁ : K[X])
    (c : Fin (d+1) → K[X]) (hc : c (Fin.last d) ≠ 0) (F : MonicDegK K n)
    (hA : S^2*Q ≠ 0) (hg : g ∣ S^2*Q) (hD : g*D₁ = split1K (S^2*Q*F.1+B))
    (ht : t = (n+1-Q.natDegree)/2) (hQn : Q.natDegree ≤ n)
    (hgood : ¬ BadReduced N (2*ell) (topStart N t (2*ell) (S^2*Q).natDegree H) H D₁)
    (hmax : D₁.natDegree ≤ dMax)
    (hcap : 2*ell+frozenWidth (S^2*Q).natDegree H ≤ t)
    (hwin : 2*(2*ell+frozenWidth (S^2*Q).natDegree H+(N-t)) ≤ N)
    (hN : 2 ≤ N)
    (hbudget : 2*dMax ≤ 3*(t-2*ell-frozenWidth (S^2*Q).natDegree H))
    (hS : 2*S.natDegree+Q.natDegree+2*ell ≤ n) (hB : B.natDegree < 2*n)
    (hC : ∀ j, (c j).natDegree ≤ h) (hhn : h ≤ n-2*ell)
    (hhd : (c (Fin.last d)).natDegree ≤ N-H+1)
    (hL : max (max 1 (S^2*Q).natDegree) (max (c (Fin.last d)).natDegree (2*H)) ≤ 2*ell)
    (h4 : 4*ell ≤ n) (hell : 0 < ell) (hq : 2 ≤ (qK K:ℝ))
    (hn : 1+32*(2:ℝ)^(d+1) ≤ (n:ℝ))
    (hWeyl : 144*(n:ℝ)*Real.log n/Real.log (qK K:ℝ) ≤ (ell:ℝ)^2) :
    |wAvg (fun U : degreeLT K ((n+1-Q.natDegree)/2) =>
      (muK (linearized 1 (S^2*Q) B c (F.1+Q*U.1^2)) : ℝ))| ≤
      2*(n:ℝ)^(-(9:ℝ)/4) := by
  classical
  let A := S^2*Q
  change 2*ell+frozenWidth A.natDegree H ≤ t at hcap
  change 2*(2*ell+frozenWidth A.natDegree H+(N-t)) ≤ N at hwin
  change 2*dMax ≤ 3*(t-2*ell-frozenWidth A.natDegree H) at hbudget
  change ¬BadReduced N (2*ell) (topStart N t (2*ell) A.natDegree H) H D₁ at hgood
  let R := freezeModulus A 1 g D₁
  let D := g*D₁
  let m := t-R.natDegree-ell
  obtain ⟨hD₁,hDl,hSmall,hLarge,hSq⟩ := not_badReduced_data hgood
  have hA1 : A*(1:K[X]) ≠ 0 := by simpa only [mul_one] using hA
  have hg1 : g ∣ A*(1:K[X]) := by simpa only [mul_one] using hg
  have hg0 : g ≠ 0 := fun hz => hA (by simpa [hz] using hg)
  have hD0 : D ≠ 0 := mul_ne_zero hg0 hD₁
  have hR : R.Monic := freezeModulus_monic (g := g) hA1 hD₁
  have hRd : R.natDegree ≤ frozenWidth A.natDegree H := by
    have hh := freezeModulus_degree_le (D := D₁) hA1 hg1
    simp only [mul_one] at hh
    change R.natDegree ≤ 2+4*A.natDegree+2*(sqfullPartK D₁).natDegree at hh
    unfold frozenWidth
    omega
  have hMt : R.natDegree + m + ell = t := by dsimp [m]; omega
  have hm : 0 < m := by dsimp [m]; omega
  obtain ⟨_,_,_,hTop,_⟩ := topStart_geometry hN hcap hwin
  have hSmall' (P : K[X]) (hp : P ∈ irredSuppK D₁) :
      P.natDegree+2*ell+(2+4*(A*1).natDegree+2*(2*H)) ≤ t := by
    have hx := hSmall P hp
    simp only [mul_one]
    unfold frozenWidth at hTop
    omega
  have hBudget' : 2*D₁.natDegree ≤ 3*(t-2*ell-(2+4*(A*1).natDegree+2*(2*H))) := by
    simp only [mul_one]
    unfold frozenWidth at hbudget
    omega
  obtain ⟨P,⟨x⟩,hPA,hPc⟩ := exists_bin_setup (mBase := t) (mLive := m) (ell := ell) (H := 2*H)
    hA1 hc hg1 hD₁ hLarge hSmall' (by simpa only [mul_one] using hL) hSq hBudget' (by change t ≤ m+R.natDegree+ell; omega)
  let _ : Fact (Irreducible P) := ⟨x.pivot_irreducible⟩
  let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
  let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
  obtain ⟨hscaled,hPq,hscaledc⟩ := x.pivot_scaled_inputs hD0 (mul_one A) hPA hPc
  have hDdeg : D₁.natDegree ≤ D.natDegree := natDegree_le_of_dvd (dvd_mul_of_dvd_right (dvd_refl D₁) g) hD0
  apply fixed_fibre_from_frozen_boxes S Q B c F hR m ell
  · rw [natDegree_X_pow,← ht]
    omega
  · intro r b
    let U := r.1+R*X^m*b.1
    have hU : U ∈ degreeLT K t := by
      have hh := ((boxFreezeEquiv hR m ell).symm (r,(0,b))).property
      rw [boxFreezeEquiv_symm_val,ZeroMemClass.coe_zero,zero_add,←mul_assoc] at hh
      change U ∈ degreeLT K (R.natDegree+((X^m:K[X]).natDegree+ell)) at hh
      rwa [natDegree_X_pow,←add_assoc,hMt] at hh
    obtain ⟨hTop,hDeg,hGap⟩ := fixed_box_degrees S Q B F.1 U R D c hc F.2.1 F.2.2 hU
      (by omega) hMt.le hm hell hS hB (fun j => (hC j).trans hhn) hD0 hD
    let E := evenDriver (boxIncl m) S Q B F.1 U R c
    let e := (E 0).natDegree-D.natDegree-1
    have hrel : (E 0).natDegree = D.natDegree+e+1 := by
      have hh := hDeg 0
      change D.natDegree < (E 0).natDegree at hh
      dsimp only [e]
      omega
    have hab : (c (Fin.last d)).natDegree ≤ D.natDegree+1 := by
      exact hhd.trans (by omega)
    obtain ⟨k,hv,hlen,_,hk⟩ := two_bin_anchor_budget hell h4 (hTop.symm.trans hrel) hab
    have hf := actual_anchored_good_box_decay (d := d+1) (m := m) (ell := ell) (by omega) k
      x.M1 x.M2 S Q B F.1 U R D P c x.s1 x.s2 x.s0 hD0 x.subset1 x.subset2 x.subset0
      x.simple1 x.simple2 (fun _ hp => x.M1_dvd hp) (fun _ hp => x.M2_dvd hp) x.frozen
      x.disjoint12 x.disjoint120 x.pivotNotMem x.cover x.M1_monic x.M2_monic
      x.M1_pivot_coprime x.M2_pivot_coprime x.width1 x.width2 x.pivotLarge x.pivotWidth
      x.pivotSimple x.pivot_sqfreePart x.pivot_monic hscaled (x.pivot_dLocal_ne_zero hD0)
      hPq x.pivotUnfrozen (by
        have hidx : (⟨d+1-1,by omega⟩ : Fin (d+1)) = Fin.last d := by apply Fin.ext; simp
        rwa [hidx]) e ((2:ℕ)^(d+1)*ell)
      hv hDeg hrel hGap hlen (n:ℝ) hq (by exact_mod_cast hell) hn hk
      (by rw [← mul_div_assoc]; exact hWeyl)
    rw [natDegree_X_pow]
    have heq (w : degreeLT K m) :
        linearized 1 (S^2*Q) B c (F.1+Q*(r.1+R*(w.1+X^m*b.1))^2) =
        (evenDriver (Part51Anchor.boxIncl m) S Q B F.1 U R c w)^2+X*D^2 := by
      have hshift : r.1+R*(w.1+X^m*b.1) = U+R*Part51Anchor.boxIncl m w := by
        change r.1+R*(w.1+X^m*b.1) = (r.1+R*X^m*b.1)+R*w.1
        ring
      rw [hshift]
      conv_lhs =>
        rw [frobenius_split_exists_K (linearized 1 (S^2*Q) B c (F.1+Q*(U+R*Part51Anchor.boxIncl m w)^2))]
      rw [fixed_odd_coordinate,←hD]
      rfl
    have hfun : (fun w : degreeLT K m =>
        (muK (linearized 1 (S^2*Q) B c (F.1+Q*(r.1+R*(w.1+X^m*b.1))^2)) : ℝ)) =
        (fun w : degreeLT K m =>
          (muK ((evenDriver (Part51Anchor.boxIncl m) S Q B F.1 U R c w)^2+X*D^2) : ℝ)) := by
      funext w
      rw [heq]
    rw [hfun]
    exact hf

end GoodFibre

section SmallHeight

open Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open SuperPolyChar2.Part51 SuperPolyChar2.Part51Mobius SuperPolyChar2.Part51TypeITransfer
open SuperPolyChar2.Part41a SuperPolyChar2.Part32a Part51APFibres Part51Anchor
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] SuperPolyChar2.Part51Mobius.sumBoxFintype
attribute [local instance] SuperPolyChar2.Part51Mobius.sumMonicFintype

/-- Concrete finite inequality, before the real-valued schedule absorbs the
population error. It holds on the full monic layer. -/
theorem monic_mu_small_height {d n h ell H : ℕ} {S Q B : K[X]} (c : Fin (d+1) → K[X])
    (hc : c (Fin.last d) ≠ 0) (hS : S.Monic) (hQ : Q.Monic) (hQs : Squarefree Q)
    (hAh : (S^2*Q).natDegree ≤ h) (hBh : B.natDegree ≤ h) (hCh : ∀ j, (c j).natDegree ≤ h)
    (hn : 1024 ≤ n) (hHeight : 32*(h+1) ≤ ell)
    (hEll : 32*ell ≤ n) (hH : 128*(H+1) ≤ n) (hHL : H ≤ ell)
    (hq : 2 ≤ (qK K:ℝ)) (hnd : 1+32*(2:ℝ)^(d+1) ≤ (n:ℝ))
    (hWeyl : 144*(n:ℝ)*Real.log n/Real.log (qK K:ℝ) ≤ (ell:ℝ)^2) :
    let N := (n+Q.natDegree)/2
    |monicAvg n (fun F => (muK (linearized 1 (S^2*Q) B c F) : ℝ))| ≤
      140*((ell:ℝ)+(h+1:ℕ))/N + 6*(ell:ℝ)/((N:ℝ)-H) + (1+2*tailConst K)*((qK K:ℝ)^H)⁻¹ +
        2*(n:ℝ)^(-(9:ℝ)/4) := by
  classical
  intro N
  let A := S^2*Q
  let t := (n+1-Q.natDegree)/2
  let Dmax := N+h
  let aTop := topStart N t (2*ell) A.natDegree H
  have hA : A ≠ 0 := mul_ne_zero (pow_ne_zero _ hS.ne_zero) hQ.ne_zero
  have hAdeg : A.natDegree = 2*S.natDegree+Q.natDegree := by
    simp [A,natDegree_mul (pow_ne_zero _ hS.ne_zero) hQ.ne_zero,natDegree_pow]
  change A.natDegree ≤ h at hAh
  have hQh : Q.natDegree ≤ h := by omega
  have hQn : Q.natDegree ≤ n := by omega
  obtain ⟨hmN,_,h2ell,hHN,hcap,hwin,hGap,hTail,hBudget,hNt,_,hhd,hHL₂,hAell,hhEll,h4⟩ :=
    small_height_windows hn hHeight hEll hH hHL hQh hAh (hCh (Fin.last d)) (N := N) (t := t)
      rfl rfl
  obtain ⟨g,S₁,b,_,hgm,hSm,hSg,hBb,hcop⟩ :=
    exists_monic_reduced_residue (b := split1K B) hS
  have hg : g ∣ A := dvd_mul_of_dvd_left ((show g ∣ S from ⟨S₁,hSg⟩).trans (dvd_pow_self S (by decide : 2 ≠ 0))) Q
  have hS₁ : S₁.natDegree ≤ h :=
    (natDegree_le_of_dvd ⟨g, by rwa [mul_comm]⟩ hS.ne_zero).trans (by omega)
  have hb : b.natDegree ≤ h := by
    by_cases hb : b = 0
    · simp [hb]
    · have hB₀ : split1K B ≠ 0 := hBb.symm ▸ mul_ne_zero hgm.ne_zero hb
      have hb' : b.natDegree ≤ (split1K B).natDegree :=
        natDegree_le_of_dvd (⟨g, by rwa [mul_comm]⟩) hB₀
      have hb'' := odd_coordinate_degree hB₀
      omega
  obtain ⟨lead,p,hLead,hp,hPu⟩ := monic_odd_layer_box hQ hQs hQn (N := N) rfl
  let B₁ := S₁*lead+b
  have hcop₁ : IsCoprime S₁ B₁ := by
    obtain ⟨u,v,huv⟩ := hcop
    exact ⟨u-v*lead,v,by dsimp [B₁]; linear_combination huv⟩
  have hB₁ : B₁.natDegree ≤ Dmax := by
    have hle : lead.natDegree ≤ N := by rcases hLead with rfl|rfl <;> simp
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by omega)
    · omega
  let D₁ := fun x : degreeLT K N => S₁*x.1+B₁
  have hDmax (x : degreeLT K N) : (D₁ x).natDegree ≤ Dmax :=
    (ap_natDegree_le S₁ B₁ x).trans (max_le (by omega) hB₁)
  let bad := fun D : K[X] => ∃ D' : K[X], D = g*D' ∧ BadReduced N (2*ell) aTop H D'
  have hd (F : MonicDegK K n) :
      split1K (linearized 1 A B c F.1) = g*D₁ (p F) := by
    rw [odd_linearized,show A=S^2*Q from rfl,hSg,odd_typeI_fixed_factor _ _ _ _ _ _ hBb,hp]
    dsimp [D₁,B₁]
    ring
  have hBad (F : MonicDegK K n) :
      bad (split1K (linearized 1 A B c F.1)) ↔ BadReduced N (2*ell) aTop H (D₁ (p F)) := by
    rw [hd]
    constructor
    · rintro ⟨D',he,hb⟩
      rwa [mul_left_cancel₀ hgm.ne_zero he]
    · exact fun hh => ⟨_,rfl,hh⟩
  have hPos : 0 < ell := by omega
  have hGood (F : MonicDegK K n) (hno : ¬bad (split1K (linearized 1 A B c F.1))) :
      |wAvg (fun U : degreeLT K t =>
        (muK (linearized 1 A B c (F.1+Q*U.1^2)) : ℝ))| ≤ 2*(n:ℝ)^(-(9:ℝ)/4) := by
    have hno' : ¬BadReduced N (2*ell) aTop H (D₁ (p F)) := fun hh => hno ((hBad F).mpr hh)
    have hd' : g*D₁ (p F) = split1K (S^2*Q*F.1+B) := by rw [←hd,odd_linearized]
    apply good_fibre_small_height S Q B g (D₁ (p F)) c hc F hA hg hd' (t := t)
      rfl hQn hno' (hDmax _) hcap hwin hmN hBudget
    · change A.natDegree+2*ell ≤ n at hAell
      omega
    · omega
    · exact hCh
    · exact hhEll
    · exact hhd
    · exact max_le (max_le (by omega) (by change A.natDegree ≤ 2*ell; omega))
        (max_le (by have := hCh (Fin.last d); omega) hHL₂)
    · exact h4
    · exact hPos
    · exact hq
    · exact hnd
    · exact hWeyl
  have hM := monic_mobius_good_bad S Q B c hS.ne_zero hQ hQs bad _ (by positivity) hGood
  have hρ := density_double_width (K := K) (a := A.natDegree) (conductor := h+1) (a₀ := 0) (x₀ := 0) (y₀ := 0) (z₀ := 0)
    hmN h2ell hHN (by omega) hcap hwin hGap hTail
    (by omega : A.natDegree ≤ 0+(h+1)) (by omega : N-t ≤ 0+(h+1))
    (by dsimp [Dmax]; omega : Dmax-N ≤ 0+(h+1)) (by omega)
    hSm hcop₁ (by omega) hDmax
  have hmass := monic_odd_box_bad_mass (Q := Q) p hPu
    (fun x => BadReduced N (2*ell) aTop H (D₁ x))
  change |wAvg (fun F : MonicDegK K n => (muK (linearized 1 A B c F.1) : ℝ))| ≤
    _ + (((univ : Finset (MonicDegK K n)).filter
      (fun F => bad (split1K (linearized 1 A B c F.1)))).card : ℝ) /
        Fintype.card (MonicDegK K n) at hM
  simp_rw [hBad] at hM
  rw [hmass] at hM
  have hM' := hM.trans (add_le_add (le_refl _) hρ)
  have hEq : monicAvg n (fun F => (muK (linearized 1 A B c F) : ℝ)) =
      wAvg (fun F : MonicDegK K n => (muK (linearized 1 A B c F.1) : ℝ)) := by
    unfold monicAvg wAvg
    rw [card_monicDegK,Nat.cast_pow]
  rw [hEq]
  exact hM'.trans_eq (add_comm ..)

end SmallHeight

section Uniform

open Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open SuperPolyChar2.Part51 SuperPolyChar2.Part51Mobius SuperPolyChar2.Part51TypeITransfer
open SuperPolyChar2.FrobObstruction
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Genuine height-uniform Möbius estimate in the boundary-free case,
before removing the harmless normalization of the linear coefficient. -/
theorem uniform_monic_square_factor {d : ℕ} :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (S Q B : K[X]) (c : Fin (d+1) → K[X]) (h n : ℕ),
      S.Monic → Q.Monic → Squarefree Q → c (Fin.last d) ≠ 0 →
      (S^2*Q).natDegree ≤ h → B.natDegree ≤ h → (∀ j, (c j).natDegree ≤ h) → 0 < n →
      |monicAvg n (fun F => (muK (linearized 1 (S^2*Q) B c F) : ℝ))| ≤
        C₁ * ((h:ℝ)+1+decayScale n)/n := by
  let q : ℝ := qK K
  have hq : 1 < q := by
    change (1:ℝ) < (qK K:ℝ)
    exact_mod_cast (Fintype.one_lt_card (α := K))
  have hq₂ : 2 ≤ q := by
    change (2:ℝ) ≤ (qK K:ℝ)
    exact_mod_cast (show 2 ≤ qK K from Fintype.one_lt_card)
  let C := max 32 (max (2/Real.log q+1) (Real.sqrt (144/Real.log q)))
  have hC : 32 ≤ C := le_max_left ..
  have hCQ : 2/Real.log q+1 ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hC0 : 0 ≤ C := by linarith
  have hW : 144/Real.log q ≤ C^2 := by
    have hh : Real.sqrt (144/Real.log q) ≤ C := (le_max_right ..).trans (le_max_right ..)
    have hs : (Real.sqrt (144/Real.log q))^2 = 144/Real.log q := Real.sq_sqrt (by positivity)
    rw [←hs]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hh _
  have htc : 0 ≤ 1+2*tailConst K := by unfold tailConst; positivity
  let C₂ := max (64*(C+1)) ((4*140+8*6)*(2*C+2)+(1+2*tailConst K)+0+2)
  have hC₂ : 0 ≤ C₂ := by
    dsimp [C₂]
    exact (by positivity : 0 ≤ 64*(C+1)).trans (le_max_left _ _)
  have hEvent : ∀ᶠ n : ℕ in atTop,
      (1024 ≤ n ∧ ∀ h : ℕ, ((h+1:ℕ):ℝ) ≤ n/(64*(C+1)) →
        let ell := pivotCutoff C (h+1) n
        let H := tailCutoff q n
        32*(h+1) ≤ ell ∧ 32*ell ≤ n ∧ 128*(H+1) ≤ n ∧ H ≤ ell) ∧
      (1+32*(2:ℝ)^(d+1) ≤ (n:ℝ)) ∧
      (∀ (m N : ℕ) (x : ℝ), (n:ℝ)/4 ≤ N → |x| ≤ 1 →
        ((m:ℝ) ≤ n/(64*(C+1)) →
          |x| ≤ 140*((pivotCutoff C m n:ℝ)+m)/N +
            6*(pivotCutoff C m n:ℝ)/((N:ℝ)-tailCutoff q n) +
            (1+2*tailConst K)*(q^tailCutoff q n)⁻¹ + 0*(q^N)⁻¹ + 2*(n:ℝ)^(-(9/4):ℝ)) →
        |x| ≤ C₂*targetRate m n) := by
    exact (eventually_small_height_windows hq hC hCQ).and
      (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _).and
      (eventually_uniform_rate hC0 hq (by norm_num) (by norm_num) htc (by norm_num)))
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 hEvent
  refine ⟨max C₂ (n₀:ℝ),hC₂.trans (le_max_left ..),?_⟩
  intro S Q B c h n hS hQ hQs hc hA hB hCoeff hn
  let f := fun F => (muK (linearized 1 (S^2*Q) B c F) : ℝ)
  have hf : |monicAvg n f| ≤ 1 := abs_monicAvg_le_one _ _ (fun _ => abs_muK_real_le_one _)
  have hR : targetRate (h+1) n = ((h:ℝ)+1+decayScale n)/n := by
    simp [targetRate,decayScale]
  rw [mul_div_assoc,←hR]
  change |monicAvg n f| ≤ _
  by_cases hh : n₀ ≤ n
  · obtain ⟨⟨hn',hwin⟩,hnd,hrate⟩ := hn₀ n hh
    let N := (n+Q.natDegree)/2
    have hN : (n:ℝ)/4 ≤ N := by
      have hh' : n ≤ 4*N := by dsimp [N]; omega
      have hh'' : (n:ℝ) ≤ 4*(N:ℝ) := by exact_mod_cast hh'
      linarith
    refine (hrate (h+1) N (monicAvg n f) hN hf ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (targetRate_nonneg _ _))
    intro hs
    obtain ⟨h1,h2,h3,h4⟩ := hwin h hs
    simpa only [zero_mul,add_zero,show (-(9:ℝ)/4) = -(9/4) by ring] using
      (monic_mu_small_height c hc hS hQ hQs hA hB hCoeff hn' h1 h2 h3 h4 hq₂ hnd
        (weyl_cutoff_square hq hC0 hW (h+1) n))
  · have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    have hnle : (n:ℝ) ≤ n₀ := by exact_mod_cast (le_of_lt (lt_of_not_ge hh))
    refine hf.trans ?_
    rw [hR,←mul_div_assoc,le_div_iff₀ hnpos,one_mul]
    have hm : 1 ≤ (h:ℝ)+1+decayScale n := by
      unfold decayScale
      linarith only [Nat.cast_nonneg (α := ℝ) h, Real.sqrt_nonneg ((n:ℝ)*Real.log n)]
    calc
      _ ≤ (n₀:ℝ) := hnle
      _ ≤ max C₂ (n₀:ℝ) := le_max_right ..
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hm

/-- Normalize the linear coefficient by one nonzero scalar. Its square
root acts on every linearized coefficient, so the original Möbius values
are unchanged and the height is not increased. -/
theorem normalize_boundary_free {d : ℕ} {A B : K[X]} (hA : A ≠ 0) (c : Fin d → K[X]) :
    ∃ S Q B' : K[X], ∃ c' : Fin d → K[X],
      S.Monic ∧ Q.Monic ∧ Squarefree Q ∧ (S^2*Q).natDegree = A.natDegree ∧
      B'.natDegree = B.natDegree ∧ (∀ j, (c' j).natDegree = (c j).natDegree) ∧
      (∀ j, c j ≠ 0 → c' j ≠ 0) ∧
      ∀ F, muK (linearized 1 A B c F) = muK (linearized 1 (S^2*Q) B' c' F) := by
  let u := A.leadingCoeff⁻¹
  have hu : u ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hA)
  let A' := Polynomial.C u*A
  have hAm : A'.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hA))
  obtain ⟨Q,S,hQ,hQs,hS,hfac⟩ := exists_sqfree_core_mul_sq hAm.ne_zero
  have hSm : S.Monic := by
    unfold Monic
    have hh := congrArg leadingCoeff hfac
    change A'.leadingCoeff = (Q*S^2).leadingCoeff at hh
    rw [hAm,leadingCoeff_mul,hQ,one_mul,leadingCoeff_pow] at hh
    simpa only [sqrtK_sq,map_one] using (congrArg (sqrtK (K := K)) hh).symm
  let r := sqrtK u
  have hr : r ≠ 0 := fun h => hu ((sqrtK_eq_zero_iff _).mp h)
  let B' := Polynomial.C u*B
  let c' := fun j => Polynomial.C r*c j
  refine ⟨S,Q,B',c',hSm,hQ,hQs,?_,natDegree_C_mul hu,fun _ => natDegree_C_mul hr,?_,?_⟩
  · rw [mul_comm,←hfac]
    exact natDegree_C_mul hu
  · exact fun j hj => mul_ne_zero (C_ne_zero.mpr hr) hj
  · intro F
    have he : linearized 1 (S^2*Q) B' c' F =
        Polynomial.C u*linearized 1 A B c F := by
      rw [mul_comm (S^2) Q,←hfac]
      have hu' : (Polynomial.C r : K[X])^2 = Polynomial.C u := by
        rw [←map_pow,show r^2 = u from sq_sqrtK u]
      simp only [linearized,one_mul,A',B',c',mul_pow,hu',mul_add,mul_sum]
      ring
    rw [he,muK_C_mul hu]

end Uniform

section BoundaryFree

open SuperPolyChar2.Part51 SuperPolyChar2.Part51TypeITransfer
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Height-uniform boundary-free Möbius estimate, including nonmonic and
nonsquarefree linear coefficients. -/
theorem uniform_boundary_free_mu (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A B : K[X]) (c : Fin (d+1) → K[X]) (h n : ℕ),
      HeightLE 1 A B c h → A ≠ 0 → c (Fin.last d) ≠ 0 → 0 < n →
      |monicAvg n (fun F => (muK (linearized 1 A B c F) : ℝ))| ≤
        C*((h:ℝ)+1+decayScale n)/n := by
  obtain ⟨C,hC,hf⟩ := uniform_monic_square_factor (K := K) (d := d)
  refine ⟨C,hC,?_⟩
  intro A B c h n hheight hA hc hn
  obtain ⟨S,Q,B',c',hS,hQ,hQs,hAde,hBde,hcde,hcne,hEq⟩ := normalize_boundary_free hA c
  obtain ⟨_,hAde',hBde',hcde'⟩ := hheight
  have he : (fun F => (muK (linearized 1 A B c F) : ℝ)) =
      (fun F => (muK (linearized 1 (S^2*Q) B' c' F) : ℝ)) := by
    funext F
    exact_mod_cast hEq F
  rw [he]
  exact hf S Q B' c' h n hS hQ hQs (hcne _ hc)
    (hAde.trans_le hAde') (hBde.trans_le hBde') (fun j => (hcde j).trans_le (hcde' j)) hn

end BoundaryFree

section FullMu

open SuperPolyChar2.Part51 SuperPolyChar2.Part51TypeITransfer
open SuperPolyChar2.Part51BoundaryHeight
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The genuine height-uniform Möbius theorem on the whole family. In
particular it is the unconditional input to the Type I transfer. -/
theorem height_uniform_mu (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ HeightUniformEstimate K d (fun F => (muK F : ℝ)) C := by
  obtain ⟨C₀,hC₀,hfree⟩ := uniform_boundary_free_mu (K := K) d
  let C := 4+2*C₀*((4+2^((d+1)+2):ℕ):ℝ)
  have hC : 1 ≤ C := by
    unfold C
    have h0 : 0 ≤ 2*C₀*((4+2^((d+1)+2):ℕ):ℝ) := by positivity
    linarith
  refine ⟨C,by linarith,?_⟩
  intro Q A B c h n hHt hQ hQs hA hc hn
  by_cases hn' : 2 ≤ n
  · obtain ⟨hq,ha,hb,hCoeff⟩ := hHt
    have h := boundary_mobius_targetRate_bound Q A B c hQ hQs hA hn'
      hq ha hb hCoeff C₀ hC₀ (by
        intro m hm _ A' B' c' hA' hc' ha' hb' hCoeff'
        have hh : HeightLE 1 A' B' c' ((4+2^((d+1)+2))*h) :=
          ⟨by simp,ha',hb',hCoeff'⟩
        have h0 := hfree A' B' c' _ m hh hA' (hc' _ hc) (by omega)
        simpa only [targetRate,decayScale,Nat.cast_add,Nat.cast_one,mul_div_assoc] using h0)
    simpa only [C,targetRate,decayScale,Nat.cast_add,Nat.cast_one,mul_div_assoc] using h
  · have hn1 : n = 1 := by omega
    subst n
    refine (abs_monicAvg_le_one _ _ (fun _ => abs_muK_real_le_one _)).trans ?_
    simp only [decayScale,Nat.cast_one,Real.log_one,mul_zero,Real.sqrt_zero,add_zero,div_one]
    exact hC.trans (le_mul_of_one_le_right (by linarith)
      (by linarith only [Nat.cast_nonneg (α := ℝ) h]))

end FullMu

end SuperPolyChar2.Part51Main
