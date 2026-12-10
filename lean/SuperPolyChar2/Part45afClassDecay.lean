import SuperPolyChar2.Part45zClassAssembly
import SuperPolyChar2.Part45agGlobalAbsorption
import SuperPolyChar2.Part45abPrimitiveDecay
import SuperPolyChar2.Part45aeMarkedRates
import SuperPolyChar2.Part45tThirdExceptional

/-! # Passing from primitive slope classes to the original moving shift -/

namespace SuperPolyChar2.Part45af

open Finset Polynomial Filter Char2Chowla.Part27a1
open Part32a Char2Chowla.Part29b Part39s Part40d Part45u Part45x Part45z Part45w
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

omit [CharP K 2] in
/-- Every omitted class is a genuine exceptional original short slope. -/
theorem discarded_subset (h : K[X]) (B G J : ℕ) (hJ : G ≤ J) :
    univ \ retained h B G J ⊆
      (univ : Finset (MonicDegK K B)).filter (fun b => Part37k.exceptSlope h G b.1) := by
  classical
  intro b he
  let l := slopeLabel h b.1 b.2.1
  have spec := label_spec (h:=h) (b:=b.1) b.2.1 (show slopeLabel h b.1 b.2.1 = (l.1,l.2.1,l.2.2) from rfl)
  obtain ⟨hgc, _, hR, _, _, S, _, _, _, hb, _, _, _⟩ := spec
  have out := (mem_sdiff.mp he).2
  change b ∉ univ.filter (fun x : MonicDegK K B =>
    (slopeLabel h x.1 x.2.1).1.natDegree ≤ G ∧ (slopeLabel h x.1 x.2.1).2.1.natDegree ≤ J) at out
  apply mem_filter.mpr ⟨mem_univ _,?_⟩
  change G < (monicGcdK b.1 h).natDegree ∨ ∃ z : K[X], z.Monic ∧ G < z.natDegree ∧ z^2 ∣ b.1
  by_cases hc : l.1.natDegree ≤ G
  · right
    have hh : ¬l.2.1.natDegree ≤ J := fun hz => out (mem_filter.mpr ⟨mem_univ _,hc,hz⟩)
    refine ⟨l.2.1,hR,by omega, ?_⟩
    rw [hb]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  · left
    rw [←hgc]
    omega

private theorem sqrt_cut_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℕ, n.sqrt ≤ g → n.sqrt.sqrt ≤ gcdCut g ∧ 33554432 ≤ g := by
  let M := 34359738368
  filter_upwards [eventually_ge_atTop ((M^2)^2)] with n hn
  intro g hg
  have h₂ : M^2 ≤ n.sqrt := Nat.le_sqrt'.mpr hn
  have h₁ : M ≤ n.sqrt.sqrt := Nat.le_sqrt'.mpr h₂
  have p := (Nat.mul_le_mul_right n.sqrt.sqrt h₁).trans (Nat.sqrt_le _)
  have hh : M*n.sqrt.sqrt ≤ g := p.trans hg
  refine ⟨?_,?_⟩
  · unfold gcdCut subcut
    rw [Nat.div_div_eq_div_mul]
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [Nat.mul_comm,M] using hh)
  · have : 33554432 ≤ M^2 := by decide
    omega

private theorem scale_avg {I : Type*} [Fintype I] (z : ℂ) (F : I → ℂ) :
      z * complexAvg F = complexAvg (fun i => z * F i) := by
  simp [complexAvg, ←mul_div_assoc, Finset.mul_sum]

omit [CharP K 2] in
private theorem commute_block {A D : ℕ} (s h : K[X]) (f : K[X] → ℤ)
    (α : K[X] → ℂ) (β : MonicDegK K D → ℂ) :
    complexAvg (fun S : MonicDegK K D => β S * complexAvg (fun a : MonicDegK K A =>
      α a.1*(f ((s^2*S.1)*a.1+h):ℂ))) =
    complexAvg (fun a : MonicDegK K A => α a.1 * complexAvg (fun S : MonicDegK K D =>
      β S*(f (a.1*(s^2*S.1)+h):ℂ))) := by
  simp_rw [scale_avg]
  rw [swap_complex_avg]
  apply congrArg (complexAvg (X:=MonicDegK K A))
  funext a
  apply congrArg (complexAvg (X:=MonicDegK K D))
  funext S
  rw [mul_comm (s^2*S.1) a.1]
  ring

omit [CharP K 2] [Fintype K] in
private theorem quotient_case {A B : ℕ} {h u : K[X]} (hm : u.Monic) (hd : u ∣ h) (hb : u.natDegree ≤ B)
    (shape : h.natDegree < A+B ∧ h ≠ 0 ∨ h.Monic ∧ h.natDegree=A+B+1) :
    (h /ₘ u).natDegree < A+(B-u.natDegree) ∨
      (h /ₘ u).Monic ∧ (h /ₘ u).natDegree = A+(B-u.natDegree)+1 := by
  obtain ⟨z,hz⟩ := hd
  have he : h /ₘ u = z := by rw [hz,mul_divByMonic_cancel_left _ hm]
  rw [he]
  rcases shape with ⟨d,ne⟩|⟨mon,d⟩
  · left
    have hzn : z ≠ 0 := by intro h0; simp [hz,h0] at ne
    rw [hz,natDegree_mul hm.ne_zero hzn] at d
    omega
  · have zm : z.Monic := by
      have he' := mon
      rw [hz,Polynomial.Monic,leadingCoeff_mul,hm,one_mul] at he'
      exact he'
    rw [hz,hm.natDegree_mul zm] at d
    exact Or.inr ⟨zm,by omega⟩

private noncomputable def Cfield (K : Type*) [Field K] [Fintype K] : ℝ := 4*(Part45ae.markConstant K+16)

private def CoreEstimate (f : K[X] → ℤ) : Prop :=
  ∀ {A B g D : ℕ}, A+B=3*B+g → A+B≤5*B → 33554432≤g → (A+B).sqrt≤g →
    ∀ {s h : K[X]}, s.Monic → s.natDegree ≤ g/400 → 2*s.natDegree+D=B →
    (h.natDegree<A+B ∨ h.Monic ∧ h.natDegree=A+B+1) → IsCoprime s h →
    ∀ (α : MonicDegK K A → ℂ) (β : MonicDegK K D → ℂ),
      (∀ a, ‖α a‖≤1) → (∀ S, ‖β S‖≤1) →
      (∀ S, ¬(Squarefree S.1 ∧ IsCoprime S.1 h) → β S=0) →
      ‖complexAvg (fun a : MonicDegK K A => α a * complexAvg (fun S : MonicDegK K D =>
        β S*(f (a.1*(s^2*S.1)+h):ℂ)))‖ ≤ Cfield K*((A+B+1:ℕ):ℝ)^3/(qK K:ℝ)^(subcut g/2)

private theorem all_primitive (f : K[X] → ℤ) (core : CoreEstimate f) {A B n g : ℕ}
    (hn : A+B=n) (hg : 3*B+g=n) (hw : 2*n ≤ 9*B) (hsqrt : n.sqrt ≤ g)
    (hbig : 33554432 ≤ g) {h : K[X]}
    (shape : h ≠ 0 ∧ h.natDegree < A+B ∨ h.Monic ∧ h.natDegree=A+B+1) :
    PrimitiveBound f h A B (gcdCut g) (gcdCut g)
      (Cfield K*((n:ℝ)+1)^3/(qK K:ℝ)^(subcut g/2)) := by
  intro u R D hu hR hdu hcop du dR dB α β hα hβ mask
  let B' := B-u.natDegree
  let g' := g+2*u.natDegree
  have hcu := (gcd_class_margin g).1
  have dle : u.natDegree ≤ subcut g := by omega
  obtain ⟨ue,ns,gs,ws,sc⟩ := primitive_band hn hg hw dle
  have hsmall : (A+B').sqrt ≤ g' :=
    (Nat.sqrt_le_sqrt (by dsimp only [B']; omega : A+B'≤n)).trans (by dsimp only [g']; omega)
  have hshape := quotient_case hu hdu ue (shape.imp And.symm id)
  have deq : 2*R.natDegree+D=B' := by
    rw [hu.natDegree_mul (hR.pow 2),hR.natDegree_pow] at dB
    dsimp only [B']; omega
  have cut : R.natDegree ≤ g'/400 := by
    dsimp only [g',gcdCut,subcut] at *; omega
  rw [commute_block]
  have P := core (by dsimp only [B',g']; omega : A+B'=3*B'+g')
    (by dsimp only [B'];omega : A+B'≤5*B') (by dsimp only [g'];omega) hsmall hR cut deq
    hshape hcop (fun a => α a.1) β (fun a => hα a.1) hβ (fun S hp => by_contra fun hz => hp (mask S hz))
  refine P.trans (div_le_div₀ ?_ ?_ ?_ ?_)
  · have hc := Part45ae.one_le_markConstant K
    dsimp only [Cfield]; positivity
  · apply mul_le_mul_of_nonneg_left _ (by dsimp [Cfield]; linarith [Part45ae.one_le_markConstant K])
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    have : A+B' ≤ n := by dsimp only [B'];omega
    exact_mod_cast Nat.add_le_add_right this 1
  · exact pow_pos (qK_cast_pos (K:=K)) _
  · apply pow_le_pow_right₀ (by linarith [qK_cast_ge_two (K:=K)])
    exact Nat.div_le_div_right sc

/-- The effective wide window in total degree n=A+B, shared by the lower
shifts and monic targets of degree n+1. -/
def WideWindow (f : K[X] → ℤ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B g : ℕ, A+B=n → 3*B+g=n →
    2*n ≤ 9*B → n.sqrt ≤ g → ∀ h : K[X],
      (h≠0 ∧ h.natDegree<A+B ∨ h.Monic ∧ h.natDegree=A+B+1) →
      ∀ α β : K[X] → ℂ, (∀ a, ‖α a‖≤1) → (∀ b, ‖β b‖≤1) →
      ‖weightedShift f h A B α β‖ ≤ (qK K:ℝ)^(-c*(g:ℝ))

private theorem lift_core (f : K[X] → ℤ) (hf : f=muK ∨ f=lambdaK) (core : CoreEstimate f) :
    WideWindow f := by
  have hC : 0 < Cfield K := by dsimp [Cfield]; linarith [Part45ae.one_le_markConstant K]
  obtain ⟨c,hc,H⟩ := Part45ag.global_absorption (qK_cast_ge_two (K:=K)) hC
  refine ⟨c,hc,?_⟩
  filter_upwards [H,sqrt_cut_eventually,Part37k.exceptional_slope_density (K:=K)] with n heat hcut tail
  intro A B g hn hg hw hs h shape α β hα hβ
  obtain ⟨sc,large⟩ := hcut g hs
  have primitive := all_primitive f core hn hg hw hs large shape
  have main := assemble_weighted_shift f hf h A B (gcdCut g) (gcdCut g) α β hα hβ
    (by positivity : 0≤Cfield K*((n:ℝ)+1)^3/(qK K:ℝ)^(subcut g/2)) primitive
  have hz : h≠0 := shape.elim And.left (fun H => H.1.ne_zero)
  have dh : h.natDegree≤2*n+2 := by rcases shape with h|h <;> omega
  have bound := tail B (gcdCut g) sc h hz dh
  have le := Finset.card_le_card (discarded_subset (K:=K) h B (gcdCut g) (gcdCut g) le_rfl)
  have hmass : ((univ \ retained h B (gcdCut g) (gcdCut g)).card:ℝ)/(qK K:ℝ)^B ≤
      ((univ.filter (fun b : MonicDegK K B => Part37k.exceptSlope h (gcdCut g) b.1)).card:ℝ)/(qK K:ℝ)^B :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr le) (by positivity)
  exact main.trans ((add_le_add (hmass.trans bound) le_rfl).trans (heat g hs))

/-- Uniform moving-shift Möbius cancellation on the original wide band. -/
theorem wide_mobius : WideWindow (muK (K:=K)) := by
  apply lift_core _ (Or.inl rfl)
  intro A B g D hg hw hmin hsqrt s h hs dr hd shape _ α β hα hβ mask
  exact Part45ab.primitive_mobius_class hg hw hmin hsqrt hs dr hd shape α β hα hβ mask

/-- Uniform moving-shift Liouville cancellation on the same original band. -/
theorem wide_liouville : WideWindow (lambdaK (K:=K)) := by
  apply lift_core _ (Or.inr rfl)
  intro A B g D hg hw hmin hsqrt s h hs dr hd shape unit α β hα hβ mask
  exact Part45ab.primitive_liouville_class hg hw hmin hsqrt hs dr hd shape unit α β hα hβ mask

end SuperPolyChar2.Part45af
