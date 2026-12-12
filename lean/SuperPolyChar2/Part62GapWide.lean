import SuperPolyChar2.Part62GapPrimitive

/-!
# The fixed-shift wide band

A shift of degree at most two has no large common divisor with a short
slope. Only the large square part needs a density estimate. We retain
all core layers with the normalization of the original bilinear form.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Char2Chowla.Part27a1
open Part39s Part40d Part45u Part45w Part45x Part45z
open scoped Classical Topology

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]
attribute [local instance] fintypeMonicDegK

omit [CharP F 2] in
private theorem gap_discarded {h : F[X]} (hh : h ≠ 0) (dh : h.natDegree ≤ 2) (B J : ℕ) :
    univ \ retained h B 2 J ⊆
      (univ : Finset (MonicDegK F B)).filter (fun x =>
        ∃ R : F[X], R.Monic ∧ J+1 ≤ R.natDegree ∧ R^2 ∣ x.1) := by
  intro x hx
  let l := slopeLabel h x.1 x.2.1
  have spec := label_spec (h:=h) (b:=x.1) x.2.1
    (show slopeLabel h x.1 x.2.1 = (l.1,l.2.1,l.2.2) from rfl)
  obtain ⟨_, _, hR, _, hu, S, _, _, _, hxs, _, _, _⟩ := spec
  have hdiv : l.1 ∣ h := ⟨_, hu⟩
  have hsmall := (natDegree_le_of_dvd hdiv hh).trans dh
  have out := (mem_sdiff.mp hx).2
  change x ∉ univ.filter (fun b : MonicDegK F B =>
    (slopeLabel h b.1 b.2.1).1.natDegree ≤ 2 ∧
      (slopeLabel h b.1 b.2.1).2.1.natDegree ≤ J) at out
  have hlarge : ¬l.2.1.natDegree ≤ J :=
    fun hle => out (mem_filter.mpr ⟨mem_univ _,hsmall,hle⟩)
  refine mem_filter.mpr ⟨mem_univ _,l.2.1,hR,by omega,?_⟩
  rw [hxs]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

private theorem gap_scale_avg {I : Type*} [Fintype I] (z : ℂ) (v : I → ℂ) :
    z * complexAvg v = complexAvg (fun i => z * v i) := by
  simp [complexAvg, ← mul_div_assoc, Finset.mul_sum]

omit [CharP F 2] in
private theorem gap_swap {A D : ℕ} (s h : F[X]) (f : F[X] → ℤ)
    (α : F[X] → ℂ) (β : MonicDegK F D → ℂ) :
    complexAvg (fun S : MonicDegK F D => β S * complexAvg (fun a : MonicDegK F A =>
      α a.1*(f ((s^2*S.1)*a.1+h):ℂ))) =
    complexAvg (fun a : MonicDegK F A => α a.1 * complexAvg (fun S : MonicDegK F D =>
      β S*(f (a.1*(s^2*S.1)+h):ℂ))) := by
  simp_rw [gap_scale_avg]
  rw [swap_complex_avg]
  apply congrArg (complexAvg (X:=MonicDegK F A))
  funext a
  apply congrArg (complexAvg (X:=MonicDegK F D))
  funext S
  rw [mul_comm (s^2*S.1) a.1]
  ring

private theorem gap_all_classes (f : F[X] → ℤ) (hf : f=muK ∨ f=lambdaK) {A B n g : ℕ}
    (hn : A+B=n) (hg : 3*B+g=n) (hw : 2*n ≤ 9*B)
    (hbig : 67108864 ≤ g) (room : n ≤ 2^(3*g/20)) {h : F[X]} (dh : h.natDegree ≤ 2) :
    PrimitiveBound f h A B 2 (g/400)
      (4*(Part45ae.markConstant F+16)*((n:ℝ)+1)^3/(qK F:ℝ)^(subcut g/2)) := by
  intro u R D hu hR _ hcop du dR dB α β hα hβ mask
  let B' := B-u.natDegree
  let g' := g+2*u.natDegree
  have dle : u.natDegree ≤ subcut g := by unfold subcut; omega
  obtain ⟨_,ns,gs,ws,sc⟩ := primitive_band hn hg hw dle
  have hle : A+B' ≤ n := by dsimp only [B']; omega
  have room' : A+B' ≤ 2^(3*g'/20) :=
    (hle.trans room).trans (Nat.pow_le_pow_right (by decide) (by dsimp [g']; omega))
  have hshape : (h /ₘ u).natDegree < A+B' := by
    rw [natDegree_divByMonic _ hu]
    dsimp only [B']
    omega
  have deq : 2*R.natDegree+D=B' := by
    rw [hu.natDegree_mul (hR.pow 2),hR.natDegree_pow] at dB
    dsimp only [B']; omega
  have hcut : R.natDegree ≤ g'/400 := by dsimp only [g']; omega
  rw [gap_swap]
  have P := gap_primitive_class (by dsimp only [B',g']; omega : A+B'=3*B'+g')
    (by dsimp only [B']; omega : A+B'≤5*B') (by dsimp only [g']; omega)
    room' hR hcut deq hshape hcop f hf (fun a => α a.1) β (fun a => hα a.1) hβ
    (fun S hp => by_contra fun hz => hp (mask S hz))
  refine P.trans (div_le_div₀ ?_ ?_ ?_ ?_)
  · have := Part45ae.one_le_markConstant F
    positivity
  · apply mul_le_mul_of_nonneg_left _ (by linarith [Part45ae.one_le_markConstant F])
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    exact_mod_cast Nat.add_le_add_right hle 1
  · exact pow_pos (qK_cast_pos (K:=F)) _
  · exact pow_le_pow_right₀ (by linarith [qK_cast_ge_two (K:=F)]) (Nat.div_le_div_right sc)

/-- A finite wide-band estimate for any nonzero binary shift of degree
at most two. It only needs the marked-column capacity and an absolute
lower bound for the integer gap. -/
theorem gap_wide {A B n g : ℕ} (hn : A+B=n) (hg : 3*B+g=n) (hw : 2*n ≤ 9*B)
    (hbig : 67108864 ≤ g) (room : n ≤ 2^(3*g/20)) {h : Pol}
    (hh : h ≠ 0) (dh : h.natDegree ≤ 2)
    (f : Pol → ℤ) (hf : SignFn f) (α β : Pol → ℂ)
    (hα : ∀ a, ‖α a‖ ≤ 1) (hβ : ∀ b, ‖β b‖ ≤ 1) :
    ‖weightedShift f h A B α β‖ ≤
      1/(2:ℝ)^(g/400) +
        16*(4*(Part45ae.markConstant K+16)*((n:ℝ)+1)^3/(2:ℝ)^(subcut g/2)) := by
  have primitive := gap_all_classes f hf hn hg hw hbig room dh
  have hC := Part45ae.one_le_markConstant K
  have main := assemble_weighted_shift f hf h A B 2 (g/400) α β hα hβ
    (by positivity : 0 ≤ 4*(Part45ae.markConstant K+16)*((n:ℝ)+1)^3/
      (qK K:ℝ)^(subcut g/2)) primitive
  have le := Finset.card_le_card (gap_discarded hh dh B (g/400))
  have tail := (div_le_div_of_nonneg_right (Nat.cast_le.mpr le)
      (by positivity : 0 ≤ (qK K:ℝ)^B)).trans
    (Part37b.density_large_square_divisor_le (K:=K) B (g/400+1))
  refine main.trans ((add_le_add tail le_rfl).trans_eq ?_)
  have hq : qK K = 2 := by simp [qK,K,ZMod.card]
  rw [hq, Nat.cast_ofNat, pow_succ, inv_pow]
  ring

end SuperPolyChar2.Part62
