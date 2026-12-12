import SuperPolyChar2.Part62Base

/-!
# A primitive Type II block under the marker size condition

In the low shift branch of Part 45 the degree comparison is needed
only to fit all squarefree-core columns under the marker count.
We derive this from a direct exponential bound on the total degree.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part39a Part39s Part44v Part45s Part45w
open scoped Classical Topology

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]
attribute [local instance] fintypeMonicDegK

private theorem gap_prime_density {t N : ℕ} (ht : 0<t) (htN : t≤N) :
    0 < primeDensity F t ∧ primeDensity F t ≤ 1 ∧ 1 ≤ 2*(N:ℝ)*primeDensity F t := by
  have hp := pow_pos (qK_cast_pos (K:=F)) t
  have hl : (qK F:ℝ)^t ≤ 2*(t:ℝ)*(Iq F t:ℝ) := by
    rw [mul_assoc]
    exact_mod_cast Iq_lower_bound (K:=F) ht
  have cnt : 0 < (Iq F t:ℝ) := by
    by_contra! hc
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*(t:ℝ)) hc
    linarith
  have hlow : 1 ≤ 2*(t:ℝ)*primeDensity F t := by
    rw [primeDensity,←mul_div_assoc, le_div_iff₀ hp, one_mul]
    exact hl
  have hpos : 0 < primeDensity F t := div_pos cnt hp
  have hupper : primeDensity F t ≤ 1 := by
    rw [primeDensity, div_le_one hp]
    exact_mod_cast (show Iq F t ≤ qK F^t by
      have h := Iq_upper_bound (K:=F) ht
      exact (Nat.le_mul_of_pos_left _ ht).trans h)
  exact ⟨hpos,hupper,hlow.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 2 htN) hpos.le)⟩

omit [CharP F 2] in
/-- Removing the axis-independent mask is legitimate only on the support of
the original complex short weight. -/
private theorem gap_drop_mask {A D : ℕ} (f : F[X] → ℤ) (s h : F[X])
    (α : MonicDegK F A → ℂ) (β : MonicDegK F D → ℂ)
    (mask : ∀ b : MonicDegK F D, ¬(Squarefree b.1 ∧ IsCoprime b.1 h) → β b=0) :
    complexAvg (fun a : MonicDegK F A => α a * complexAvg (fun b : MonicDegK F D =>
      β b * (f (a.1*(s^2*b.1)+h) : ℂ))) =
    complexAvg (fun a : MonicDegK F A => α a * complexAvg (fun b : MonicDegK F D =>
      β b * (Part45y.blockKernel f h s a.1 b.1 : ℂ))) := by
  classical
  congr 1
  funext a
  congr 1
  apply congrArg complexAvg
  funext b
  by_cases hb : Squarefree b.1 ∧ IsCoprime b.1 h
  · simp [Part45y.blockKernel,hb]
  · simp [mask b hb]

private noncomputable def gapSignedMean (f : F[X] → ℤ) (h s : F[X]) (A D r t : ℕ) :=
  wAvg (fun π : ↥(monicIrredFinsetK F r) => wAvg
    (fun bc : MonicDegK F D × MonicDegK F D => |wAvg (fun a : MonicDegK F A =>
      (Part45y.blockWitness t π.1 h s a.1 bc.1.1 * Part45y.blockWitness t π.1 h s a.1 bc.2.1) *
      (Part45y.blockKernel f h s a.1 bc.1.1 * Part45y.blockKernel f h s a.1 bc.2.1))|))

/-- The marker overshoot covers the normalization of the whole core layer. -/
private theorem gap_columns {q A B g t D : ℕ}
    (hq : 2 ≤ q) (room : A+B ≤ 2^(3*g/20))
    (ht : t = B+3*g/20) (htn : t ≤ A+B) (hd : D ≤ B) :
    t*q^D ≤ q^t := by
  calc
    _ ≤ q^(3*g/20)*q^B :=
      Nat.mul_le_mul ((htn.trans room).trans (Nat.pow_le_pow_left hq _))
        (Nat.pow_le_pow_right (by omega) hd)
    _ = _ := by rw [← pow_add, add_comm, ← ht]

/-- The complete primitive estimate for either arithmetic function.
The hypothesis on the marker column count is independent of any
square-root lower bound for the gap. -/
theorem gap_primitive_class {A B g D : ℕ}
    (hg : A+B=3*B+g) (hw : A+B≤5*B) (hmin : 33554432≤g)
    (room : A+B ≤ 2^(3*g/20)) {s h : F[X]} (hs : s.Monic)
    (hroot : s.natDegree≤g/400) (hd : 2*s.natDegree+D=B)
    (hc : h.natDegree<A+B) (hu : IsCoprime s h)
    (f : F[X]→ℤ) (hf : f=muK ∨ f=lambdaK)
    (α : MonicDegK F A→ℂ) (β : MonicDegK F D→ℂ)
    (hα : ∀ a, ‖α a‖≤1) (hβ : ∀ S, ‖β S‖≤1)
    (mask : ∀ S, ¬(Squarefree S.1 ∧ IsCoprime S.1 h) → β S=0) :
    ‖complexAvg (fun a : MonicDegK F A => α a*complexAvg (fun Q : MonicDegK F D =>
      β Q * (f (a.1*(s^2*Q.1)+h):ℂ)))‖ ≤
      (4*(Part45ae.markConstant F+16))*((A+B+1:ℕ):ℝ)^3/(qK F:ℝ)^(subcut g/2) := by
  let r := axis false A g
  let t := B+3*g/20
  let d := (A+r)/2
  have M := global_margins false hg hw hmin
  change Margins false A B g r d (A-d) t (g/400) (subcut g) (8192*subcut g+4096) at M
  have parity : A+r=2*d+1 := M.parity
  have radius := M.axis_bounds
  obtain ⟨ht, htd, hdt, hrd⟩ := M.label_box
  have sched : ReplacementSchedule A B (A+B) g r t d :=
    ⟨rfl,hg.symm,hw,by omega,by omega,rfl,htd,hdt,hrd,Or.inl parity⟩
  have htN : t ≤ A+B := by dsimp [t]; omega
  have hq : 2 ≤ qK F := by exact_mod_cast qK_cast_ge_two (K:=F)
  have cols := gap_columns hq room (rfl : t=B+3*g/20) htN (show D≤B by omega)
  have hsave := M.label_saving
  have diag := M.diagonal_saving
  have tiny : 2*subcut g ≤ g/400 := by unfold subcut; omega
  have hr : 0<r := by omega
  have hD : 0<D := by omega
  have core : subcut g ≤ D := by omega
  have haxis : subcut g ≤ r := by omega
  have signed : gapSignedMean f h s A D r t ≤
      Part45ae.markConstant F*((A:ℝ)+B+1)/(qK F:ℝ)^subcut g := by
    rcases hf with rfl|rfl
    · exact (Part45aa.mobius_all_pairs sched hD hs hd cols (Or.inl ⟨parity,hc⟩) radius hroot).trans
        (Part45ae.mobius_error_bound A B g D r hmin core haxis)
    · exact (Part45aa.liouville_all_pairs sched hD hs hd cols (Or.inl ⟨parity,hc⟩) radius hroot
        hu hmin).trans (Part45ae.liouville_error_bound A B g D r core haxis)
  have hf1 : ∀ x, |f x|≤1 := by
    rcases hf with rfl|rfl
    · exact abs_muK_le_one
    · exact Part34.abs_lamK_le_one
  have raw := Part45y.scheduled_block_replacement sched hr hD hs.ne_zero
    (by omega : s.natDegree+D≤B) (by omega : h.natDegree≤A+B+1) cols f hf1 α β hα hβ signed
  obtain ⟨hp, hp1, hden⟩ := gap_prime_density (F:=F) ht (show t≤A+B+1 by omega)
  have var := Part45ad.variance_sqrt (K:=F) (L:=subcut g) (d:=d) (D:=D)
    hr (show r≤A+B+1 by omega) (show t≤A+B+1 by omega) (by omega) (by omega) hp.le hp1
  have ones : 1 ≤ (qK F : ℝ) := by linarith [qK_cast_ge_two (K:=F)]
  rw [gap_drop_mask f s h α β mask]
  exact Part45ad.block_absorption ones (by exact_mod_cast (show 1≤A+B+1 by omega))
    (Part45ae.one_le_markConstant F) hp hden raw (by simp [Nat.cast_add,div_eq_mul_inv]) var

end SuperPolyChar2.Part62
