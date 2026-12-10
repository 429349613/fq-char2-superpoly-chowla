import SuperPolyChar2.Part45wGlobalSchedule
import SuperPolyChar2.Part45sWitnessReplacement
import SuperPolyChar2.Part45yAxisAverage
import SuperPolyChar2.Part45aeMarkedRates
import SuperPolyChar2.Part45adBlockAbsorption
import SuperPolyChar2.Part45aaMarkedAverage

/-! # A primitive fixed-square-part block at the one-third cutoff -/

namespace SuperPolyChar2.Part45ab

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part39a Part39s Part44v Part45s Part45w
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

/-- All degrees and normalization costs of a single primitive block. Here
`D` is the actual degree of the squarefree core, not the original slope degree. -/
private structure BlockDegrees (A B g D r t d : ℕ) : Prop where
  replacement : ReplacementSchedule A B (A+B) g r t d
  axis : r=g/20 ∨ r=g/20+1
  positive_axis : 0 < r
  positive_core : 0 < D
  enough_columns : t*qK K^D ≤ qK K^t
  radius_bound : r ≤ A+B+1
  marker_bound : t ≤ A+B+1
  diagonal : 2*subcut g ≤ r
  mixed : 2*t+r+2*subcut g ≤ d+D
  core_cut : subcut g ≤ D

private theorem degrees (upper : Bool) {A B g D e : ℕ}
    (hg : A+B=3*B+g) (hw : A+B≤5*B) (hmin : 33554432≤g)
    (hsqrt : (A+B).sqrt≤g) (he : e≤g/400) (hD : 2*e+D=B) :
    let r := axis upper A g
    let t := B+3*g/20
    let d := (A+r)/2
    BlockDegrees (K:=K) A B g D r t d := by
  let r := axis upper A g
  let d := (A+r)/2
  let t := B+3*g/20
  have M := global_margins upper hg hw hmin
  change Margins upper A B g r d (A-d) t (g/400) (subcut g) (8192*subcut g+4096) at M
  have parity : A+r=2*d+1 ∨ A+r=2*d := by
    have p := M.parity
    cases upper <;> simp_all
  have radius := M.axis_bounds
  obtain ⟨ht,htd,hdt,hrd⟩ := M.label_box
  have schedule : ReplacementSchedule A B (A+B) g r t d :=
    ⟨rfl,hg.symm,hw,by omega,by omega,rfl,htd,hdt,hrd,parity⟩
  have marker_le : t ≤ A+B := by dsimp [t]; omega
  have hq : 2 ≤ qK K := by exact_mod_cast qK_cast_ge_two (K:=K)
  have enough := marker_size (q:=qK K) (B:=B) hq hsqrt (rfl : t=B+3*g/20)
    (show D≤B by omega) marker_le (show 10000≤g by omega)
  have saving := M.label_saving
  have diag := M.diagonal_saving
  have tiny : 2*subcut g ≤ g/400 := by unfold subcut; omega
  refine ⟨schedule,radius,by omega,by omega,enough,by omega,by omega,by omega,by omega,by omega⟩

private theorem prime_density_cost {t N : ℕ} (ht : 0<t) (htN : t≤N) :
    0 < primeDensity K t ∧ primeDensity K t ≤ 1 ∧ 1 ≤ 2*(N:ℝ)*primeDensity K t := by
  have hp := pow_pos (qK_cast_pos (K:=K)) t
  have hl : (qK K:ℝ)^t ≤ 2*(t:ℝ)*(Iq K t:ℝ) := by
    rw [mul_assoc]
    exact_mod_cast Iq_lower_bound (K:=K) ht
  have cnt : 0 < (Iq K t:ℝ) := by
    by_contra! hc
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*(t:ℝ)) hc
    linarith
  have hlow : 1 ≤ 2*(t:ℝ)*primeDensity K t := by
    rw [primeDensity,←mul_div_assoc, le_div_iff₀ hp, one_mul]
    exact hl
  have hpos : 0 < primeDensity K t := div_pos cnt hp
  have hupper : primeDensity K t ≤ 1 := by
    rw [primeDensity, div_le_one hp]
    exact_mod_cast (show Iq K t ≤ qK K^t by
      have h := Iq_upper_bound (K:=K) ht
      exact (Nat.le_mul_of_pos_left _ ht).trans h)
  exact ⟨hpos,hupper,hlow.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 2 htN) hpos.le)⟩

omit [CharP K 2] in
/-- Removing the axis-independent mask is legitimate only on the support of
the original complex short weight. -/
private theorem drop_mask {A D : ℕ} (f : K[X] → ℤ) (s h : K[X])
    (α : MonicDegK K A → ℂ) (β : MonicDegK K D → ℂ)
    (mask : ∀ b : MonicDegK K D, ¬(Squarefree b.1 ∧ IsCoprime b.1 h) → β b=0) :
    complexAvg (fun a : MonicDegK K A => α a * complexAvg (fun b : MonicDegK K D =>
      β b * (f (a.1*(s^2*b.1)+h) : ℂ))) =
    complexAvg (fun a : MonicDegK K A => α a * complexAvg (fun b : MonicDegK K D =>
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

private noncomputable def signedMean (f : K[X] → ℤ) (h s : K[X]) (A D r t : ℕ) :=
  wAvg (fun π : ↥(monicIrredFinsetK K r) => wAvg
    (fun bc : MonicDegK K D × MonicDegK K D => |wAvg (fun a : MonicDegK K A =>
      (Part45y.blockWitness t π.1 h s a.1 bc.1.1 * Part45y.blockWitness t π.1 h s a.1 bc.2.1) *
      (Part45y.blockKernel f h s a.1 bc.1.1 * Part45y.blockKernel f h s a.1 bc.2.1))|))

private theorem from_signed {A B g D : ℕ} (hg : A+B=3*B+g) (hw : A+B≤5*B)
    (hmin : 33554432≤g) (hsqrt : (A+B).sqrt≤g) {s h : K[X]} (hs : s.Monic)
    (hroot : s.natDegree≤g/400) (hd : 2*s.natDegree+D=B)
    (hc : h.natDegree<A+B ∨ (h.Monic ∧ h.natDegree=A+B+1))
    (f : K[X]→ℤ) (hf : ∀ x, |f x|≤1)
    (α : MonicDegK K A→ℂ) (β : MonicDegK K D→ℂ)
    (hα : ∀ a, ‖α a‖≤1) (hβ : ∀ b, ‖β b‖≤1)
    (mask : ∀ b : MonicDegK K D, ¬(Squarefree b.1 ∧ IsCoprime b.1 h) → β b=0)
    (signed : ∀ r t d, BlockDegrees (K:=K) A B g D r t d →
      ((A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1)) →
      signedMean f h s A D r t ≤ Part45ae.markConstant K*((A:ℝ)+B+1)/(qK K:ℝ)^subcut g) :
    ‖complexAvg (fun a : MonicDegK K A => α a*complexAvg (fun Q : MonicDegK K D =>
      β Q * (f (a.1*(s^2*Q.1)+h):ℂ)))‖ ≤
      (4*(Part45ae.markConstant K+16))*((A+B+1:ℕ):ℝ)^3/(qK K:ℝ)^(subcut g/2) := by
  classical
  obtain ⟨upper, hh⟩ : ∃ u : Bool,
      if u then h.Monic ∧ h.natDegree=A+B+1 else h.natDegree<A+B := by
    rcases hc with hlo|hhi
    · exact ⟨false,hlo⟩
    · exact ⟨true,hhi⟩
  let r := axis upper A g
  let t := B+3*g/20
  let d := (A+r)/2
  have P : BlockDegrees (K:=K) A B g D r t d := degrees upper hg hw hmin hsqrt hroot hd
  have M := global_margins upper hg hw hmin
  change Margins upper A B g r d (A-d) t (g/400) (subcut g) (8192*subcut g+4096) at M
  have branch : (A+r=2*d+1 ∧ h.natDegree<A+B) ∨
      (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1) := by
    have H := M.parity
    cases upper
    · exact Or.inl ⟨H,hh⟩
    · exact Or.inr ⟨H,hh⟩
  have md : h.natDegree≤A+B+1 := by rcases hc with _|_ <;> omega
  have raw := Part45y.scheduled_block_replacement P.replacement P.positive_axis P.positive_core
    hs.ne_zero (by omega : s.natDegree+D≤B) md P.enough_columns f hf α β hα hβ (signed r t d P branch)
  obtain ⟨hp, hp1, hden⟩ := prime_density_cost (K:=K) M.label_box.1 P.marker_bound
  have var := Part45ad.variance_sqrt (K:=K) P.positive_axis P.radius_bound P.marker_bound
    P.diagonal P.mixed hp.le hp1
  have ones : 1 ≤ (qK K : ℝ) := by linarith [qK_cast_ge_two (K:=K)]
  rw [drop_mask f s h α β mask]
  exact Part45ad.block_absorption ones (by exact_mod_cast (show 1≤A+B+1 by omega))
    (Part45ae.one_le_markConstant K) hp hden raw (by simp [Nat.cast_add,div_eq_mul_inv]) var

/-- Bounded complex weights on one primitive Möbius class, with explicit
dependence on the gap and the original monic normalizations. -/
theorem primitive_mobius_class {A B g D : ℕ} (hg : A+B=3*B+g) (hwide : A+B≤5*B)
    (hmin : 33554432≤g) (hsqrt : (A+B).sqrt≤g) {s h : K[X]} (hs : s.Monic)
    (hroot : s.natDegree≤g/400) (hd : 2*s.natDegree+D=B)
    (hcase : h.natDegree<A+B ∨ (h.Monic ∧ h.natDegree=A+B+1))
    (α : MonicDegK K A→ℂ) (β : MonicDegK K D→ℂ)
    (hα : ∀ a, ‖α a‖≤1) (hβ : ∀ b, ‖β b‖≤1)
    (mask : ∀ b : MonicDegK K D, ¬(Squarefree b.1 ∧ IsCoprime b.1 h) → β b=0) :
    ‖complexAvg (fun a : MonicDegK K A => α a*complexAvg (fun Q : MonicDegK K D =>
      β Q * (muK (a.1*(s^2*Q.1)+h):ℂ)))‖ ≤
      (4*(Part45ae.markConstant K+16))*((A+B+1:ℕ):ℝ)^3/(qK K:ℝ)^(subcut g/2) := by
  apply from_signed hg hwide hmin hsqrt hs hroot hd hcase muK abs_muK_le_one α β hα hβ mask
  intro r t d P branch
  exact (Part45aa.mobius_all_pairs P.replacement P.positive_core hs hd P.enough_columns branch P.axis hroot).trans
    (Part45ae.mobius_error_bound A B g D r hmin P.core_cut (by have := P.diagonal; omega))

/-- The corresponding primitive Liouville block. The extracted square
root is coprime to the primitive shift in each actual gcd class. -/
theorem primitive_liouville_class {A B g D : ℕ} (hg : A+B=3*B+g) (hwide : A+B≤5*B)
    (hmin : 33554432≤g) (hsqrt : (A+B).sqrt≤g) {s h : K[X]} (hs : s.Monic)
    (hroot : s.natDegree≤g/400) (hd : 2*s.natDegree+D=B)
    (hcase : h.natDegree<A+B ∨ (h.Monic ∧ h.natDegree=A+B+1)) (hu : IsCoprime s h)
    (α : MonicDegK K A→ℂ) (β : MonicDegK K D→ℂ)
    (hα : ∀ a, ‖α a‖≤1) (hβ : ∀ b, ‖β b‖≤1)
    (mask : ∀ b : MonicDegK K D, ¬(Squarefree b.1 ∧ IsCoprime b.1 h) → β b=0) :
    ‖complexAvg (fun a : MonicDegK K A => α a*complexAvg (fun Q : MonicDegK K D =>
      β Q * (Part34.lamK (a.1*(s^2*Q.1)+h):ℂ)))‖ ≤
      (4*(Part45ae.markConstant K+16))*((A+B+1:ℕ):ℝ)^3/(qK K:ℝ)^(subcut g/2) := by
  apply from_signed hg hwide hmin hsqrt hs hroot hd hcase Part34.lamK Part34.abs_lamK_le_one α β hα hβ mask
  intro r t d P branch
  exact (Part45aa.liouville_all_pairs P.replacement P.positive_core hs hd P.enough_columns branch P.axis
    hroot hu hmin).trans (Part45ae.liouville_error_bound A B g D r P.core_cut (by have := P.diagonal; omega))

end SuperPolyChar2.Part45ab
