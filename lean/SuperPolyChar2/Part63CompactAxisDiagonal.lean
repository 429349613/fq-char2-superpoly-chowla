import SuperPolyChar2.Part63CompactAxisBlocks
import SuperPolyChar2.Part63CompactAxisLift
import SuperPolyChar2.Part63CompactAxisPacking

/-!
# Diagonal of the signed compact long-axis Cauchy sum

The equal-Q contribution is reassembled over D=s²Q with the original
normalization. Only the full tag occurs in the square. In particular,
no loss proportional to the number of possible E is introduced.
-/
namespace SuperPolyChar2.Part63

open Polynomial Finset Char2Chowla.Part27a1 Part32a Part34
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {d b l a J r k H n : ℕ} {ρ : Fin J → ℕ} {h s Q : K[X]}

/-- Diagonal mass of one pair (s,Q), including short-modulus restrictions.
No independence of divisors, residue classes, or shifts is assumed. -/
def compactDiagMass (ρ : Fin J → ℕ) (l a r : ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (h s Q : K[X]) : ℝ :=
  ∑ M : MonicDegK K l, ∑ X : MonicDegK K a, ∑ π ∈ monicIrredFinsetK K r,
    ‖compactSignedQ ρ β tag s Q h M.val X.val π‖^2

private theorem compact_diag_point (ρ : Fin J → ℕ) (d r : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (h : K[X]) (s : MonicDegK K b) (M : MonicDegK K l) (X : MonicDegK K a)
    (u : degreeLT K l) (π : K[X]) :
    compactBlockWeight K d l a r b *
      compactBlockDiag ρ d β tag h (l:=l) (a:=a) ⟨b,s,M,X,u,π⟩ =
      (∑ Q ∈ compactQClass M u (d-2*b),
          ‖compactSignedQ ρ β tag s.val Q.val h M.val X.val π‖^2) /
        ((qK K:ℝ)^(d+l+a) * (Iq K r:ℝ) * (qK K:ℝ)^(d-2*b-l)) := by
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  unfold compactBlockWeight compactBlockDiag
  dsimp only
  rw [div_mul_div_comm, sq,show ∀ x y : ℝ, x * (y*y) = y * (x*y) by intros; ring]
  exact mul_div_mul_left _ _ (pow_pos hq _).ne'

private theorem compact_diag_fibre (ρ : Fin J → ℕ) (d l a r : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X]) (s : MonicDegK K b) :
    (∑ M : MonicDegK K l, ∑ X : MonicDegK K a, ∑ u : degreeLT K l,
      ∑ π ∈ monicIrredFinsetK K r, compactBlockWeight K d l a r b *
        compactBlockDiag ρ d β tag h (l:=l) (a:=a) ⟨b,s,M,X,u,π⟩) =
      ∑ Q ∈ (univ : Finset (MonicDegK K (d-2*b))).filter (fun Q => Squarefree Q.val),
        compactDiagMass ρ l a r β tag h s.val Q.val /
          ((qK K:ℝ)^(d+l+a) * (Iq K r:ℝ) * (qK K:ℝ)^(d-2*b-l)) := by
  let w (M : MonicDegK K l) (X : MonicDegK K a) (Q : MonicDegK K (d-2*b)) (π : K[X]) :=
    ‖compactSignedQ ρ β tag s.val Q.val h M.val X.val π‖^2
  have hres (M : MonicDegK K l) (X : MonicDegK K a) :
      (∑ u : degreeLT K l, ∑ π ∈ monicIrredFinsetK K r,
        ∑ Q ∈ compactQClass M u (d-2*b), w M X Q π) =
      ∑ Q ∈ (univ : Finset (MonicDegK K (d-2*b))).filter (fun Q => Squarefree Q.val),
        ∑ π ∈ monicIrredFinsetK K r, w M X Q π := by
    rw [sum_comm]
    simp_rw [fun π => compact_Q_class_sum M (fun Q => w M X Q π)]
    rw [sum_comm,sum_filter]
    refine sum_congr rfl fun Q _ => ?_
    by_cases hQ : Squarefree Q.val
    · rw [ite_eq_left hQ]
    · simp [w,compactSignedQ,hQ]
  simp_rw [compact_diag_point,← sum_div]
  refine congrArg (fun x : ℝ => x / _) ?_
  unfold compactDiagMass
  rw [sum_comm (s := (univ : Finset (MonicDegK K (d-2*b))).filter (fun Q => Squarefree Q.val))
    (t := (univ : Finset (MonicDegK K l)))]
  refine sum_congr rfl fun M _ => ?_
  rw [sum_comm (s := (univ : Finset (MonicDegK K (d-2*b))).filter (fun Q => Squarefree Q.val))
    (t := (univ : Finset (MonicDegK K a)))]
  exact sum_congr rfl fun X _ => hres M X

/-- The exact residual saving 1/q^(d−2b−l). The unsplit tag is
squared on each original row, before using any divisor estimate. -/
theorem compact_axis_diag_identity (ρ : Fin J → ℕ) (S : Finset ℕ) (d l a r : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X])
    (hS : ∀ b ∈ S, 2*b ≤ d) :
    (∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1 *
      compactBlockDiag ρ d β tag h i) =
    ∑ D ∈ compactAxisKept K d S,
      compactDiagMass ρ l a r β tag h (sqPartK D.val) (sqfCoreK D.val) /
        ((qK K:ℝ)^(d+l+a) * (Iq K r:ℝ) * (qK K:ℝ)^(d-2*(sqPartK D.val).natDegree-l)) := by
  let f (s Q : K[X]) := compactDiagMass ρ l a r β tag h s Q /
    ((qK K:ℝ)^(d+l+a) * (Iq K r:ℝ) * (qK K:ℝ)^(d-2*s.natDegree-l))
  refine Eq.trans ?_ (compact_axis_square_sum (K:=K) S hS f).symm
  rw [compactAxisBlocks,sum_sigma]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun s _ => ?_
  simp only [sum_product,f,s.property.2]
  exact compact_diag_fibre ρ d l a r β tag h s

/-- The lifted arithmetic weight whose full second moment pays for the
tag, retaining all coupling between M and F. -/
def compactDiagWeight (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (D _A M F : K[X]) : ℂ := β D * (muK F:ℂ) * tag M F

private theorem compact_diag_short (ρ : Fin J → ℕ) (l a r : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h s Q : K[X]) :
    compactDiagMass ρ l a r β tag h s Q =
      ∑ M ∈ compactShortSide (s^2*Q) h l, ∑ X : MonicDegK K a, ∑ π ∈ monicIrredFinsetK K r,
        ‖compactSignedQ ρ β tag s Q h M X.val π‖^2 := by
  rw [compactDiagMass,compactShortSide,sum_filter,sum_image Subtype.val_injective.injOn]
  refine sum_congr rfl fun M _ => ?_
  by_cases hg : IsCoprime (s^2*Q) M.val ∧ IsCoprime (s^2*Q*M.val) h
  · rw [ite_eq_left hg]
  · simp [compactSignedQ,hg]

private theorem compact_diag_point_bound
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : h.degree < (((s^2*Q).natDegree+l+a : ℕ) : WithBot ℕ))
    (hk : r+a = 2*k+1) (hρ : ∀ i, 0 < ρ i)
    (hL : s.natDegree+Q.natDegree+k ≤ n)
    (hp : 1 ≤ compactWitnessDensity ρ (s^2*Q) * (n:ℝ)^(2*J))
    {M : K[X]} (hM : M ∈ compactShortSide (s^2*Q) h l) (X : MonicDegK K a)
    {π : K[X]} (hπ : π ∈ monicIrredFinsetK K r) :
    ‖compactSignedQ ρ β tag s Q h M X.val π‖^2 ≤
      (n:ℝ)^(6*J) * ‖compactAxisLiftedWeight h (compactDiagWeight β tag) (s^2*Q) M X.val‖^2 := by
  let D := s^2*Q
  let e := (compactAxisLift D h M).2
  let F := D*X.val+e
  let Z := axisDivisorCount ρ D (axisD (π*Q) F)
  let Y := compactAxisLiftedWeight h (compactDiagWeight β tag) D M X.val
  let p := compactWitnessDensity ρ D
  obtain ⟨hm,hc,_⟩ := compactShortSide_mem.mp hM
  obtain ⟨hπm,hπd,_⟩ := mem_monicIrredFinsetK.mp hπ
  have he := (compact_axis_lift_stats ((hs.pow 2).mul hQ) hm hc hh).2.2
  rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow] at he
  obtain ⟨hum,hud,_⟩ := axisD_monic_and_deg_of_odd_prod hπm X.property.1 (M:=k)
    (by rw [hπm.natDegree_mul X.property.1,hπd,X.property.2,hk])
  have hmono := compact_axis_conductor_degree hs hQ (show IsMonicOfDegree π r from ⟨hπd,hπm⟩)
    (⟨axisD π X.val,hum,hud⟩ : MonicDegK K k) hk he
  have hu : ‖Z‖ ≤ (n:ℝ)^J := by
    have hd := compact_axis_divisor_mass hmono hρ
      (fun _ => (Nat.div_le_self _ _).trans hL) D
    change ‖axisDivisorCount ρ D (longConductor π s Q e (axisD π X.val))‖ ≤ _ at hd
    rw [longConductor_eq_axisD] at hd
    exact hd
  have hp' : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hpp : 1/p ≤ (n:ℝ)^(2*J) :=
    (div_le_iff₀ hp').mpr (by rw [mul_comm]; exact hp)
  have hc' : ‖compactSignedQ ρ β tag s Q h M X.val π‖ ≤ ‖Y‖ * (n:ℝ)^(3*J) := by
    unfold compactSignedQ
    dsimp only
    split
    · change ‖Y * (if π ∣ D*F*h then 0 else Z) / (p:ℂ)‖ ≤ _
      have hZ : ‖if π ∣ D*F*h then 0 else Z‖ ≤ (n:ℝ)^J := by
        split
        · rw [norm_zero]; positivity
        · exact hu
      rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp',
        div_eq_mul_one_div,show 3*J=J+2*J by omega,pow_add,← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hZ (norm_nonneg _)) hpp
        (by positivity) (by positivity)
    · rw [norm_zero]; positivity
  refine (pow_le_pow_left₀ (norm_nonneg _) hc' 2).trans_eq ?_
  rw [mul_pow,← pow_mul,show 3*J*2 = 6*J by omega,mul_comm]

private theorem compact_axis_diag_mass_sq (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (hs : s.Monic) (hQ : Q.Monic) (hdeg : (s^2*Q).natDegree=d) (hh : h.degree < ((d+l+a : ℕ) : WithBot ℕ))
    (hk : r+a = 2*k+1) (hr : r ≤ a+1) (hn : 4 ≤ n) (he : d+l+a = n)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ n ∧ 4*n ≤ qK K^ρ i) :
    compactDiagMass ρ l a r β tag h s Q ≤
      (Iq K r:ℝ) * (n:ℝ)^(6*J) *
        ∑ M ∈ compactShortSide (s^2*Q) h l, ∑ X : MonicDegK K a,
          ‖compactAxisLiftedWeight h (compactDiagWeight β tag) (s^2*Q) M X.val‖^2 := by
  have hL : s.natDegree+Q.natDegree+k ≤ n := by
    rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow] at hdeg
    omega
  have hp := compact_axis_density_lower ((hs.pow 2).mul hQ).ne_zero hn ρ
    (fun i => ⟨(hρ i).1,(hρ i).2.1,(show 4*(s^2*Q).natDegree
      ≤ 4*n by omega).trans (hρ i).2.2⟩)
  have hh' : h.degree < (((s^2*Q).natDegree+l+a:ℕ) : WithBot ℕ) :=
    by rwa [hdeg]
  rw [compact_diag_short,mul_sum]
  refine sum_le_sum fun M hM => ?_
  rw [mul_sum]
  refine sum_le_sum fun X _ => ?_
  refine (sum_le_sum (s := monicIrredFinsetK K r)
    (fun π hπ => compact_diag_point_bound β tag hs hQ hh' hk (fun i => (hρ i).1)
      hL hp hM X hπ)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  rfl


/-- Summation on the genuine D,M,X₀ coordinates. The polynomial
factor n^(6J) pays for the witness bound and the density reciprocal,
using only the lengths common to all D. -/
theorem compact_axis_diag_mass_bound (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (D : MonicDegK K d) (hh : h.degree < ((d+l+a : ℕ) : WithBot ℕ))
    (hk : r+a = 2*k+1) (hr : r ≤ a+1) (hn : 4 ≤ n) (he : d+l+a = n)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ n ∧ 4*n ≤ qK K^ρ i) :
    compactDiagMass ρ l a r β tag h (sqPartK D.val) (sqfCoreK D.val) ≤
      (Iq K r:ℝ) * (n:ℝ)^(6*J) *
        ∑ M ∈ compactShortSide D.val h l, ∑ X : MonicDegK K a,
          ‖compactAxisLiftedWeight h (compactDiagWeight β tag) D.val M X.val‖^2 := by
  obtain ⟨hs,hQ,_,hD⟩ := sqPartK_props D.property.1
  have hdeg : ((sqPartK D.val)^2*sqfCoreK D.val).natDegree = d := by
    rw [←hD,D.property.2]
  have hu := compact_axis_diag_mass_sq β tag hs hQ hdeg hh hk hr hn he hρ
  rw [← hD] at hu
  exact hu

private theorem compact_diag_div_bound {Y C Q I P T Z : ℝ}
    (hq : 0 < Q) (hi : 0 < I) (hp : 0 < P)
    (hY : 0 ≤ Y) (h : Y ≤ I*C*Z) (hle : P ≤ T) :
    Y / (Q*I*T) ≤ C*Z/(Q*P) := by
  refine (div_le_div_of_nonneg_left hY (by positivity)
    (mul_le_mul_of_nonneg_left hle (show 0 ≤ Q*I by positivity))).trans ?_
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp

/-- A common lower bound H for d−2b−l transfers unchanged to the full
diagonal. The second moment is taken with the actual short side. -/
theorem compact_axis_diag_moment (ρ : Fin J → ℕ) (S : Finset ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X]) (c : ℕ)
    (hh : h.degree < ((d+l+a:ℕ) : WithBot ℕ)) (hk : r+a = 2*k+1)
    (hr : 0 < r) (hr' : r ≤ a+1) (hn : 4 ≤ n) (he : d+l+a = n)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ n ∧ 4*n ≤ qK K^ρ i)
    (hS : ∀ b ∈ S, 2*b+l+H ≤ d)
    (hw : ∀ D ∈ compactAxisKept K d S, ∀ A : MonicDegK K (l+a),
      ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖compactDiagWeight β tag D.val A.val M ((D.val*A.val+h) /ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    (∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1 *
      compactBlockDiag ρ d β tag h i) ≤
      (n:ℝ)^(6*J) * ((n:ℝ)+1)^compactAxisLiftExponent c / (qK K:ℝ)^H := by
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have hq' : 1 ≤ (qK K:ℝ) := by exact_mod_cast (show 1 ≤ qK K from Fintype.card_pos)
  have hi : 0 < (Iq K r:ℝ) := by
    have hl := Iq_lower_bound (K:=K) hr
    have hx : 0 < qK K ^ r := pow_pos Fintype.card_pos _
    exact_mod_cast Nat.pos_of_ne_zero (fun h0 : Iq K r = 0 => by
      rw [h0,Nat.mul_zero,Nat.mul_zero] at hl; omega)
  have hbound (D) (hd : D ∈ compactAxisKept K d S) := compact_diag_div_bound
    (T := (qK K:ℝ)^(d-2*(sqPartK D.val).natDegree-l))
    (pow_pos hq (d+l+a)) hi (pow_pos hq H)
    (show 0 ≤ compactDiagMass ρ l a r β tag h (sqPartK D.val) (sqfCoreK D.val) by
      unfold compactDiagMass; positivity)
    (compact_axis_diag_mass_bound β tag D hh hk hr' hn he hρ)
    (pow_le_pow_right₀ hq' (by have := hS _ (mem_filter.mp hd).2; omega))
  rw [compact_axis_diag_identity _ _ _ _ _ _ _ _ _ (fun b hb => by have := hS b hb; omega)]
  refine (sum_le_sum hbound).trans ?_
  rw [← sum_div,← mul_sum]
  have hl := compact_axis_lift_second (compactAxisKept K d S) l a c
    (show h.degree < ((d+(l+a):ℕ) : WithBot ℕ) by rwa [← Nat.add_assoc]) (compactDiagWeight β tag) hw
  rw [← Nat.add_assoc,he] at hl
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl
    (show 0 ≤ (n:ℝ)^(6*J) by positivity)) (by positivity)).trans_eq ?_
  rw [he]
  field_simp

/-- Only the logarithmic square width is needed to absorb the diagonal;
the paper's 6u⁴ margin is stronger than the 3u² used here. -/
theorem compact_axis_diag_power (ρ : Fin J → ℕ) (S : Finset ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X]) (c B : ℕ)
    (hJ : 0 < J) (hh : h.degree < (n:WithBot ℕ)) (hk : r+a = 2*k+1)
    (hr : 0 < r) (hr' : r ≤ a+1) (hz : 16*n/J ≤ r) (he : d+l+a = n)
    (hn : 2^(10+J+6*J+2*compactAxisLiftExponent c+B) ≤ n)
    (hρ : ∀ i, r < 2*(J*ρ i) ∧ 2*ρ i < r)
    (hS : ∀ b ∈ S, b ≤ (Nat.clog 2 n)^2) (hg : 3*(Nat.clog 2 n)^2+l ≤ d)
    (hw : ∀ D ∈ compactAxisKept K d S, ∀ A : MonicDegK K (l+a),
      ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖compactDiagWeight β tag D.val A.val M ((D.val*A.val+h) /ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    (∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1 *
      compactBlockDiag ρ d β tag h i) ≤ 1/(n:ℝ)^B := by
  let u := Nat.clog 2 n
  let E := compactAxisLiftExponent c
  have hu : 10+J+6*J+2*E+B ≤ u :=
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.log_le_clog _ _)
  have hn₁ : 2^(10+J) ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 10+J ≤ 10+J+6*J+2*E+B by omega)).trans hn
  have hn₄ : 4 ≤ n := (show 4 ≤ 2^(10+J) from
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 10+J by omega)).trans hn₁
  have hsq : 8*u^2 ≤ r := compact_axis_square_cut hJ hn₁ le_rfl hz
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  have hpow : n ≤ qK K^u := (Nat.le_pow_clog (by decide : 1 < 2) n).trans
    (Nat.pow_le_pow_left hq _)
  have hρ' (i) : 0 < ρ i ∧ ρ i ≤ n ∧ 4*n ≤ qK K^ρ i := by
    have hi := hρ i
    have h₁ : 2*(J*(2*u)) ≤ r := by
      rw [Nat.mul_left_comm J 2 u]
      have hb : J*u ≤ u^2 := by rw [sq]; exact Nat.mul_le_mul_right u (by omega)
      omega
    have h₂ := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left (h₁.trans_lt hi.1))
    refine ⟨by omega,by omega,?_⟩
    apply le_trans _ (Nat.pow_le_pow_right (show 0 < qK K by omega) h₂.le)
    rw [Nat.mul_comm 2,pow_mul]
    exact (Nat.mul_le_mul_right n hn₄).trans ((sq n).symm.le.trans (Nat.pow_le_pow_left hpow _))
  have hbound := compact_axis_diag_moment ρ S β tag h c (by rwa [he]) hk hr hr' hn₄ he hρ'
    (H:=u^2) (fun b hb => by have := hS b hb; unfold u; omega) hw
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn₄
  have hq' : 0 < (qK K:ℝ) := by exact_mod_cast (show 0 < qK K by omega)
  refine hbound.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hsmall : ((n:ℝ)+1)^E ≤ (n:ℝ)^(2*E) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall
    (show 0 ≤ (n:ℝ)^(6*J) by positivity)) (show 0 ≤ (n:ℝ)^B by positivity)).trans ?_
  rw [← pow_add,← pow_add]
  have htr : n^(6*J+2*E+B) ≤ qK K^(u^2) := by
    refine (Nat.pow_le_pow_left hpow _).trans ?_
    rw [← pow_mul,sq]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega))
  exact_mod_cast htr

open Part36b1b

omit [CharP K 2] in
private theorem compact_diag_unsplit (C : ℕ) (β : K[X] → ℂ)
    (T : K[X] → K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    {D A M : K[X]} (hX : D*A ≠ 0) (hY : D*A+h ≠ 0)
    (hM : M ∈ monicDivisorsK (D*A+h))
    (hβ : ‖β D‖ ≤ compactDivisorMass D ^ C)
    (hT : ∀ M F, T M F ⊆ monicDivisorsK F)
    (hγ : ∀ M F, ∀ E ∈ T M F,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) :
    ‖compactDiagWeight β (fun M F => ∑ E ∈ T M F, γ M E) D A M ((D*A+h) /ₘ M)‖ ≤
      (compactDivisorMass (D*A)*compactDivisorMass (D*A+h))^(2*C+2) := by
  let F := fun M : K[X] => (D*A+h) /ₘ M
  let f := fun M E : K[X] => β D * (muK (F M) : ℂ) * γ M E
  have hu : 1 ≤ compactDivisorMass A ^ C :=
    one_le_pow₀ (compactDivisorMass_one_le (right_ne_zero_of_mul hX))
  have hsum :
      compactDiagWeight β (fun M F => ∑ E ∈ T M F, γ M E) D A M ((D*A+h) /ₘ M) =
      ∑ M ∈ ({M} : Finset K[X]), ∑ E ∈ T M (F M), f M E := by
    rw [sum_singleton,compactDiagWeight,mul_sum]
  rw [hsum]
  refine compact_axis_inner_weight_le hX hY C {M} (fun M => T M (F M)) f
    (singleton_subset_iff.mpr hM) (fun M _ => hT M (F M)) ?_
  intro M _ E hE
  have hμ : ‖(muK (F M):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast abs_muK_le_one (F M)
  have hb : ‖β D‖ * ‖(muK (F M):ℂ)‖ ≤ compactDivisorMass D ^ C * compactDivisorMass A ^ C :=
    ((mul_le_of_le_one_right (norm_nonneg _) hμ).trans hβ).trans
      (le_mul_of_one_le_right (pow_nonneg (compactDivisorMass_nonneg _) _) hu)
  unfold f
  rw [norm_mul,norm_mul]
  exact mul_le_mul hb (hγ _ _ _ hE) (norm_nonneg _)
    (mul_nonneg (pow_nonneg (compactDivisorMass_nonneg _) _)
      (pow_nonneg (compactDivisorMass_nonneg _) _))

/-- The actual coupled diagonal: all admissible M, any divisor mask T
on F, and the original β and γ. There is no tagged-moment hypothesis,
no assumption on individual covariances, and no use of α here. -/
theorem compact_axis_diag_coupled (ρ : Fin J → ℕ) (S : Finset ℕ) (β : K[X] → ℂ)
    (T : K[X] → K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ) (h : K[X]) (C B : ℕ)
    (hJ : 0 < J) (hh : h.degree < (n:WithBot ℕ)) (hk : r+a = 2*k+1)
    (hr : 0 < r) (hr' : r ≤ a+1) (hz : 16*n/J ≤ r) (he : d+l+a = n)
    (hn : 2^(10+J+6*J+2*compactAxisLiftExponent (2*C+2)+B) ≤ n)
    (hρ : ∀ i, r < 2*(J*ρ i) ∧ 2*ρ i < r)
    (hS : ∀ b ∈ S, b ≤ (Nat.clog 2 n)^2) (hg : 3*(Nat.clog 2 n)^2+l ≤ d)
    (hβ : ∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C)
    (hT : ∀ M F, T M F ⊆ monicDivisorsK F)
    (hγ : ∀ M F, ∀ E ∈ T M F,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) :
    (∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1 *
      compactBlockDiag ρ d β (fun M F => ∑ E ∈ T M F, γ M E) h i) ≤ 1/(n:ℝ)^B := by
  refine compact_axis_diag_power ρ S β _ h (2*C+2) B hJ hh hk hr hr' hz he hn hρ hS hg ?_
  intro D _ A M hM
  have hX := D.property.1.mul A.property.1
  have hdeg : (D.val*A.val).natDegree = n := by
    rw [D.property.1.natDegree_mul A.property.1,D.property.2,A.property.2,← Nat.add_assoc,he]
  have hy := hX.add_of_left
    (show h.degree < (D.val*A.val).degree by rwa [degree_eq_natDegree hX.ne_zero,hdeg])
  exact compact_diag_unsplit C β T γ hX.ne_zero hy.ne_zero (mem_filter.mp hM).1 (hβ D) hT hγ

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.compact_axis_diag_identity
#print axioms SuperPolyChar2.Part63.compact_axis_diag_mass_bound
#print axioms SuperPolyChar2.Part63.compact_axis_diag_moment
#print axioms SuperPolyChar2.Part63.compact_axis_diag_power
#print axioms SuperPolyChar2.Part63.compact_axis_diag_coupled
