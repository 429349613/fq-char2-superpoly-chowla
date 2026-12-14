import SuperPolyChar2.Part63CompactAxisCovariance

/-!
# Compact long-axis main term: short-modulus Cauchy blocks

Fix the square root s of the square part, M, the full residue Q mod M and
X₀ before using Cauchy. The representative a_* is then independent of Q.
Keep the target gate in the outer A coefficient and π ∤ D F h in the
inner coefficients, without putting h in any new modulus.
-/

namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Part32a
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

variable {K : Type*} [Field K]
  {s Q M D D' h : K[X]} {d b l t a J r : ℕ}

private theorem compact_short_eq {f g : K[X]} (hM : M.Monic)
    (hf : f.degree < M.degree) (hg : g.degree < M.degree) (hd : M ∣ f-g) :
    f = g := by
  by_contra hn
  have hz := sub_ne_zero.mpr hn
  have hlt := (degree_sub_le f g).trans_lt (max_lt hf hg)
  rw [degree_eq_natDegree hz,degree_eq_natDegree hM.ne_zero,Nat.cast_lt] at hlt
  exact hlt.not_ge (natDegree_le_of_dvd hd hz)

/-- Matching the Q residue fixes a_* but not h₂. No coprimality
between s and Q is used, nor is there a congruence modulo h. -/
theorem compact_axis_lift_congr (hM : M.Monic) (hD : IsCoprime D M)
    (hc : M ∣ D-D') (h : K[X]) :
    IsCoprime D' M ∧ (compactAxisLift D h M).1 = (compactAxisLift D' h M).1 := by
  obtain ⟨t,ht⟩ := hc
  have hD' : IsCoprime D' M := by
    obtain ⟨u,v,hu⟩ := hD
    refine ⟨u,v+u*t,?_⟩
    linear_combination hu - u*ht
  have hl (E) (he : IsCoprime E M) :
      (compactAxisLift E h M).1.degree < M.degree ∧
        M*(compactAxisLift E h M).2 = E*(compactAxisLift E h M).1 + h := by
    unfold compactAxisLift
    rw [dite_eq_left (show M.Monic ∧ IsCoprime E M from ⟨hM,he⟩)]
    exact (compact_axis_lift_exists hM he h).choose_spec
  obtain ⟨hf,he⟩ := hl D hD
  obtain ⟨hg,he'⟩ := hl D' hD'
  refine ⟨hD',compact_short_eq hM hf hg (hD.symm.dvd_of_dvd_mul_left ?_)⟩
  refine ⟨(compactAxisLift D h M).2-(compactAxisLift D' h M).2 -
    t*(compactAxisLift D' h M).1,?_⟩
  linear_combination -he + he' - (compactAxisLift D' h M).1*ht

variable [Fintype K]

def compactQClass (M : MonicDegK K l) (u : degreeLT K l) (t : ℕ) :
    Finset (MonicDegK K t) :=
  univ.filter (fun Q => M.val ∣ Q.val - u.val)

theorem compact_Q_class_card (M : MonicDegK K l) (u : degreeLT K l) (ht : l ≤ t) :
    (compactQClass M u t).card = qK K^(t-l) := by
  have he := Part33a.card_monicDegK_ap_dvd (N:=t) (Q:=(1:K[X])) (C:= -u.val)
    M.property.1 isCoprime_one_left (M.property.2.le.trans ht)
  simpa only [compactQClass,sub_eq_add_neg,one_mul,M.property.2] using he

theorem compact_Q_class_sum {V : Type*} [AddCommMonoid V] (M : MonicDegK K l)
    (f : MonicDegK K t → V) :
    (∑ u : degreeLT K l, ∑ Q ∈ compactQClass M u t, f Q) = ∑ Q, f Q := by
  let rem (Q : MonicDegK K t) : degreeLT K l := ⟨Q.val %ₘ M.val, by
    rw [Polynomial.mem_degreeLT]
    have he := degree_modByMonic_lt Q.val M.property.1
    rwa [degree_eq_natDegree M.property.1.ne_zero,M.property.2] at he⟩
  have hf (u : degreeLT K l) :
      compactQClass M u t = univ.filter (fun Q => rem Q = u) := by
    ext Q
    rw [compactQClass,mem_filter,mem_filter]
    refine and_congr_right fun _ => ?_
    have h₁ : (rem Q).val.degree < M.val.degree := degree_modByMonic_lt _ M.property.1
    have h₂ : u.val.degree < M.val.degree := by
      rw [degree_eq_natDegree M.property.1.ne_zero,M.property.2]
      exact Polynomial.mem_degreeLT.mp u.property
    have hd : M.val ∣ (rem Q).val - Q.val := dvd_modByMonic_sub _ _
    constructor
    · intro he
      exact Subtype.ext (compact_short_eq M.property.1 h₁ h₂
        (by simpa only [sub_add_sub_cancel] using dvd_add hd he))
    · rintro rfl
      exact (dvd_neg.mp (by rwa [neg_sub]))
  simp_rw [hf]
  exact sum_fiberwise_of_maps_to (fun Q _ => mem_univ (rem Q)) f

theorem compact_Q_class_lift {M : MonicDegK K l} {u : degreeLT K l}
    {Q : MonicDegK K t} (hc : Q ∈ compactQClass M u t)
    (hd : IsCoprime (s^2*Q.val) M.val) (h : K[X]) :
    IsCoprime (s^2*u.val) M.val ∧
      (compactAxisLift (s^2*Q.val) h M.val).1 =
        (compactAxisLift (s^2*u.val) h M.val).1 := by
  apply compact_axis_lift_congr M.property.1 hd
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (mem_filter.mp hc).2 _

variable [CharP K 2]

/-- Actual A-side gate. The short lift is computed with a representative
of Q modulo M on the blocked side. -/
def compactOuterA (α : K[X] → ℂ) (D h M X₀ : K[X]) : ℂ :=
  let A := (compactAxisLift D h M).1 + M*X₀
  if IsCoprime h A then α A else 0

/-- The unsplit signed W-term on a row. Keep K*(M,F) whole here. -/
def compactSignedRow (ρ : Fin J → ℕ) (r : ℕ) (α β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s Q h M X₀ : K[X]) : ℂ :=
  let D := s^2*Q
  let e := (compactAxisLift D h M).2
  let F := D*X₀+e
  if Squarefree Q ∧ IsCoprime D M ∧ IsCoprime (D*M) h then
    compactOuterA α D h M X₀ *
      (β D * (muK F : ℂ) * tag M F * compactAxisWeight ρ r s Q h e X₀)
  else 0

/-- The inner Q-summand, with no α factor. There is no new congruence
condition on h; π dividing h still forces the summand to vanish. -/
def compactSignedQ (ρ : Fin J → ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s Q h M X₀ π : K[X]) : ℂ :=
  let D := s^2*Q
  let e := (compactAxisLift D h M).2
  let F := D*X₀+e
  if Squarefree Q ∧ IsCoprime D M ∧ IsCoprime (D*M) h then
    β D * (muK F : ℂ) * tag M F *
      (if π ∣ D*F*h then 0 else axisDivisorCount ρ D (axisD (π*Q) F)) /
      (compactWitnessDensity ρ D : ℂ)
  else 0

theorem compact_signed_block_row (ρ : Fin J → ℕ) (r : ℕ) (α β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s h X₀ : K[X]) {M : MonicDegK K l} {u : degreeLT K l}
    {Q : MonicDegK K t} (hQ : Q ∈ compactQClass M u t) :
    compactSignedRow ρ r α β tag s Q.val h M.val X₀ =
      compactOuterA α (s^2*u.val) h M.val X₀ *
        ((∑ π ∈ monicIrredFinsetK K r, compactSignedQ ρ β tag s Q.val h M.val X₀ π) /
          (Iq K r:ℂ)) := by
  by_cases ht : Squarefree Q.val ∧ IsCoprime (s^2*Q.val) M.val ∧
      IsCoprime (s^2*Q.val*M.val) h
  · have he : compactOuterA α (s^2*Q.val) h M.val X₀ =
        compactOuterA α (s^2*u.val) h M.val X₀ := by
      unfold compactOuterA
      rw [(compact_Q_class_lift hQ ht.2.1 h).2]
    simp only [compactSignedRow,compactSignedQ,ite_eq_left ht,he,compactAxisWeight_eq]
    rw [← sum_div, ← mul_sum]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  · simp only [compactSignedRow,compactSignedQ,ite_eq_right ht,sum_const_zero,zero_div,mul_zero]

/-- Exact finite block rearrangement. The residue variable is averaged over
all q^l choices with the same original normalization, including the zero
weight on inadmissible classes. -/
theorem compact_signed_block_split (ρ : Fin J → ℕ) (r t : ℕ) (α β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (s h X₀ : K[X]) (M : MonicDegK K l) :
    (∑ Q : MonicDegK K t,compactSignedRow ρ r α β tag s Q.val h M.val X₀) =
      ∑ u : degreeLT K l, ∑ π ∈ monicIrredFinsetK K r,
        compactOuterA α (s^2*u.val) h M.val X₀ *
          (∑ Q ∈ compactQClass M u t, compactSignedQ ρ β tag s Q.val h M.val X₀ π) /
            (Iq K r:ℂ) := by
  rw [← compact_Q_class_sum M]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_div,← mul_sum,sum_comm]
  simp only [sum_div,mul_sum]
  refine sum_congr rfl fun Q hQ => ?_
  rw [compact_signed_block_row ρ r α β tag s h X₀ hQ, sum_div,mul_sum]
  simp only [mul_div_assoc]

/-- The outer coordinates in order: b, s, M, X₀, u = Q mod M, π. -/
abbrev CompactAxisBlockIndex (K : Type*) [Field K] (l a : ℕ) :=
  Σ b : ℕ, MonicDegK K b × MonicDegK K l × MonicDegK K a × degreeLT K l × K[X]

def compactAxisBlocks (K : Type*) [Field K] [Fintype K] (S : Finset ℕ) (l a r : ℕ) :
    Finset (CompactAxisBlockIndex K l a) :=
  S.sigma (fun _ => univ ×ˢ univ ×ˢ univ ×ˢ univ ×ˢ monicIrredFinsetK K r)

def compactBlockWeight (K : Type*) [Field K] [Fintype K] (d l a r b : ℕ) : ℝ :=
  (qK K:ℝ)^(d-2*b-l) / ((qK K:ℝ)^(d+l+a) * (Iq K r:ℝ))

def compactBlockedOuter (α : K[X] → ℂ) (h : K[X]) (i : CompactAxisBlockIndex K l a) : ℂ :=
  let s := i.2.1.val
  let M := i.2.2.1.val
  let X₀ := i.2.2.2.1.val
  let u := i.2.2.2.2.1.val
  compactOuterA α (s^2*u) h M X₀

def compactBlockedInner (ρ : Fin J → ℕ) (d : ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (h : K[X]) (i : CompactAxisBlockIndex K l a) : ℂ :=
  let s := i.2.1.val
  let M := i.2.2.1
  let X₀ := i.2.2.2.1.val
  let u := i.2.2.2.2.1
  let π := i.2.2.2.2.2
  (∑ Q ∈ compactQClass M u (d-2*i.1), compactSignedQ ρ β tag s Q.val h M.val X₀ π) /
    (qK K:ℂ)^(d-2*i.1-l)

/-- Main signed term on the square-part coordinates. The A-side gate,
the Möbius sign on F, and the tag are real arithmetic data. -/
def compactSignedW (ρ : Fin J → ℕ) (S : Finset ℕ) (d l a r : ℕ)
    (α β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X]) : ℂ :=
  (∑ b ∈ S, ∑ s : MonicDegK K b, ∑ M : MonicDegK K l,
    ∑ X₀ : MonicDegK K a, ∑ Q : MonicDegK K (d-2*b),
      compactSignedRow ρ r α β tag s.val Q.val h M.val X₀.val) / (qK K:ℂ)^(d+l+a)

omit [CharP K 2] in
private theorem compact_block_scale (K : Type*) [Field K] [Fintype K]
    (x y : ℂ) (d l a r b : ℕ) :
    x*y / (Iq K r:ℂ) / (qK K:ℂ)^(d+l+a) =
    (compactBlockWeight K d l a r b:ℂ) * x * (y / (qK K:ℂ)^(d-2*b-l)) := by
  have hq : (qK K:ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=K)).ne'
  have hqp := pow_ne_zero (d-2*b-l) hq
  unfold compactBlockWeight
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_natCast]
  simp only [div_eq_mul_inv,mul_inv]
  apply Eq.trans _ (show (qK K:ℂ)^(d-2*b-l) * ((qK K:ℂ)^(d-2*b-l))⁻¹ *
      (x*y * (Iq K r:ℂ)⁻¹ * ((qK K:ℂ)^(d+l+a))⁻¹) = _ by ring)
  rw [mul_inv_cancel₀ hqp,one_mul]

theorem compact_axis_block_identity (ρ : Fin J → ℕ) (S : Finset ℕ) (d l a r : ℕ)
    (α β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X]) :
    compactSignedW ρ S d l a r α β tag h =
      ∑ i ∈ compactAxisBlocks K S l a r,
        (compactBlockWeight K d l a r i.1:ℂ) * compactBlockedOuter α h i *
          compactBlockedInner ρ d β tag h i := by
  rw [compactSignedW,compactAxisBlocks,sum_sigma,sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_div,sum_product]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_div,sum_product]
  refine sum_congr rfl fun M _ => ?_
  rw [sum_div,sum_product]
  refine sum_congr rfl fun X₀ _ => ?_
  rw [compact_signed_block_split,sum_div,sum_product]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun π _ => ?_
  exact compact_block_scale K _ _ d l a r b

private theorem compact_geom (q : ℝ) (hq : 2 ≤ q) (t : ℕ) :
    (∑ b ∈ range t, 1/q^b) ≤ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ,← div_div]
    rw [← sum_div,pow_zero,div_one]
    have hp : 0 < q := by linarith
    have hle : (∑ b ∈ range t, 1/q^b) / q ≤ 1 :=
      (div_le_one hp).mpr (ih.trans hq)
    linarith

private theorem compact_block_card_cost (b d l a r : ℕ)
    (ht : 2*b+l ≤ d) (hr : 0 < r) :
    ((qK K:ℝ)^b * ((qK K:ℝ)^l * ((qK K:ℝ)^a * ((qK K:ℝ)^l * (Iq K r:ℝ))))) *
      compactBlockWeight K d l a r b = 1/(qK K:ℝ)^b := by
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have hi : (Iq K r:ℝ) ≠ 0 := by
    have hl := Iq_lower_bound (K:=K) hr
    have hx : 0 < qK K ^ r := pow_pos Fintype.card_pos _
    exact_mod_cast (show Iq K r ≠ 0 from fun h0 => by
      rw [h0,Nat.mul_zero,Nat.mul_zero] at hl; omega)
  unfold compactBlockWeight
  rw [← mul_div_assoc,div_eq_div_iff (by positivity) (by positivity)]
  rw [one_mul,show d+l+a = b+l+a+l+(d-2*b-l)+b by omega]
  simp only [pow_add]
  ring

/-- The complete Cauchy outer measure, including nonunit residues with
zero inner weight. Nothing is paid for h or for the number of short
tags. -/
theorem compact_axis_block_mass (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (S : Finset ℕ) (d l a r : ℕ) (ht : ∀ b ∈ S, 2*b+l ≤ d) (hr : 0 < r) :
    (∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1) =
      (∑ b ∈ S, 1/(qK K:ℝ)^b) ∧
    (∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1) ≤ 2 := by
  have he : (∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1) =
      ∑ b ∈ S, 1/(qK K:ℝ)^b := by
    rw [compactAxisBlocks,sum_sigma]
    refine sum_congr rfl fun b hb => ?_
    dsimp only
    rw [sum_const]
    simp only [card_product,card_univ,card_monicDegK,card_degreeLTK,nsmul_eq_mul,
      Nat.cast_mul,Nat.cast_pow]
    exact compact_block_card_cost b d l a r (ht b hb) hr
  refine ⟨he,he.trans_le ?_⟩
  have hs : S ⊆ range (d+1) := fun b hb =>
    mem_range.mpr (by have := ht b hb; omega)
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    (compact_geom (qK K:ℝ) (by exact_mod_cast (Fintype.one_lt_card : 2 ≤ qK K)) (d+1))

omit [Fintype K] [CharP K 2] in
/-- Representatives in nonunit classes do not enlarge the argument of α.
The zero-lift convention there still produces a monic polynomial. -/
theorem compact_outer_degree (D h : K[X]) (M : MonicDegK K l) (X₀ : MonicDegK K a) :
    IsMonicOfDegree ((compactAxisLift D h M.val).1 + M.val*X₀.val) (l+a) := by
  have hlow : (compactAxisLift D h M.val).1.degree < M.val.degree := by
    unfold compactAxisLift
    split
    · rename_i hx
      exact (compact_axis_lift_exists M.property.1 hx.2 h).choose_spec.1
    · rw [degree_eq_natDegree M.property.1.ne_zero]
      simp
  have hm := M.property.1.mul X₀.property.1
  have hd : (M.val*X₀.val).natDegree = l+a := by
    rw [M.property.1.natDegree_mul X₀.property.1,M.property.2,X₀.property.2]
  have hlt := hlow.trans_le (show M.val.degree ≤ (M.val*X₀.val).degree by
    rw [degree_eq_natDegree M.property.1.ne_zero,degree_eq_natDegree hm.ne_zero,hd,M.property.2]
    exact_mod_cast (show l ≤ l+a by omega))
  rw [add_comm]
  exact ⟨(natDegree_add_eq_left_of_degree_lt hlt).trans hd,hm.add_of_left hlt⟩

omit [Fintype K] [CharP K 2] in
private theorem compact_outer_cap (α : K[X] → ℂ) (h : K[X]) {B : ℝ} (hb : 0 ≤ B)
    (hα : ∀ A : K[X], IsMonicOfDegree A (l+a) → ‖α A‖ ≤ B)
    (i : CompactAxisBlockIndex K l a) : ‖compactBlockedOuter α h i‖ ≤ B := by
  unfold compactBlockedOuter compactOuterA
  dsimp only
  split
  · exact hα _ (compact_outer_degree _ _ _ _)
  · rwa [norm_zero]

private theorem compact_weighted_cs {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (f g : ι → ℂ) (hw : ∀ i ∈ S, 0 ≤ w i) {B : ℝ}
    (hf : ∀ i ∈ S, ‖f i‖ ≤ B) (hm : (∑ i ∈ S, w i) ≤ 2) :
    ‖∑ i ∈ S, (w i:ℂ) * f i * g i‖^2 ≤ 2*B^2 * ∑ i ∈ S, w i * ‖g i‖^2 := by
  have hcs : (∑ i ∈ S, ‖(w i:ℂ) * f i * g i‖)^2 ≤
      (∑ i ∈ S, w i * ‖f i‖^2) * ∑ i ∈ S, w i * ‖g i‖^2 := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
      (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) ?_
    intro i hi
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i hi)]
    exact le_of_eq (by ring)
  have ha : (∑ i ∈ S, w i * ‖f i‖^2) ≤ 2*B^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hf i hi) 2) (hw i hi)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_right ha
      (sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)))))

/-- The Cauchy step for the actual W-piece. The inner average is over Q
only, at fixed s, M, X₀, u and π. The term with equal Q's has not been
estimated by summing over separate tags. -/
theorem compact_axis_block_cauchy (ρ : Fin J → ℕ) (S : Finset ℕ) (d l a r : ℕ)
    (α β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X])
    (ht : ∀ b ∈ S, 2*b+l ≤ d) (hr : 0 < r)
    {B : ℝ} (hb : 0 ≤ B) (hα : ∀ A : K[X], IsMonicOfDegree A (l+a) → ‖α A‖ ≤ B) :
    ‖compactSignedW ρ S d l a r α β tag h‖^2 ≤
      2*B^2 * ∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1 *
        ‖compactBlockedInner ρ d β tag h i‖^2 := by
  rw [compact_axis_block_identity]
  exact compact_weighted_cs _ _ _ _ (fun _ _ => by unfold compactBlockWeight; positivity)
    (fun i _ => compact_outer_cap α h hb hα i) (compact_axis_block_mass K S d l a r ht hr).2

def compactBlockDiag (ρ : Fin J → ℕ) (d : ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (h : K[X]) (i : CompactAxisBlockIndex K l a) : ℝ :=
  let s := i.2.1.val
  let M := i.2.2.1
  let X₀ := i.2.2.2.1.val
  let u := i.2.2.2.2.1
  let π := i.2.2.2.2.2
  (∑ Q ∈ compactQClass M u (d-2*i.1), ‖compactSignedQ ρ β tag s Q.val h M.val X₀ π‖^2) /
    ((qK K:ℝ)^(d-2*i.1-l))^2

def compactBlockCross (ρ : Fin J → ℕ) (d : ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (h : K[X]) (i : CompactAxisBlockIndex K l a) : ℝ :=
  let s := i.2.1.val
  let M := i.2.2.1
  let X₀ := i.2.2.2.1.val
  let u := i.2.2.2.2.1
  let π := i.2.2.2.2.2
  let L := compactQClass M u (d-2*i.1)
  let F := fun Q : MonicDegK K (d-2*i.1) => compactSignedQ ρ β tag s Q.val h M.val X₀ π
  (∑ Q ∈ L, ∑ Q' ∈ L.erase Q, (F Q * star (F Q')).re) / ((qK K:ℝ)^(d-2*i.1-l))^2

private theorem compact_norm_split {ι : Type*} [DecidableEq ι] (S : Finset ι) (F : ι → ℂ) :
    ‖∑ i ∈ S, F i‖^2 = (∑ i ∈ S, ‖F i‖^2) + ∑ i ∈ S, ∑ j ∈ S.erase i, (F i * star (F j)).re := by
  have hnorm (z : ℂ) : ‖z‖^2 = (z*star z).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [hnorm,star_sum,sum_mul_sum,Complex.re_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [Complex.re_sum,← sum_erase_add S _ hi,hnorm,add_comm]

theorem compact_axis_block_inner_sq (ρ : Fin J → ℕ) (d : ℕ) (β : K[X] → ℂ)
    (tag : K[X] → K[X] → ℂ) (h : K[X]) (i : CompactAxisBlockIndex K l a) :
    ‖compactBlockedInner ρ d β tag h i‖^2 =
      compactBlockDiag ρ d β tag h i + compactBlockCross ρ d β tag h i := by
  unfold compactBlockedInner compactBlockDiag compactBlockCross
  dsimp only
  rw [norm_div,norm_pow,Complex.norm_natCast,div_pow,compact_norm_split,add_div]

/-- The diagonal and the genuinely signed off-diagonal, on the very
same blocks as the unsplit W-sum. -/
theorem compact_axis_block_cauchy_split (ρ : Fin J → ℕ) (S : Finset ℕ) (d l a r : ℕ)
    (α β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X])
    (ht : ∀ b ∈ S, 2*b+l ≤ d) (hr : 0 < r)
    {B : ℝ} (hb : 0 ≤ B) (hα : ∀ A : K[X], IsMonicOfDegree A (l+a) → ‖α A‖ ≤ B) :
    ‖compactSignedW ρ S d l a r α β tag h‖^2 ≤
      2*B^2 * ((∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1 *
        compactBlockDiag ρ d β tag h i) +
        ∑ i ∈ compactAxisBlocks K S l a r, compactBlockWeight K d l a r i.1 *
          compactBlockCross ρ d β tag h i) := by
  refine (compact_axis_block_cauchy ρ S d l a r α β tag h ht hr hb hα).trans_eq ?_
  simp only [compact_axis_block_inner_sq,mul_add,sum_add_distrib]

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.compact_axis_lift_congr
#print axioms SuperPolyChar2.Part63.compact_Q_class_card
#print axioms SuperPolyChar2.Part63.compact_Q_class_sum
#print axioms SuperPolyChar2.Part63.compact_Q_class_lift
#print axioms SuperPolyChar2.Part63.compact_signed_block_row
#print axioms SuperPolyChar2.Part63.compact_signed_block_split
#print axioms SuperPolyChar2.Part63.compact_axis_block_identity
#print axioms SuperPolyChar2.Part63.compact_axis_block_mass
#print axioms SuperPolyChar2.Part63.compact_outer_degree
#print axioms SuperPolyChar2.Part63.compact_axis_block_cauchy
#print axioms SuperPolyChar2.Part63.compact_axis_block_inner_sq
#print axioms SuperPolyChar2.Part63.compact_axis_block_cauchy_split
