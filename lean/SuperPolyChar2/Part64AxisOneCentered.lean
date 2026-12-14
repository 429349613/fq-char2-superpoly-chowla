import SuperPolyChar2.Part64AxisOneRetained
import SuperPolyChar2.Part63CompactAxisCentered

/-!
# Centering and witness restoration for the genuine even sample box

The density is restored before taking the joint mean. The finite
removed factors and large gcds are paid on their actual labels.
The dummy scheduling integer is target-degree minus two.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Part32a Part63 Part36b1b Char2Chowla.Part29b
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J r k m l a v B t w n d b z : ℕ} {s Q h M : K[X]} {ρ : Fin J → ℕ}
set_option maxHeartbeats 1800000
def axisOneCompactCenteredError (s Q h : K[X]) (row : AxisOneRows K r k m)
    (ρ : Fin J → ℕ) (Δ : degreeLT K r) (i : AxisOneLabel Δ.val r) : ℂ :=
  (∑ z : degreeLT K m, axisDivisorCount ρ (s * Q * Δ.val)
    (longConductor i.1.val.1 s Q (axisOneRebasedOffset s Q h i.2.1 (2*k-r))
      (row Δ i.1 (i.2.2,z)).val)) / (qK K : ℂ)^m - compactWitnessDensity ρ (s*Q*Δ.val)

/-- Uniform per-row principal correction, in units of the original
density.  The harmless factor τ(R)^2 has been absorbed in the exponent. -/
theorem axisOneCentering {C₀ : ℝ} {row : AxisOneRows K r k m}
    {Δ : degreeLT K r} {i : AxisOneLabel Δ.val r}
    (hi : i ∈ axisOneRetained s Q h l row Δ)
    (ρ : Fin J → ℕ) (ht : (∑ i, ρ i) = t)
    (hs : s.Monic) (hQ : Q.Monic) (hb : s.natDegree = b) (hD : Q.natDegree + 2*b = d)
    (hkr : k = r+m) (hlarge : d+r ≤ n)
    (hfit : t+m/4+b ≤ d+k)
    (hw : ∀ c : ℕ, 4*c ≤ m → z ≤ 8*(d+k-b-c-t))
    (hτ : ∀ (R : K[X]) (w : ℕ), R.Monic → R.natDegree ≤ n → z ≤ 8*w →
      ((monicDivisorsK R).card : ℝ)^2 / (qK K : ℝ)^w ≤ C₀^2 / (qK K : ℝ)^(z/16)) :
    ‖axisOneCompactCenteredError s Q h row ρ Δ i - axisOnePhysicalError s Q h row ρ Δ i‖ ≤
      compactWitnessDensity ρ (s^2*Q) * (C₀^2 / (qK K:ℝ)^(z/16)) := by
  let g := axisOneGcd s Q h row Δ i
  let H := s*Q*Δ.val*C (s*Q*Δ.val).leadingCoeff⁻¹
  let R := H /ₘ g
  let w := s.natDegree+Q.natDegree+k-g.natDegree-t
  have hΔ := (axisOneRetained_mem.mp hi).2.nonzero
  have hsml : 4*g.natDegree ≤ m := (axisOneRetained_mem.mp hi).2.small
  have hd := natDegree_lt_of_mem_degreeLTK Δ.property hΔ
  have hH' : s*Q*Δ.val ≠ 0 := mul_ne_zero (hs.mul hQ).ne_zero hΔ
  have hH : H.Monic := monic_mul_leadingCoeff_inv hH'
  have hg : g.Monic := monicGcdK_monic _ _
  have hmul : g*R = H := by
    have hg' : g ∣ H := monicGcdK_dvd_right (Or.inr hH.ne_zero)
    obtain ⟨U,hU⟩ := hg'
    unfold R
    rw [hU, mul_divByMonic_cancel_left U hg]
  have hR := Monic.of_mul_monic_left hg (show (g*R).Monic by rwa [hmul])
  have hsum : g.natDegree+R.natDegree = s.natDegree+Q.natDegree+Δ.val.natDegree := by
    have hC : C (s*Q*Δ.val).leadingCoeff⁻¹ ≠ 0 := (mul_ne_zero_iff.mp hH.ne_zero).2
    rw [← hg.natDegree_mul hR,hmul]
    unfold H
    rw [natDegree_mul hH' hC,natDegree_C,Nat.add_zero,natDegree_mul (hs.mul hQ).ne_zero hΔ,
      hs.natDegree_mul hQ]
  have hlen : t+w = R.natDegree + m + (r-Δ.val.natDegree) := by unfold w; omega
  have hwd : z ≤ 8*w := by
    have := hw g.natDegree hsml
    unfold w
    omega
  unfold axisOneCompactCenteredError axisOnePhysicalError
  dsimp only
  rw [ht,sub_sub_sub_cancel_left]
  apply (compact_axis_principal_tau hR hlen ρ ht (s*Q*Δ.val)).trans
  rw [mul_div_assoc]
  exact mul_le_mul (compact_axis_pruned_density ρ s Q Δ.val) (hτ R w hR (by omega) hwd)
    (by positivity) (by unfold compactWitnessDensity; positivity)

omit [CharP K 2] in
private theorem axisOneLogDecay {C₀ : ℝ} {u A : ℕ}
    (hn : 0 < n) (hu : n ≤ qK K ^ u) (hlog : u*A ≤ z/16) :
    2*(1 / (n:ℝ)^A) + 2*(C₀^2 / (qK K:ℝ)^(z/16))^2 ≤
      (2 + 2*C₀^4) / (n:ℝ)^A := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq : 1 ≤ (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hpow : (n:ℝ)^A ≤ ((qK K:ℝ)^(z/16))^2 := by
    refine (pow_le_pow_left₀ hpos.le (by exact_mod_cast hu : (n:ℝ) ≤ (qK K:ℝ)^u) A).trans ?_
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ hq (by omega)
  rw [add_div, mul_div_assoc, div_pow, ← pow_mul,show 2*2 = (4:ℕ) by decide]
  have hcc := div_le_div_of_nonneg_left (show 0 ≤ C₀^4 by positivity) (pow_pos hpos A) hpow
  rw [← mul_div_assoc, mul_one]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hcc zero_le_two) _

set_option maxHeartbeats 2000000 in
/-- The actual centered retained-row estimate, including the principal
error.  The constant depends on K,J alone and the lengths work for all
admissible D,h.  The predicates retain all marked axes, not a chosen subset
of rays.  Centering here is by p(sQΔ), still before restoring the witnesses
dividing Δ.  This is not yet the complete insertion estimate for W. -/
theorem axisOneCenteredInverse (H : HayesSqrtRoots K) (hJ : 0 < J) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {n d l z u v A : ℕ}, l ≤ d → 4*z+4+2*d ≤ n →
      16+J*J+J ≤ z → 9*n ≤ J*z → n ≤ qK K^u →
      u*(6*J+5+A) ≤ z/2 → u*A ≤ z/16 → 16*v ≤ z →
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k = r+m ∧ d+l+(n+1-d-l) = n+1 ∧
      r+2*m = n+1-d-l ∧ r+(n+1-d-l) = 2*k ∧
    ∀ (s Q h : K[X]), s.Monic → Q.Monic → Squarefree Q → IsCoprime Q h →
      IsMonicOfDegree h (n+2) → Q.natDegree+2*s.natDegree = d → 2*s.natDegree ≤ z →
    ∃ row : AxisOneRows K r k m,
      (∀ Δ : degreeLT K r, Δ.val ≠ 0 →
        (∀ b i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val * z.val) ∧
        ∃ E : RayAxis Δ.val r →
            (degreeLT K r × degreeLT K m × degreeLT K m ≃ MonicDegK K (n+1-d-l)),
          ∀ b i x y, axisD b.val.1 ((E b (i,x,y)).val+X^(n+1-d-l+1)) = (row Δ b (i,x)).val) ∧
      (∑ Δ, ∑ i ∈ axisOneRetained s Q h l row Δ,
        ‖axisOneCompactCenteredError s Q h row (witnessDegree J (d+r+v)) Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^r * (qK K : ℝ)^l *
          (compactWitnessDensity (witnessDegree J (d+r+v)) (s^2 * Q))^2) ≤ C₁ / (n:ℝ)^A := by
  obtain ⟨C₀,hC₀,hτ⟩ := compact_axis_tau_decay K hJ
  refine ⟨2+2*C₀^4,by positivity,?_⟩
  intro n d l z u v A hl hroom hbig hJn hu hlog hlogA hv
  obtain ⟨r,k₀,m,hr,hm,hgap,ha,hrm,hk₀,hn,ht,hmJ,hrJ,htu,hfit₀,hw₀⟩ :=
    compact_axis_choose_lengths hl hroom hJ hbig hJn hlog hv
  let k := k₀+1
  have hkr : k = r+m := by unfold k; omega
  have ha' : d+l+(n+1-d-l)=n+1 := by omega
  have hrm' : r+2*m=n+1-d-l := by omega
  have hk : r+(n+1-d-l)=2*k := by omega
  have hfit (b : ℕ) (hb : 2*b≤z) : d+r+v+m/4+b≤d+k := by
    have hf := hfit₀ b hb
    unfold k
    omega
  have hw (b c : ℕ) (hb : 2*b≤z) (hc : 4*c≤m) : m≤8*(d+k-b-c-(d+r+v)) :=
    (hw₀ b c hb hc).trans (Nat.mul_le_mul_left 8 (by unfold k; omega))
  refine ⟨r,k,m,hr,hm,hkr,ha',hrm',hk,?_⟩
  intro s Q h hs hQ hsq hh hhdeg hD hsmall
  obtain ⟨row,hrow,hmain⟩ := axisOne_retained_inverse H hJ hn ht hmJ hrJ
    (by omega) (by omega) hs hQ hsq hh hhdeg rfl hD ha' hrm' hk (hfit _ hsmall)
    hsmall hm hgap hu htu hlog
  refine ⟨row,hrow,?_⟩
  let ρ := witnessDegree J (d+r+v)
  have hsum : (∑ j, ρ j) = d+r+v := (longAxis_witnessDegrees_of_budget hJ ht hmJ hrJ).2.2.1
  have hc : (∑ Δ, ((axisOneRetained s Q h l row Δ).card : ℝ)) ≤
      (Iq K r:ℝ)^2 * (qK K : ℝ)^r * (qK K : ℝ)^l := by
    exact_mod_cast compact_retained_card s Q h l row
  have he := compact_axis_adjust (axisOneRetained s Q h l row)
    (axisOneCompactCenteredError s Q h row ρ) (axisOnePhysicalError s Q h row ρ) hc
    (p := compactWitnessDensity ρ (s^2*Q)) (E := C₀^2 / (qK K:ℝ)^(z/16))
    (fun _ _ hi => axisOneCentering hi ρ hsum hs hQ rfl hD hkr (by omega)
      (hfit _ hsmall) (fun c hc => hm.trans (hw _ _ hsmall hc))
      (fun R w hR hRn => hτ R n z w hR hRn hJn))
  exact he.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hmain (by positivity)) _).trans
    (axisOneLogDecay (C₀ := C₀) (by omega) hu hlogA))


theorem axisOneCenteredUniform (H : HayesSqrtRoots K) (hJ : 0 < J) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ A : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ d l v : ℕ, l ≤ d → 68*n ≤ J*(n-2*d) → J*v ≤ n →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k = r+m ∧ d+l+(n+1-d-l) = n+1 ∧
      r+2*m = n+1-d-l ∧ r+(n+1-d-l) = 2*k ∧
    ∀ (s Q h : K[X]), s.Monic → Q.Monic → Squarefree Q → IsCoprime Q h →
      IsMonicOfDegree h (n+2) → Q.natDegree+2*s.natDegree = d → 2*s.natDegree ≤ z →
    ∃ row : AxisOneRows K r k m,
      (∀ Δ : degreeLT K r, Δ.val ≠ 0 →
        (∀ b i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val * z.val) ∧
        ∃ E : RayAxis Δ.val r →
            (degreeLT K r × degreeLT K m × degreeLT K m ≃ MonicDegK K (n+1-d-l)),
          ∀ b i x y, axisD b.val.1 ((E b (i,x,y)).val+X^(n+1-d-l+1)) = (row Δ b (i,x)).val) ∧
      (∑ Δ, ∑ i ∈ axisOneRetained s Q h l row Δ,
        ‖axisOneCompactCenteredError s Q h row (witnessDegree J (d+r+v)) Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^r * (qK K : ℝ)^l *
          (compactWitnessDensity (witnessDegree J (d+r+v)) (s^2 * Q))^2) ≤ C₁ / (n:ℝ)^A := by
  obtain ⟨C₁,hC,h⟩ := axisOneCenteredInverse H hJ
  refine ⟨C₁,hC,fun A => ⟨(J*(16+J*J+J) + J*(16*(6*J+5+A)) + 6)^2,?_⟩⟩
  intro n hn d l v hl hd hv
  obtain ⟨hroom,hbig,hJn,hu,hlog,hlogA,hv'⟩ :=
    compact_axis_schedule (show 2 ≤ qK K from Fintype.one_lt_card) hJ hn hd hv
  exact h hl hroom hbig hJn hu hlog hlogA hv'


theorem axisOneGcdBadLabels (row : AxisOneRows K r k m)
    {Δ : degreeLT K r} (b : RayAxis Δ.val r)
    (hrow : ∀ i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hs : s.Monic) (hQ : Q.Monic) (hΔ : Δ.val ≠ 0) (hb : 8*s.natDegree ≤ m)
    (hk : m/8 ≤ k) (hM : M.Monic) (hc : IsCoprime (s^2*Q) M)
    (hsq : Squarefree Q) (hπ : IsCoprime Q b.val.1) (hh : IsCoprime Q h) :
    ((univ : Finset (degreeLT K r)).filter fun i =>
      m < 4*(axisOneGcd s Q h row Δ (b,M,i)).natDegree).card * qK K^(m/8) ≤
      (monicDivisorsK (s*Δ.val)).card * qK K^r := by
  have he₀ : M*(compactAxisLift (s^2*Q) h M).2 = s^2*Q*(compactAxisLift (s^2*Q) h M).1+h := by
    simpa only [mul_zero,add_zero,zero_add] using (compact_axis_lift_gate hM hc h 0).1.symm
  have he : M*(axisOneRebasedOffset s Q h M (2*k-r)) =
      s^2*Q*((compactAxisLift (s^2*Q) h M).1+M*X^(2*k-r+1))+h := by
    unfold axisOneRebasedOffset
    linear_combination he₀
  have hunit : IsCoprime (Part32a.axisD (b.val.1*Q) (axisOneRebasedOffset s Q h M (2*k-r))) Q := by
    simpa only [longConductor,mul_zero,zero_add] using
      (longConductor_coprime 0 he hsq hπ hh).symm
  have ht := compact_axis_gcd_bad_rows (row Δ b) hrow hs hQ hΔ hunit hb hk
  rw [card_degreeLTK] at ht
  exact ht


def axisOneCompactAllLabels (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r) :
    Finset (AxisOneLabel Δ.val r) :=
  ((compactTriples s Q h l Δ) ×ˢ (univ : Finset (degreeLT K r))).map
    (Equiv.prodAssoc _ _ _).toEmbedding

theorem axisOneCompactAllLabelsMem {Δ : degreeLT K r} {i : AxisOneLabel Δ.val r} :
    i ∈ axisOneCompactAllLabels s Q h l Δ ↔ (i.1,i.2.1) ∈ compactTriples s Q h l Δ := by
  rw [axisOneCompactAllLabels,mem_map]
  constructor
  · rintro ⟨⟨j,b⟩,hj,rfl⟩
    exact (mem_product.mp hj).1
  · intro hi
    exact ⟨((i.1,i.2.1),i.2.2),mem_product.mpr ⟨hi,mem_univ _⟩,rfl⟩

theorem axisOneRetainedIffSmall {Δ : degreeLT K r} {row : AxisOneRows K r k m}
    {i : AxisOneLabel Δ.val r} :
    i ∈ axisOneRetained s Q h l row Δ ↔ i ∈ axisOneCompactAllLabels s Q h l Δ ∧
      4 * (axisOneGcd s Q h row Δ i).natDegree ≤ m := by
  rw [axisOneRetained_mem,axisOneCompactAllLabelsMem,compactTriples_mem]
  constructor
  · rintro ⟨hm,hi⟩
    exact ⟨⟨hm,hi.nonzero,hi.prime,hi.distinct,hi.good₁,hi.good₂,hi.cop₁,hi.cop₂,hi.lift,
      hi.target⟩,hi.small⟩
  · rintro ⟨hi,hg⟩
    exact ⟨hi.monic,⟨hi.nonzero,hi.prime,hi.distinct,hi.good₁,hi.good₂,hi.cop₁,hi.cop₂,
      hi.lift,hi.target,hg⟩⟩

/-- The denominator counts ordered prime pairs, not determinants. -/
theorem axisOneSumAllLabels (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r)
    (f : AxisOneLabel Δ.val r → ℝ) :
    (∑ i ∈ axisOneCompactAllLabels s Q h l Δ, f i) =
      ∑ b ∈ compactTriples s Q h l Δ, ∑ j : degreeLT K r, f (b.1,b.2,j) := by
  rw [axisOneCompactAllLabels,sum_map,sum_product]
  rfl

/-- A spatial, fully unpruned count on one row. Here D only records
the exclusions for the witnesses. -/
def axisOneCompactRawRow (ρ : Fin J → ℕ) (D s Q c : K[X])
    (row : degreeLT K r × degreeLT K m ≃ MonicDegK K k)
    (i : degreeLT K r) : ℂ :=
  (∑ z : degreeLT K m, axisDivisorCount ρ D (s*Q*(row (i,z)).val+c)) /
    (qK K : ℂ)^m - compactWitnessDensity ρ D

private theorem axisOneSq (x y : ℂ) :
    ‖x-y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2).trans
    (by nlinarith [sq_nonneg (‖x‖-‖y‖)])

def compactRestoreBudget (q J B r v : ℕ) : ℝ :=
  2 * ((B:ℝ)^(2*J) * r / (q:ℝ)^v) + 2 * ((J:ℝ) * r / (q:ℝ)^v)^2

/-- Pruning followed by centering, then comparison with the original
centered count. There is no factor q^m or q^r left in the relative cost. -/
theorem axisOneDeltaRow {Δ c : K[X]} {L : ℕ}
    (row : degreeLT K r × degreeLT K m ≃ MonicDegK K k)
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i ∧ ρ i ≤ k)
    (hΔ : Δ ≠ 0) (hd : Δ.natDegree ≤ r) (hk : k = r + m)
    (hU : ∀ U : MonicDegK K k, IsMonicOfDegree (s*Q*U.val+c) L)
    (hB : ∀ i, L/ρ i ≤ B) :
    (∑ i, ‖axisOneCompactRawRow ρ (s^2*Q) s Q c row i - axisOneCompactRawRow ρ (s*Q*Δ) s Q c row i‖^2)
      ≤ (qK K:ℝ)^r * compactRestoreBudget (qK K) J B r v := by
  let f (U : MonicDegK K k) := axisDivisorCount ρ (s^2*Q) (s*Q*U.val+c) -
    axisDivisorCount ρ (s*Q*Δ) (s*Q*U.val+c)
  let X (i : degreeLT K r) :=
    (∑ z : degreeLT K m, f (row (i,z))) / (qK K : ℂ)^m
  let p : ℂ := (compactWitnessDensity ρ (s^2*Q) : ℂ) - compactWitnessDensity ρ (s*Q*Δ)
  have hq := qK_cast_pos (K:=K)
  have hdp : (Δ.natDegree : ℝ) ≤ r := by exact_mod_cast hd
  have hp : ‖p‖ ≤ (J:ℝ)*r/(qK K:ℝ)^v := by
    unfold p
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    refine (compact_axis_delta_density s Q
      (fun i => ⟨(hρ i).1,(hρ i).2.1⟩) hΔ).trans ?_
    gcongr
  have hX : (∑ i, ‖X i‖^2) ≤
      (qK K : ℝ)^r * ((B:ℝ)^(2*J) * r / (qK K:ℝ)^v) := by
    refine (compact_axis_row_jensen row f).trans
      ((div_le_div_of_nonneg_right (compact_axis_delta_second_restricted hρ hΔ hU hB)
          (by positivity)).trans ?_)
    rw [hk,pow_add,div_div,div_le_iff₀ (by positivity)]
    calc
      _ ≤ (qK K:ℝ)^r*(qK K:ℝ)^m*(B:ℝ)^(2*J)*r := by gcongr
      _ = _ := by field_simp
  have hpt (i) :
      ‖axisOneCompactRawRow ρ (s^2*Q) s Q c row i - axisOneCompactRawRow ρ (s*Q*Δ) s Q c row i‖^2 ≤
        2*‖X i‖^2 + 2*((J:ℝ)*r/(qK K:ℝ)^v)^2 := by
    have he : axisOneCompactRawRow ρ (s^2*Q) s Q c row i - axisOneCompactRawRow ρ (s*Q*Δ) s Q c row i =
        X i - p := by
      unfold X p f axisOneCompactRawRow
      rw [sum_sub_distrib,sub_div]
      ring
    rw [he]
    exact (axisOneSq _ _).trans (by gcongr)
  refine (sum_le_sum (fun i _ => hpt i)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,card_degreeLTK,nsmul_eq_mul,Nat.cast_pow]
  unfold compactRestoreBudget
  linarith

/-- Per-triple estimates aggregate without any loss in Δ. -/
theorem axisOneAllLabelsBound
    (f : ∀ Δ : degreeLT K r, AxisOneLabel Δ.val r → ℝ)
    {E : ℝ} (hE : 0 ≤ E)
    (hrow : ∀ Δ, ∀ b ∈ compactTriples s Q h l Δ,
      (∑ i : degreeLT K r, f Δ (b.1,b.2,i)) ≤ (qK K:ℝ)^r*E) :
    (∑ Δ, ∑ i ∈ axisOneCompactAllLabels s Q h l Δ, f Δ i) ≤
      (Iq K r:ℝ)^2 * (qK K:ℝ)^r * (qK K:ℝ)^l * E := by
  have hc : (∑ Δ : degreeLT K r, ((compactTriples s Q h l Δ).card : ℝ)) ≤
      (Iq K r:ℝ)^2 * (qK K:ℝ)^l := by exact_mod_cast compact_triples_card s Q h l r
  calc
    _ ≤ ∑ Δ : degreeLT K r, ∑ _b ∈ compactTriples s Q h l Δ, (qK K:ℝ)^r * E := by
      refine sum_le_sum (fun Δ _ => ?_)
      rw [axisOneSumAllLabels]
      exact sum_le_sum (hrow Δ)
    _ = (∑ Δ : degreeLT K r, ((compactTriples s Q h l Δ).card : ℝ)) *
        ((qK K:ℝ)^r*E) := by simp only [sum_const,nsmul_eq_mul,sum_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

/-- The full witness count centered at the original density p(s²Q).
This quantity does not mention a ray or a gcd. -/
def axisOneCompactOriginalError (s Q h : K[X]) (row : AxisOneRows K r k m)
    (ρ : Fin J → ℕ) (Δ : degreeLT K r) (i : AxisOneLabel Δ.val r) : ℂ :=
  axisOneCompactRawRow ρ (s^2*Q) s Q
    (Part32a.axisD (i.1.val.1 * Q) (axisOneRebasedOffset s Q h i.2.1 (2*k-r)))
    (row Δ i.1) i.2.2

private theorem axisOneTripleConductor {Δ : degreeLT K r} {b : CompactTriple Δ.val r}
    (hb : b ∈ compactTriples s Q h l Δ)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1))
    (hk : r+a = 2*k) (U : MonicDegK K k) :
    IsMonicOfDegree (s*Q*U.val +
      Part32a.axisD (b.1.val.1 * Q) (axisOneRebasedOffset s Q h b.2 (2*k-r)))
        (s.natDegree + Q.natDegree + k) := by
  have spec := compactTriples_mem.mp hb
  have he := (axisOne_rebased_lift hs hQ spec.monic spec.lift hh).2
  rw [show 2*k-r=a by omega]
  exact compact_axis_conductor_degree (a:=a+1) hs hQ b.1.property.1 U (by omega) he


theorem axisOneRestoreDeltaTotal (row : AxisOneRows K r k m)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1))
    (hk : r+a = 2*k) (hkm : k = r + m)
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i ∧ ρ i ≤ k)
    (hB : ∀ i, (s.natDegree + Q.natDegree + k)/ρ i ≤ B) :
    (∑ Δ, ∑ i ∈ axisOneCompactAllLabels s Q h l Δ,
      ‖axisOneCompactOriginalError s Q h row ρ Δ i - axisOneCompactCenteredError s Q h row ρ Δ i‖^2) ≤
      (Iq K r:ℝ)^2 * (qK K:ℝ)^r * (qK K:ℝ)^l *
        compactRestoreBudget (qK K) J B r v := by
  refine axisOneAllLabelsBound _ (by unfold compactRestoreBudget; positivity) ?_
  intro Δ i hi
  have hn := (compactTriples_mem.mp hi).nonzero
  have hU := axisOneTripleConductor hi hs hQ hh hk
  have H := axisOneDeltaRow (s := s) (Q := Q)
    (c := Part32a.axisD (i.1.val.1 * Q) (axisOneRebasedOffset s Q h i.2 (2*k-r)))
    (row Δ i.1) hρ hn (natDegree_lt_of_mem_degreeLTK Δ.property hn).le hkm hU hB
  simpa only [axisOneCompactOriginalError, axisOneCompactCenteredError, axisOneCompactRawRow, longConductor] using H

private theorem axisOneShiftBudget {W p E x y e : ℝ}
    (hW : 0 ≤ W) (hE : 0 ≤ E) (hx : x ≤ 2*y+2*e) (he : e ≤ W*E) :
    x/(W*p^2) ≤ 2*(y/(W*p^2)) + 2*E/p^2 := by
  by_cases hw : W = 0
  · rw [hw,zero_mul,div_zero,div_zero,mul_zero,zero_add]
    positivity
  refine (div_le_div_of_nonneg_right (hx.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left he zero_le_two) _)) (by positivity)).trans_eq ?_
  rw [add_div, ← mul_div_assoc, div_mul_eq_div_div (2*(W*E)), mul_left_comm 2 W,
    mul_div_cancel_left₀ _ hw]

/-- Joint bound after restoring the witness set and reference density.
Only the large-gcd cut remains within the good triple set. -/
theorem axisOneRestoreDelta (row : AxisOneRows K r k m)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1))
    (hk : r+a = 2*k) (hkm : k = r + m)
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i ∧ ρ i ≤ k)
    (hB : ∀ i, (s.natDegree + Q.natDegree + k)/ρ i ≤ B) :
    let p := compactWitnessDensity ρ (s^2*Q)
    let W := (Iq K r:ℝ)^2 * (qK K:ℝ)^r * (qK K:ℝ)^l
    (∑ Δ, ∑ i ∈ axisOneRetained s Q h l row Δ,
      ‖axisOneCompactOriginalError s Q h row ρ Δ i‖^2) / (W*p^2) ≤
      2*((∑ Δ, ∑ i ∈ axisOneRetained s Q h l row Δ,
        ‖axisOneCompactCenteredError s Q h row ρ Δ i‖^2) / (W*p^2)) +
      2*compactRestoreBudget (qK K) J B r v / p^2 := by
  intro p W
  refine axisOneShiftBudget (by unfold W; positivity) (by unfold compactRestoreBudget; positivity)
    ?_ (axisOneRestoreDeltaTotal row hs hQ hh hk hkm hρ hB)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun Δ _ => ?_
  have hsub : axisOneRetained s Q h l row Δ ⊆ axisOneCompactAllLabels s Q h l Δ :=
    fun _ hi => (axisOneRetainedIffSmall.mp hi).1
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)) zero_le_two) _)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let x := axisOneCompactOriginalError s Q h row ρ Δ i
  let y := axisOneCompactCenteredError s Q h row ρ Δ i
  have hxy := axisOneSq y (y-x)
  rw [sub_sub_cancel,norm_sub_rev y] at hxy
  exact hxy

/-- The excluded gcd contribution is supported only on genuine bad
labels. The original witnesses are already restored in this quantity. -/
def axisOneCompactBadMass (s Q h : K[X]) (row : AxisOneRows K r k m)
    (ρ : Fin J → ℕ) (Δ : degreeLT K r) (i : AxisOneLabel Δ.val r) : ℝ :=
  if m < 4 * (axisOneGcd s Q h row Δ i).natDegree then
    ‖axisOneCompactOriginalError s Q h row ρ Δ i‖^2 else 0

theorem axisOneOriginalCap {Δ : degreeLT K r} {i : CompactTriple Δ.val r}
    (hi : i ∈ compactTriples s Q h l Δ)
    (row : AxisOneRows K r k m)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1))
    (hk : r+a = 2*k) (hρ : ∀ j, 0 < ρ j)
    (hB : ∀ j, (s.natDegree + Q.natDegree + k)/ρ j ≤ B)
    (j : degreeLT K r) :
    ‖axisOneCompactOriginalError s Q h row ρ Δ (i.1,i.2,j)‖ ≤ (B:ℝ)^J+1 := by
  unfold axisOneCompactOriginalError axisOneCompactRawRow
  dsimp only
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div,norm_pow,Complex.norm_natCast,div_le_iff₀ (pow_pos (qK_cast_pos (K:=K)) _)]
    refine (norm_sum_le _ _).trans ?_
    have hu := axisOneTripleConductor hi hs hQ hh hk
    refine (sum_le_sum (s := univ) (fun z _ =>
      compact_axis_divisor_mass (hu (row Δ i.1 (j,z))) hρ hB (s^2*Q))).trans ?_
    rw [sum_const,card_univ,card_degreeLTK,nsmul_eq_mul,Nat.cast_pow,mul_comm]
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by
      unfold compactWitnessDensity; positivity)]
    exact compact_axis_density_le_one ρ _

set_option maxHeartbeats 580000 in
/-- Every bad representative costs the same q^m lifts, so the large-gcd
tail can be added back on the actual label space. No squarefreeness or
coprimality restriction on Δ is imposed. -/
theorem axisOneRestoreGcdTotal (row : AxisOneRows K r k m)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hs : s.Monic) (hQ : Q.Monic) (hsq : Squarefree Q) (hc : IsCoprime Q h)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1))
    (hk : r+a = 2*k) (hb : 8*s.natDegree ≤ m) (hk' : m/8 ≤ k)
    (hρ : ∀ j, 0 < ρ j) (hB : ∀ j, (s.natDegree + Q.natDegree + k)/ρ j ≤ B)
    {E : ℝ} (hE : 0 ≤ E)
    (hτ : ∀ Δ : degreeLT K r, Δ.val ≠ 0 →
      ((Part36b1b.monicDivisorsK (s*Δ.val)).card : ℝ) ≤ E*(qK K:ℝ)^(m/8)) :
    (∑ Δ, ∑ i ∈ axisOneCompactAllLabels s Q h l Δ, axisOneCompactBadMass s Q h row ρ Δ i) ≤
      (Iq K r:ℝ)^2 * (qK K:ℝ)^r * (qK K:ℝ)^l * (E*((B:ℝ)^J+1)^2) := by
  refine axisOneAllLabelsBound _ (by positivity) ?_
  intro Δ i hi
  have htr := compactTriples_mem.mp hi
  have hn := htr.nonzero
  have hπ : IsCoprime Q i.1.val.1 :=
    (i.1.property.2.1.coprime_iff_not_dvd.mpr htr.good₁).of_mul_right_left.of_mul_right_right.symm
  have hcount := axisOneGcdBadLabels row i.1 (hrow Δ hn i.1) hs hQ hn hb hk'
    htr.monic.monic htr.lift hsq hπ hc
  let T := (univ : Finset (degreeLT K r)).filter fun j =>
    m < 4 * (axisOneGcd s Q h row Δ (i.1,i.2,j)).natDegree
  have hcard : (T.card:ℝ) ≤ (qK K:ℝ)^r * E := by
    have hcount' : (T.card:ℝ) * (qK K:ℝ)^(m/8) ≤
        ((Part36b1b.monicDivisorsK (s*Δ.val)).card:ℝ) * (qK K:ℝ)^r := by
      exact_mod_cast hcount
    apply le_of_mul_le_mul_right _ (pow_pos (qK_cast_pos (K:=K)) (m/8))
    exact (hcount'.trans (mul_le_mul_of_nonneg_right (hτ Δ hn) (by positivity))).trans_eq
      (by ring)
  unfold axisOneCompactBadMass
  rw [← sum_filter]
  refine (sum_le_sum (s := T) (fun j _ => pow_le_pow_left₀ (norm_nonneg _)
    (axisOneOriginalCap hi row hs hQ hh hk hρ hB j) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)

theorem axisOneOriginalSplit (s Q h : K[X]) (l : ℕ)
    (row : AxisOneRows K r k m) (ρ : Fin J → ℕ) (Δ : degreeLT K r) :
    (∑ i ∈ axisOneCompactAllLabels s Q h l Δ, ‖axisOneCompactOriginalError s Q h row ρ Δ i‖^2) =
      (∑ i ∈ axisOneRetained s Q h l row Δ, ‖axisOneCompactOriginalError s Q h row ρ Δ i‖^2) +
      ∑ i ∈ axisOneCompactAllLabels s Q h l Δ, axisOneCompactBadMass s Q h row ρ Δ i := by
  have he : axisOneRetained s Q h l row Δ = (axisOneCompactAllLabels s Q h l Δ).filter
      (fun i => 4 * (axisOneGcd s Q h row Δ i).natDegree ≤ m) := by
    ext i
    rw [axisOneRetainedIffSmall,mem_filter]
  rw [he,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold axisOneCompactBadMass
  by_cases hsmall : 4*(axisOneGcd s Q h row Δ i).natDegree ≤ m
  · rw [ite_eq_left hsmall,ite_eq_right (not_lt.mpr hsmall),add_zero]
  · rw [ite_eq_right hsmall,ite_eq_left (lt_of_not_ge hsmall),zero_add]

private theorem axisOneCostDrop {W E x p : ℝ} (hW : 0 ≤ W) (hE : 0 ≤ E)
    (hx : x ≤ W*E) : x/(W*p^2) ≤ E/p^2 := by
  refine (div_le_div_of_nonneg_right hx (by positivity)).trans ?_
  by_cases hw : W = 0
  · rw [hw,zero_mul,zero_div]
    positivity
  rw [mul_div_mul_left _ _ hw]

set_option maxHeartbeats 580000 in
/-- Restoration of both cuts. The left side is a sum of the squared
original row means on the full set of good ordered triples. Both
bad-label costs are normalized by the original p(D)^2. -/
theorem axisOneRestoreAll (row : AxisOneRows K r k m)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hs : s.Monic) (hQ : Q.Monic) (hsq : Squarefree Q) (hc : IsCoprime Q h)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1))
    (hk : r+a = 2*k) (hb : 8*s.natDegree ≤ m) (hkm : k = r + m)
    (hρ : ∀ i, 0 < ρ i ∧ v ≤ ρ i ∧ ρ i ≤ k)
    (hB : ∀ i, (s.natDegree + Q.natDegree + k)/ρ i ≤ B)
    {E : ℝ} (hE : 0 ≤ E)
    (hτ : ∀ Δ : degreeLT K r, Δ.val ≠ 0 →
      ((Part36b1b.monicDivisorsK (s*Δ.val)).card : ℝ) ≤ E*(qK K:ℝ)^(m/8)) :
    let p := compactWitnessDensity ρ (s^2*Q)
    let W := (Iq K r:ℝ)^2 * (qK K:ℝ)^r * (qK K:ℝ)^l
    (∑ Δ, ∑ i ∈ axisOneCompactAllLabels s Q h l Δ,
      ‖axisOneCompactOriginalError s Q h row ρ Δ i‖^2) / (W*p^2) ≤
      2*((∑ Δ, ∑ i ∈ axisOneRetained s Q h l row Δ,
        ‖axisOneCompactCenteredError s Q h row ρ Δ i‖^2) / (W*p^2)) +
      (2*compactRestoreBudget (qK K) J B r v + E*((B:ℝ)^J+1)^2)/p^2 := by
  intro p W
  simp_rw [axisOneOriginalSplit s Q h l row ρ]
  rw [sum_add_distrib,add_div, add_div _ (E*_ ^2),← add_assoc]
  exact add_le_add (axisOneRestoreDelta row hs hQ hh hk hkm hρ hB)
    (axisOneCostDrop (by unfold W; positivity) (by positivity)
      (axisOneRestoreGcdTotal row hrow hs hQ hsq hc hh hk hb (by omega)
        (fun i => (hρ i).1) hB hE hτ))

/-- Divide the count bound by the row length. The determinant is not
assumed monic: only its associate is used for the divisor estimate. -/
private theorem axisOnePolyBudget {n q z A : ℕ} {p C₀ : ℝ} (hq : 2 ≤ q)
    (hn : 1 ≤ n) (hJn : J ≤ n) (hr : r ≤ n)
    (hp : 1 ≤ p * (n:ℝ)^(2*J))
    (hpow : (n:ℝ)^(6*J+4+A) ≤ (q:ℝ)^v) (hz : v ≤ z/32) :
    (2 * compactRestoreBudget q J n r v + (C₀^2 / (q:ℝ)^(z/32))*((n:ℝ)^J+1)^2) / p^2 ≤
      (8+4*C₀^2) / (n:ℝ)^A := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnr : (r:ℝ) ≤ n := by exact_mod_cast hr
  have hnj : (J:ℝ) ≤ n := by exact_mod_cast hJn
  have hp' : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hqv : 1 ≤ (q:ℝ)^v := one_le_pow₀ hq'
  have hQ : 0 < (q:ℝ)^v := zero_lt_one.trans_le hqv
  have hnormal : 1/p ≤ (n:ℝ)^(2*J) := (div_le_iff₀ hp').mpr (by rwa [mul_comm _ p])
  have hD : compactRestoreBudget q J n r v ≤ 4*((n:ℝ)^(2*J+4) / (q:ℝ)^v) := by
    have h₁ : (n:ℝ)^(2*J)*r/(q:ℝ)^v ≤ (n:ℝ)^(2*J+4)/(q:ℝ)^v := by
      rw [pow_add]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hnr.trans (le_self_pow₀ hn' (by decide : (4:ℕ) ≠ 0))) (by positivity)) hQ.le
    have h₂ : ((J:ℝ)*r/(q:ℝ)^v)^2 ≤ (n:ℝ)^(2*J+4)/(q:ℝ)^v := by
      rw [div_pow]
      have hle : ((J:ℝ)*r)^2 ≤ (n:ℝ)^4 := by
        calc
          _ ≤ ((n:ℝ)*n)^2 := by gcongr
          _ = (n:ℝ)^4 := by ring
      exact div_le_div₀ (by positivity) (hle.trans (pow_le_pow_right₀ hn' (by omega)))
        hQ (le_self_pow₀ hqv (by decide : (2:ℕ) ≠ 0))
    unfold compactRestoreBudget
    linarith
  have hC : C₀^2/(q:ℝ)^(z/32)*((n:ℝ)^J+1)^2 ≤
      4*C₀^2*((n:ℝ)^(2*J+4)/(q:ℝ)^v) := by
    have h1 : (n:ℝ)^J+1 ≤ 2*(n:ℝ)^J := by linarith [one_le_pow₀ (n := J) hn']
    have h2 : (n:ℝ)^(J*2) ≤ (n:ℝ)^(2*J+4) := pow_le_pow_right₀ hn' (by omega)
    calc
      _ ≤ C₀^2/(q:ℝ)^v*(2*(n:ℝ)^J)^2 := by
        exact mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) hQ
          (pow_le_pow_right₀ hq' hz)) (pow_le_pow_left₀ (by positivity) h1 _) (by positivity)
          (by positivity)
      _ = 4*C₀^2*((n:ℝ)^(J*2)/(q:ℝ)^v) := by rw [pow_mul]; ring
      _ ≤ _ := by gcongr
  have hf : (n:ℝ)^(2*J+4) / (q:ℝ)^v * ((n:ℝ)^(2*J))^2 ≤ 1/(n:ℝ)^A := by
    have hpn := zero_lt_one.trans_le hn'
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hQ (pow_pos hpn _),one_mul,← pow_mul,← pow_add,
      ← pow_add,show 2*J+4+2*J*2+A = 6*J+4+A by omega]
    exact hpow
  rw [div_eq_mul_one_div _ (p^2),show 1/p^2 = (1/p)^2 by rw [div_pow,one_pow]]
  have hE : 0 ≤ compactRestoreBudget q J n r v := by unfold compactRestoreBudget; positivity
  refine (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hD zero_le_two) hC)
    (pow_le_pow_left₀ (by positivity) hnormal 2) (sq_nonneg _) (by positivity)).trans ?_
  refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hf
    (show 0 ≤ 8+4*C₀^2 by positivity)).trans_eq ?_)
  · ring
  · ring

private theorem axisOneRestoreNumeric {q z n A : ℕ} (hq : 2 ≤ q) (hJ : 0 < J)
    (hn : (J*(2*J+32)*(6*J+4+A)+6)^2 ≤ n) (hJn : 9*n ≤ J*z) :
    ∃ v : ℕ, v ≤ z/32 ∧ 2*(J*v) ≤ z ∧ 4*n ≤ q^v ∧ n^(6*J+4+A) ≤ q^v := by
  let u := n.sqrt
  let v := u*(6*J+4+A)
  have hl : J*(2*J+32)*(6*J+4+A)+6 ≤ u := Nat.le_sqrt'.mpr hn
  have hb : (2*J+32)*v ≤ z := by
    apply Nat.le_of_mul_le_mul_left _ hJ
    have he : J*((2*J+32)*v) = u*(J*(2*J+32)*(6*J+4+A)) := by unfold v; ring
    rw [he]
    exact (Nat.mul_le_mul_left u (show J*(2*J+32)*(6*J+4+A) ≤ u by omega)).trans
      ((Nat.sqrt_le n).trans (by omega))
  rw [Nat.add_mul, Nat.mul_assoc] at hb
  have hsq (t : ℕ) (ht : 6 ≤ t) : (t+1)^2 ≤ 2^t := by
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      rw [pow_succ 2 t]
      nlinarith
  have hu : n ≤ q^u :=
    (show n ≤ (u+1)^2 by simpa [u,sq] using (Nat.lt_succ_sqrt n).le).trans
      ((hsq u (by omega)).trans (Nat.pow_le_pow_left hq _))
  have hp : n^(6*J+4+A) ≤ q^v := by
    unfold v
    rw [pow_mul]
    exact Nat.pow_le_pow_left hu _
  have hn₀ : 4 ≤ n := by have : u ≤ n := Nat.sqrt_le_self n; omega
  refine ⟨v,by omega,by omega, ?_,hp⟩
  exact (Nat.mul_le_mul_right n hn₀).trans
    ((sq n).symm.le.trans ((Nat.pow_le_pow_right (by omega) (show 2 ≤ 6*J+4+A by omega)).trans hp))

set_option maxHeartbeats 2000000 in
/-- True unpruned row means on the complete off-diagonal good-prime family.
Both deleted sets, including the large-gcd rows, are summed back with the
original witness density.  No sum over the shift occurs in this estimate. -/
theorem axisOneGoodUniform (H : HayesSqrtRoots K) (hJ : 0 < J) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ A : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ d l v : ℕ, l ≤ d → 68*n ≤ J*(n-2*d) → J*v ≤ n →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k = r+m ∧ d+l+(n+1-d-l) = n+1 ∧
      r+2*m = n+1-d-l ∧ r+(n+1-d-l) = 2*k ∧
    ∀ (s Q h : K[X]), s.Monic → Q.Monic → Squarefree Q → IsCoprime Q h →
      IsMonicOfDegree h (n+2) → Q.natDegree+2*s.natDegree = d → 8*s.natDegree ≤ z →
    ∃ row : AxisOneRows K r k m,
      (∀ Δ : degreeLT K r, Δ.val ≠ 0 →
        (∀ b i z, (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val * z.val) ∧
        ∃ E : RayAxis Δ.val r →
            (degreeLT K r × degreeLT K m × degreeLT K m ≃ MonicDegK K (n+1-d-l)),
          ∀ b i x y, axisD b.val.1 ((E b (i,x,y)).val+X^(n+1-d-l+1)) = (row Δ b (i,x)).val) ∧
      (∑ Δ, ∑ i ∈ axisOneCompactAllLabels s Q h l Δ,
        ‖axisOneCompactOriginalError s Q h row (witnessDegree J (d+r+v)) Δ i‖^2) /
        ((Iq K r : ℝ)^2 * (qK K : ℝ)^r * (qK K : ℝ)^l *
          (compactWitnessDensity (witnessDegree J (d+r+v)) (s^2 * Q))^2) ≤ C₁ / (n:ℝ)^A := by
  obtain ⟨C₁,hC,h⟩ := axisOneCenteredUniform H hJ
  obtain ⟨C₀,hC₀,hτ⟩ := compact_gcd_decay K hJ
  refine ⟨2*C₁+(8+4*C₀^2),by positivity,?_⟩
  intro A
  obtain ⟨N,hN⟩ := h A
  refine ⟨N + (J*(2*J+32)*(6*J+4+A)+6)^2 + (J*(16+J*J+J) + J*(16*(6*J+5+A)) + 6)^2,?_⟩
  intro n hn d l v hl hd hv z
  obtain ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hpos⟩ := hN n (by omega) d l v hl hd hv
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  obtain ⟨hrm₀,hbig,hJn,_,_,_,hv'⟩ := compact_axis_schedule (A:=A) hq hJ (by omega) hd hv
  obtain ⟨v₀,hv₁,hv₂,h4,hpow⟩ := axisOneRestoreNumeric (A:=A) hq hJ (by omega) hJn
  have htn : d+r+v ≤ n := by omega
  have hmJ := Nat.mul_le_mul_left J hm
  have hrJ := Nat.mul_le_mul_left J hr
  have hdegs := (longAxis_witnessDegrees_of_budget (J:=J) (t:=d+r+v) (m:=m) (r:=r)
    hJ (by omega) (by omega) (by omega)).2.2.2
  let ρ := witnessDegree J (d+r+v)
  have hρ (i : Fin J) : 0 < ρ i ∧ v₀ ≤ ρ i ∧ ρ i ≤ k := by
    have he := hdegs i
    have hvlt := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left
       (hv₂.trans_lt ((show z ≤ d+r+v by omega).trans_lt he.2.1)))
    unfold ρ
    omega
  refine ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,?_⟩
  intro s Q h hs hQ hsq hc hh hD hsmall
  obtain ⟨row,hrow,hmain⟩ := hpos s Q h hs hQ hsq hc hh hD (by omega)
  refine ⟨row,hrow,?_⟩
  have hdD : (s^2*Q).natDegree = d := by rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow]; omega
  have hhh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+(n+1-d-l)+1) := by
    rwa [show 2*s.natDegree+Q.natDegree+l+(n+1-d-l)+1=n+2 by omega]
  have hB (i) : (s.natDegree + Q.natDegree + k)/ρ i ≤ n := (Nat.div_le_self _ _).trans (by omega)
  have hτ' := hτ (r:=r) hJn (by omega) hm s hs (by omega)
  have hadj := axisOneRestoreAll row (fun Δ hΔ => (hrow Δ hΔ).1) hs hQ hsq hc hhh hk
    (by omega) (by omega) hρ hB (E:=C₀^2/(qK K:ℝ)^(z/32)) (by positivity) hτ'
  have hnorm := compact_axis_density_lower ((hs.pow 2).mul hQ).ne_zero (n:=n) (by omega) ρ
    (fun i => ⟨(hρ i).1,(hρ i).2.2.trans (by omega),
      (show 4*(s^2*Q).natDegree ≤ 4*n by omega).trans (h4.trans
        (Nat.pow_le_pow_right (by omega) (hρ i).2.1))⟩)
  have hcost := axisOnePolyBudget (q:=qK K) (z:=z) (v:=v₀) (A:=A) (r:=r) (C₀:=C₀)
    hq (by omega) (by omega) (by omega) hnorm (by exact_mod_cast hpow) hv₁
  refine hadj.trans ((add_le_add (mul_le_mul_of_nonneg_left hmain zero_le_two) hcost).trans_eq ?_)
  ring

end
end SuperPolyChar2.Part64
