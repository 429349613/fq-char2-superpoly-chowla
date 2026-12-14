import SuperPolyChar2.Part63CompactAxisOffDiagonal
import SuperPolyChar2.Part63CompactAxisLift

/-!
# Outer mass bookkeeping for the ordered off-diagonal

The denominator from Cauchy is used once, and each residue class has
exactly q^(t-l) possibilities before erasing the equal-Q pair. No
restriction on (Q₀,Q₁) other than inequality is introduced. The classes
not meeting the arithmetic masks are kept as contributions of zero.
-/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Part32a Part34 Part36b1b
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {d l a J k r m n t : ℕ} {h s Q M π : K[X]} {ρ : Fin J → ℕ}

private theorem compact_axis_pair_sum_le {ι : Type*} [DecidableEq ι] (R : Finset ι)
    (f : ι → ι → ℝ) {N B V : ℝ} (hN : 0 < N) (hR : (R.card:ℝ) = N)
    (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hf : ∀ i ∈ R, ∀ j ∈ R.erase i, f i j ≤ B) :
    (∑ i ∈ R, ∑ j ∈ R.erase i, f i j / (V*N)) ≤ N/V*B := by
  have hu : (∑ i ∈ R, ∑ j ∈ R.erase i, f i j) ≤ N * (N * B) := by
    have hlt (i) (hi : i ∈ R) : (∑ j ∈ R.erase i, f i j) ≤ N*B := by
      refine (sum_le_sum (hf i hi)).trans ?_
      rw [sum_const,nsmul_eq_mul,← hR]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset i R))) hB
    refine (sum_le_sum hlt).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,hR]
  simp_rw [← sum_div]
  refine (div_le_div_of_nonneg_right hu (mul_nonneg hV hN.le)).trans_eq ?_
  rw [mul_comm V, mul_div_mul_left _ _ hN.ne',div_mul_eq_mul_div]

/-- Outer estimate for the signed sum over ordered unequal pairs. The
bound is one-sided in the pair mass; no positive definiteness required. -/
theorem compact_axis_outer_bound (ρ : Fin J → ℕ) (S : Finset ℕ) (d l a r k m : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X])
    (ht : ∀ b ∈ S, 2*b+l ≤ d) (hr : 0 < r) {B : ℝ} (hB : 0 ≤ B)
    (hpair : ∀ b ∈ S, ∀ (s : MonicDegK K b) (M : MonicDegK K l)
      (u : degreeLT K l), ∀ π ∈ monicIrredFinsetK K r,
      ∀ Q₀ ∈ compactQClass M u (d-2*b), ∀ Q₁ ∈ (compactQClass M u (d-2*b)).erase Q₀,
        (∑ U : MonicDegK K k,
          compactAxisCrossRay ρ β tag s.val Q₀.val Q₁.val h M.val π a m U)
          ≤ (qK K:ℝ)^a * B) :
    compactAxisOffDiagonal ρ S d l a r k m β tag h ≤ 2 * B := by
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (compact_axis_block_mass K S d l a r ht hr).2 hB)
  rw [compactAxisOffDiagonal,compactAxisBlocks,sum_sigma,sum_mul]
  refine sum_le_sum fun b hb => ?_
  rw [sum_product,sum_mul]
  refine sum_le_sum fun s _ => ?_
  rw [sum_product,sum_mul]
  refine sum_le_sum fun M _ => ?_
  rw [sum_product]
  simp only [sum_product]
  have hb' := ht b hb
  have hQ (u : degreeLT K l) : ((compactQClass M u (d-2*b)).card:ℝ) =
        (qK K:ℝ)^(d-2*b-l) := by
    rw [compact_Q_class_card M u (by omega),Nat.cast_pow]
  rw [sum_const,card_univ,card_monicDegK,nsmul_eq_mul,Nat.cast_pow]
  simp only [mul_sum,sum_mul]
  refine sum_le_sum fun u _ => sum_le_sum fun π hπ => ?_
  let R := compactQClass M u (d-2*b)
  let f := fun Q₀ Q₁ : MonicDegK K (d-2*b) =>
    ∑ U : MonicDegK K k, compactAxisCrossRay ρ β tag s.val Q₀.val Q₁.val h M.val π a m U
  refine (compact_axis_pair_sum_le R f (pow_pos hq _) (hQ u)
    (mul_nonneg (pow_nonneg hq.le a) hB)
    (show 0 ≤ (qK K:ℝ)^(d+l+a) * (Iq K r:ℝ) by positivity) (hpair b hb s M u π hπ)).trans_eq ?_
  unfold compactBlockWeight
  ring

/-- Every frozen coefficient is bounded uniformly even off support.
The principal reciprocal is only used after the density lower bound. -/
theorem compact_axis_frozen_norm_le (β : K[X] → ℂ) (U : MonicDegK K k)
    (hs : s.Monic) (hQ : Q.Monic) (hM : IsMonicOfDegree M l)
    (hπ : IsMonicOfDegree π r) (hh : h.degree < (n : WithBot ℕ))
    (hk : r+a = 2*k+1) (hr : r ≤ a+1) (hn : 4 ≤ n)
    (he : (s^2*Q).natDegree+l+a = n)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ n ∧ 4*n ≤ qK K^ρ i) :
    ‖compactAxisFrozen ρ β s Q h M π a U‖ ≤ ‖β (s^2*Q)‖*(n:ℝ)^(3*J) := by
  have hd := ((hs.pow 2).mul hQ).ne_zero
  have hp := compact_axis_density_lower hd hn ρ (fun i =>
    ⟨(hρ i).1,(hρ i).2.1,(Nat.mul_le_mul_left _ (by omega : (s^2*Q).natDegree ≤ n)).trans
      (hρ i).2.2⟩)
  let p := compactWitnessDensity ρ (s^2*Q)
  have hp' : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hpp : 1/p ≤ (n:ℝ)^(2*J) :=
    (div_le_iff₀ hp').mpr (by rw [mul_comm]; exact hp)
  unfold compactAxisFrozen
  dsimp only
  split
  · rename_i hgate
    have hhe : h.degree < (((s^2*Q).natDegree+l+a:ℕ):WithBot ℕ) := by rwa [he]
    have he' := (compact_axis_lift_stats ((hs.pow 2).mul hQ) hM hgate.2.1 hhe).2.2
    rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow] at he' he
    have hC := compact_axis_conductor_degree hs hQ hπ U hk he'
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp',
      div_eq_mul_one_div,show 3*J=J+2*J by omega,pow_add,← mul_assoc]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hpp (by positivity)
      (by positivity)
    split
    · rw [norm_zero]; positivity
    · exact compact_axis_divisor_mass hC (fun i => (hρ i).1)
        (fun _ => (Nat.div_le_self _ _).trans (by omega)) _
  · rw [norm_zero]; positivity

omit [CharP K 2] in
/-- Short-label ℓ¹ bound. We intentionally keep the true cardinality of
the unexpanded set, not q^(H/2), in case the support is sparse. -/
theorem compact_axis_short_tag_norm {R : ℝ} {C : ℕ}
    (L : Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (hM : compactDivisorMass M ≤ R) (hL : ∀ E ∈ L, compactDivisorMass E ≤ R)
    (hγ : ∀ E ∈ L, ‖γ M E‖ ≤ compactDivisorMass M^C * compactDivisorMass E^C) :
    (∑ E ∈ L, ‖γ M E‖) ≤ (L.card:ℝ) * R^(2*C) := by
  have hR := (compactDivisorMass_nonneg M).trans hM
  rw [Nat.mul_comm 2,pow_mul,sq,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun E hE => (hγ E hE).trans
    (mul_le_mul (pow_le_pow_left₀ (compactDivisorMass_nonneg _) hM _)
      (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (hL E hE) _)
      (pow_nonneg (compactDivisorMass_nonneg _) _) (pow_nonneg hR _))

/-- Uniform envelope for powers of divisor counts over a full degree box. -/
theorem compact_axis_tau_envelope (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, ∀ f : K[X], f.Monic → f.natDegree ≤ n →
      compactDivisorMass f ≤ A*(qK K:ℝ)^(ε*(n:ℝ)) := by
  obtain ⟨A,hA,h⟩ := tauK_le_const_mul_rpow (K:=K) hε
  refine ⟨A,hA,?_⟩
  intro n f hf hd
  refine (h f hf).trans (mul_le_mul_of_nonneg_left ?_ hA.le)
  have hq : (2:ℝ) ≤ qK K := by exact_mod_cast (Fintype.one_lt_card : 2 ≤ qK K)
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hd) hε.le)

end
end SuperPolyChar2.Part63
