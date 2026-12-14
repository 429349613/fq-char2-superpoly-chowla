import SuperPolyChar2.Part64AxisOneMarkers
import SuperPolyChar2.Part63CompactAxisFrobenius
import SuperPolyChar2.Part64AxisOneSource

/-!
# True short-box sign average on the distinct Orientation 1 rows

The exact frozen sign identity is replayed on the monic rebasing of
`Z`; the physical square-translation box is only (V_m), not (V_{m+1}).
We use the larger box only for the pointwise identity, never for an
average. The unchanged smaller box pays the marked saving itself.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B Char2Chowla.Part27a3A Char2Chowla.Part27b2A Char2Chowla.Part27b2C
open Part32a Part39a Part63
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {π s h M : K[X]} {J r k m a l t H : ℕ} {ρ : Fin J → ℕ} {β : K[X] → ℂ}
  {tag : K[X] → K[X] → ℂ} {U : MonicDegK K k}

theorem axisOne_cross_frozen {Q : Fin 2 → K[X]}
    (hn : axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0) :
    ∀ i, axisOneFrozen ρ β s (Q i) h M π a U ≠ 0 := by
  intro i hn'
  apply hn
  unfold axisOneCrossRay
  fin_cases i
  · rw [show axisOneFrozen ρ β s (Q 0) h M π a U = 0 from hn',zero_mul,zero_mul,
      Complex.zero_re]
  · rw [show axisOneFrozen ρ β s (Q 1) h M π a U = 0 from hn',star_zero,mul_zero,zero_mul,
      Complex.zero_re]

theorem axisOne_frozen_stats {Q : K[X]} (hM : IsMonicOfDegree M l)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1))
    (hn : axisOneFrozen ρ β s Q h M π a U ≠ 0) :
    Squarefree Q ∧ ¬ π ∣ Q ∧ ¬ π ∣ axisOneFibreStart s Q h M π a U ∧
    IsCoprime (s^2*Q) (axisOneRebasedOffset s Q h M a) ∧
    (axisOneRebasedOffset s Q h M a).degree < ((2*s.natDegree+Q.natDegree+(a+1):ℕ):WithBot ℕ) := by
  unfold axisOneFrozen at hn
  dsimp only at hn
  split at hn
  · rename_i hu
    have hnd : ¬ π ∣ s^2*Q*axisOneFibreStart s Q h M π a U*h := by
      intro hd
      rw [ite_eq_left hd,mul_zero,zero_div] at hn
      exact hn rfl
    have hd : ¬ π ∣ s^2*Q := fun ht => hnd
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht _) _)
    obtain ⟨hlift,he⟩ := axisOne_rebased_lift hs hQ hM hu.2.1 hh
    have hc := hu.2.2.of_mul_left_left.add_mul_left_right
      ((compactAxisLift (s^2*Q) h M).1+M*X^(a+1))
    rw [add_comm,← hlift] at hc
    exact ⟨hu.1,fun ht => hd (dvd_mul_of_dvd_right ht _),
      fun ht => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht _) _),
      hc.of_mul_right_right,he⟩
  · exact False.elim (hn rfl)

theorem axisOne_fibre_conductor (Q : K[X])
    (hp : IsMonicOfDegree π r) (hi : Irreducible π)
    (ha : r+2*m=a) (hk : r+a=2*k) (U : MonicDegK K k) :
    longConductor π s Q (axisOneRebasedOffset s Q h M a) U.val =
      axisD (π*Q) (axisOneFibreStart s Q h M π a U) := by
  rw [← axisOne_section_spec hp hi.squarefree ha hk U]
  exact axisOne_rebased_conductor π s Q h M (axisOneSection π a U).val a

omit [Fintype K] [CharP K 2] in
private theorem compact_axis_mark_simple {P C : K[X]} (hp : P.Monic) (hir : Irreducible P)
    (hC : C.Monic) (hdiv : P ∣ C) (hS : ¬ P^2 ∣ C) :
    P ∈ irredSuppK (sqfreePartK C) := by
  have h₀ := (dvd_iff_multK_pos hp hir.prime hC.ne_zero).mp hdiv
  have h₁ : ¬ 2 ≤ multK C P := fun hh =>
    hS ((pow_dvd_iff_multK_le hp hir.prime hC.ne_zero 2).mpr hh)
  exact mem_irredSuppK_sqfreePartK.mpr
    ⟨(mem_irredSuppK_iff hC.ne_zero).mpr ⟨hp,hir,hdiv⟩,by omega⟩

def axisOnePairC (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (a : ℕ) (U : MonicDegK K k) (i : Fin 2) : K[X] :=
  longConductor π s (Q i) (axisOneRebasedOffset s (Q i) h M a) U.val

set_option maxHeartbeats 1200000 in
/-- The joint x-mean on each short-tag class, for the actual two long-axis
rows. H controls both squarefull pieces. Each selected marker is a
separate bin. No marking prime is required to avoid h. -/
theorem axisOne_good_frozen {Q : Fin 2 → K[X]} {R : K[X]}
    (j₀ : Fin J) (hρ : Function.Injective ρ) (hM : IsMonicOfDegree M l)
    (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t)
    (hp : IsMonicOfDegree π r) (hi : Irreducible π)
    (ha : r+2*m=a) (hk : r+a=2*k) (hk₀ : 1 ≤ k) (hH : 1 ≤ H)
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+1))
    (hn : axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0)
    (P : Fin 2 → Fin J → K[X])
    (hmark : ∀ i j, P i j ∈ monicIrredFinsetK K (ρ j) ∧
      P i j ∣ axisOnePairC s Q h M π a U i ∧ ¬(P i j)^2 ∣ axisOnePairC s Q h M π a U i)
    (hiso : ¬ P 0 j₀ ∣ axisOnePairC s Q h M π a U 1)
    (hunit : ¬ P 0 j₀ ∣ π*s*Q 0)
    (hfull : ∀ i, (sqfullPartK (axisOnePairC s Q h M π a U i)).natDegree ≤ H)
    (hR : R.Monic) (hRh : R.natDegree ≤ H)
    (hrow : s.natDegree+t+k+6*H+2 ≤ m+∑ j, ρ j)
    (hshort : ∀ j, ρ j+6*H+2 ≤ m) (hbox : 2*ρ j₀+5*H+2 ≤ m) (ht : H < ρ j₀) :
    let Rf := compactLowFreeze (axisOnePairC s Q h M π a U) R
    ∀ w : degreeLT K Rf.natDegree,
    |wAvg (fun x : degreeLT K (m-Rf.natDegree) =>
        ∏ i, (muK (axisOneFibreF s (Q i) h M π a U (w.val+Rf*x.val)):ℝ))|^(8^(2*J+1)) ≤
      2 / Real.sqrt ((qK K:ℝ)^(ρ j₀)) + ((2:ℝ)^(3*(2*J+1))-1)*((qK K:ℝ)^H)⁻¹ := by
  intro Rf w
  let C := axisOnePairC s Q h M π a U
  let Z₀ := (axisOneSection π a U).val
  let Z := Z₀+X^(a+1)
  let e := fun i => axisOneRebasedOffset s (Q i) h M a
  have hZ : IsMonicOfDegree Z (a+1) :=
    axisOne_shift_degree
      (show IsMonicOfDegree Z₀ a from
        ⟨(axisOneSection π a U).property.2,(axisOneSection π a U).property.1⟩)
      (show IsMonicOfDegree (X^(a+1):K[X]) (a+1) from ⟨natDegree_X_pow _,monic_X_pow _⟩)
  have hBase (i : Fin 2) (x : K[X]) :
      compactLowActualRow s (Q i) (e i) (Z+π*x^2) = axisOneFibreF s (Q i) h M π a U x := by
    unfold axisOneFibreF axisOneFibreStart compactLowActualRow e Z Z₀ axisOneRebasedOffset
    have hz := add_self_polyK (s^2*Q i*X^(a+1))
    linear_combination hz
  have hBase₀ (i : Fin 2) :
      compactLowActualRow s (Q i) (e i) Z = axisOneFibreStart s (Q i) h M π a U := by
    simpa only [zero_pow (by decide : 2≠0),mul_zero,add_zero,axisOneFibreF] using hBase i 0
  have hstat (i : Fin 2) := axisOne_frozen_stats hM hs (hQ i).monic
    (by rw [(hQ i).natDegree_eq]; exact hh) (axisOne_cross_frozen (Q:=Q) hn i)
  have hc (i : Fin 2) : IsMonicOfDegree (C i) (s.natDegree+t+k) := by
    rw [←(hQ i).natDegree_eq]
    exact compact_axis_conductor_degree (a:=a+1) hs (hQ i).monic hp U (by omega) (hstat i).2.2.2.2
  have hC : (fun i => compactLowOdd π s (Q i) (e i) Z) = C := by
    funext i
    change axisD (π*Q i) (compactLowActualRow s (Q i) (e i) Z)=C i
    rw [hBase₀]
    exact (axisOne_fibre_conductor (s:=s) (h:=h) (M:=M) (Q i) hp hi ha hk U).symm
  have hRf : Rf.natDegree ≤ 5*H+2 := compactLowFreeze_degree C hR hRh hfull
  have hfit : Rf.natDegree ≤ m := by omega
  have hcut : (compactLowFreeze (fun i => compactLowOdd π s (Q i) (e i) Z) R).natDegree ≤ m := by
    rw [hC]
    exact hfit
  have hpi₀ (i : Fin 2) : ¬ π ∣ compactLowActualRow s (Q i) (e i) Z :=
    (hBase₀ i).symm ▸ (hstat i).2.2.1
  have hf := compactLow_frozen_pair_product (m:=m+1) hp hi hZ
    (by omega) (by omega) hk₀ (fun _ => s) Q e (fun _ => hs)
    (fun i => (hQ i).monic) (fun i => (hstat i).1) (fun i => (hstat i).2.1)
    hpi₀ (fun i => (hstat i).2.2.2.1) (fun i => (hstat i).2.2.2.2) hR
    (hcut.trans (Nat.le_succ m))
  have hfreeze := hf
  rw [hC] at hfreeze
  obtain ⟨b,hb,hSign⟩ := hfreeze w
  let V (i : Fin 2) := compactLowEven π s (Q i) (e i) Z+(π*s*Q i)*w.val
  let L (i : Fin 2) := (π*s*Q i)*Rf
  let g (x : degreeLT K (m-Rf.natDegree)) : ℝ :=
    ∏ i, ∏ p ∈ irredSuppK (sqfreePartK (C i)),
      (chiMultiPK (C i) {0} p (splitPairK (V i+L i*x.val)):ℝ)
  have hp' (i j) := mem_monicIrredFinsetK.mp (hmark i j).1
  have hpi (i j) := (hp' i j).2.2
  have hdeg (i j) := (hp' i j).2.1
  have hinj (i) : Function.Injective (P i) := by
    intro j j' h
    exact hρ ((hdeg i j).symm.trans ((congrArg natDegree h).trans (hdeg i j')))
  have hsimple (i j) : P i j ∈ irredSuppK (sqfreePartK (C i)) :=
    compact_axis_mark_simple (hp' i j).1 (hpi i j) (hc i).monic
      (hmark i j).2.1 (hmark i j).2.2
  have hpH : H < (P 0 j₀).natDegree := (hdeg 0 j₀).symm ▸ ht
  have hno := compactLowFreeze_target_unit C (hpi 0 j₀) hH hpH hR hRh hfull
  have hL : ¬P 0 j₀ ∣ L 0 := fun hd =>
    ((hpi 0 j₀).prime.dvd_or_dvd hd).elim hunit hno
  have hrows (i) : (C i).natDegree+H ≤ m-Rf.natDegree+∑ j, (P i j).natDegree := by
    simp_rw [(hc i).natDegree_eq,hdeg]
    omega
  have hshort' (i j) : (P i j).natDegree+H ≤ m-Rf.natDegree := by
    rw [hdeg]
    have := hshort j
    omega
  have hw := compact_axis_multi_walsh j₀ C V L P hpi (fun i => (hc i).monic)
    hinj hsimple hiso (hmark 0 j₀).2.1 (hmark 0 j₀).2.2 hL hrows hshort' hpH.le
    (by rw [hdeg]; omega)
  rw [hdeg] at hw
  let u (x : degreeLT K (m-Rf.natDegree)) : ℝ :=
    ∏ i, (muK (axisOneFibreF s (Q i) h M π a U (w.val+Rf*x.val)):ℝ)
  have hEq (x : degreeLT K (m-Rf.natDegree)) : u x = b*g x := by
    have hle : m - Rf.natDegree ≤ m + 1 - Rf.natDegree := by omega
    let y : degreeLT K (m+1-Rf.natDegree) := ⟨x.val,
      Polynomial.mem_degreeLT.mpr
        ((Polynomial.mem_degreeLT.mp x.property).trans_le (by exact_mod_cast hle))⟩
    have hy := hSign y
    change (∏ i, (muK (compactLowActualRow s (Q i) (e i)
      (Z+π*(w.val+Rf*x.val)^2)):ℝ)) = b*g x at hy
    simp only [hBase] at hy
    exact hy
  have hAvg : wAvg u = b*wAvg g := by
    unfold wAvg
    simp only [hEq,← Finset.mul_sum,mul_div_assoc]
  change |wAvg u|^(8^(2*J+1)) ≤ _
  rw [hAvg,abs_mul]
  exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_le_of_le_one_left (abs_nonneg _) hb) _).trans hw

def axisOneGated (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (a : ℕ) (U : MonicDegK K k) (E₀ E₁ x : K[X]) : ℝ :=
  if E₀ ∣ axisOneFibreF s (Q 0) h M π a U x ∧
      E₁ ∣ axisOneFibreF s (Q 1) h M π a U x then
     ∏ i, (muK (axisOneFibreF s (Q i) h M π a U x):ℝ)
  else 0

theorem axisOne_tag_period (s Q h M π : K[X]) (a : ℕ) (U : MonicDegK K k)
    {E R : K[X]} (hE : E ∣ R) (w x : K[X]) :
    E ∣ axisOneFibreF s Q h M π a U (w+R*x) ↔
      E ∣ axisOneFibreF s Q h M π a U w := by
  have hh : axisOneFibreF s Q h M π a U (w+R*x) =
      axisOneFibreF s Q h M π a U w+R*(R*(s^2*Q*π*x^2)) := by
    unfold axisOneFibreF
    rw [CharTwo.add_sq]
    ring
  rw [hh,dvd_add_left (dvd_mul_of_dvd_left hE _)]

/-- Full-box recovery. We do not pay for the number of frozen classes:
a whole class either survives both gates or contributes zero. -/
private theorem axisOne_gated_from_classes {Q : Fin 2 → K[X]} {Rf E₀ E₁ : K[X]}
    (H v J : ℕ) (hRf : Rf.Monic) (hfit : Rf.natDegree ≤ m)
    (h₀ : E₀ ∣ Rf) (h₁ : E₁ ∣ Rf)
    (hclass : ∀ w : degreeLT K Rf.natDegree,
      |wAvg (fun x : degreeLT K (m-Rf.natDegree) =>
        ∏ i, (muK (axisOneFibreF s (Q i) h M π a U (w.val+Rf*x.val)):ℝ))|^(8^(2*J+1)) ≤
      2 / Real.sqrt ((qK K:ℝ)^v) + ((2:ℝ)^(3*(2*J+1))-1)*((qK K:ℝ)^H)⁻¹) :
    |∑ x : degreeLT K m, axisOneGated s Q h M π a U E₀ E₁ x.val| ≤
      (qK K:ℝ)^m * compactAxisGain (qK K) J H v := by
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  rw [mul_comm,← div_le_iff₀ (pow_pos hq m),← abs_of_pos (pow_pos hq m),←abs_div]
  refine Part41f.abs_box_mean_le_of_residue hRf hfit
    (axisOneGated s Q h M π a U E₀ E₁) _ ?_
  intro w
  simp only [axisOneGated,axisOne_tag_period s (Q 0) h M π a U h₀,
    axisOne_tag_period s (Q 1) h M π a U h₁]
  by_cases hg : E₀ ∣ axisOneFibreF s (Q 0) h M π a U w.val ∧
      E₁ ∣ axisOneFibreF s (Q 1) h M π a U w.val
  · simp only [ite_eq_left hg]
    have hc := hclass w
    have hn := (pow_nonneg (abs_nonneg _) _).trans hc
    unfold compactAxisGain
    refine (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) hn (by positivity)).mpr ?_
    rw [Real.rpow_natCast]
    simpa only [wAvg,card_degreeLTK,Nat.cast_pow] using hc
  · simp only [ite_eq_right hg,sum_const_zero,zero_div,abs_zero]
    exact compact_axis_gain_nonneg _ _ _ _

/-- Short tag families are specified before looking at the varying F.
Arbitrary F-dependent subcollections would not be covered by this step. -/
private theorem axisOne_gated_expand (L : K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (a : ℕ) (U : MonicDegK K k) (x : K[X]) :
    axisOneLeaf (compactAxisShortTag L γ) s (Q 0) h M π a U x *
      star (axisOneLeaf (compactAxisShortTag L γ) s (Q 1) h M π a U x) =
      ∑ E₀ ∈ L M, ∑ E₁ ∈ L M, (γ M E₀ * star (γ M E₁)) *
        (axisOneGated s Q h M π a U E₀ E₁ x:ℂ) := by
  unfold axisOneLeaf compactAxisShortTag
  dsimp only
  simp only [sum_filter,star_mul,star_sum]
  conv_lhs => lhs; rw [mul_sum]
  conv_lhs => rhs; rw [sum_mul]
  rw [sum_mul_sum]
  refine sum_congr rfl fun E₀ _ => ?_
  refine sum_congr rfl fun E₁ _ => ?_
  by_cases h₀ : E₀ ∣ axisOneFibreF s (Q 0) h M π a U x <;>
    by_cases h₁ : E₁ ∣ axisOneFibreF s (Q 1) h M π a U x <;>
      simp [axisOneGated,h₀,h₁,Fin.prod_univ_two]
  ring

theorem axisOne_gated_identity (L : K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (a m : ℕ) (U : MonicDegK K k) :
    axisOneJointLeaf (compactAxisShortTag L γ) s (Q 0) (Q 1) h M π a m U =
      ∑ E₀ ∈ L M, ∑ E₁ ∈ L M, (γ M E₀ * star (γ M E₁)) *
        ((∑ x : degreeLT K m, axisOneGated s Q h M π a U E₀ E₁ x.val : ℝ) : ℂ) := by
  unfold axisOneJointLeaf
  simp_rw [axisOne_gated_expand L γ s Q h M π a U]
  rw [sum_comm]
  refine sum_congr rfl fun E₀ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun E₁ _ => ?_
  rw [Complex.ofReal_sum,mul_sum]

private theorem axisOne_gated_norm (L : K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (a m : ℕ) (U : MonicDegK K k) (B : ℝ)
    (hB : ∀ E₀ ∈ L M, ∀ E₁ ∈ L M,
      |∑ x : degreeLT K m, axisOneGated s Q h M π a U E₀ E₁ x.val| ≤ B) :
    ‖axisOneJointLeaf (compactAxisShortTag L γ) s (Q 0) (Q 1) h M π a m U‖ ≤
      (∑ E ∈ L M, ‖γ M E‖)^2 * B := by
  rw [axisOne_gated_identity L γ s Q h M π a m U,sq,sum_mul_sum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun E₀ h₀ => ?_)
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun E₁ h₁ => ?_)
  rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hB E₀ h₀ E₁ h₁) (by positivity)

private theorem axisOne_tag_congr (L : K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) (Q : Fin 2 → K[X]) (a m : ℕ)
    (hTag : ∀ F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F) :
    axisOneJointLeaf tag s (Q 0) (Q 1) h M π a m U =
      axisOneJointLeaf (compactAxisShortTag L γ) s (Q 0) (Q 1) h M π a m U := by
  have he (i : Fin 2) (x : K[X]) :
      axisOneLeaf tag s (Q i) h M π a U x =
        axisOneLeaf (compactAxisShortTag L γ) s (Q i) h M π a U x := by
    by_cases hz : axisOneFibreF s (Q i) h M π a U x = 0
    · simp [axisOneLeaf,hz,muK_zero]
    · simp only [axisOneLeaf,hTag _ hz]
  simp only [axisOneJointLeaf,he]

set_option maxHeartbeats 750000 in
/-- The actual joint signed ray, with the two divisor sums reinstated.
Only the short tag list and coefficients are paid for, not their classes. -/
theorem axisOne_good_ray {Q : Fin 2 → K[X]}
    (j₀ : Fin J) (hρ : Function.Injective ρ) (hM : IsMonicOfDegree M l)
    (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t)
    (hp : IsMonicOfDegree π r) (hi : Irreducible π)
    (ha : r+2*m=a) (hk : r+a=2*k) (hk₀ : 1 ≤ k) (hH : 1 ≤ H)
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+1))
    (hn : axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0)
    (P : Fin 2 → Fin J → K[X])
    (hmark : ∀ i j, P i j ∈ monicIrredFinsetK K (ρ j) ∧
      P i j ∣ axisOnePairC s Q h M π a U i ∧ ¬(P i j)^2 ∣ axisOnePairC s Q h M π a U i)
    (hiso : ¬ P 0 j₀ ∣ axisOnePairC s Q h M π a U 1)
    (hunit : ¬ P 0 j₀ ∣ π*s*Q 0)
    (hfull : ∀ i, (sqfullPartK (axisOnePairC s Q h M π a U i)).natDegree ≤ H)
    (hrow : s.natDegree+t+k+6*H+2 ≤ m+∑ j, ρ j)
    (hshort : ∀ j, ρ j+6*H+2 ≤ m) (hbox : 2*ρ j₀+5*H+2 ≤ m) (ht : H < ρ j₀)
    (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (hTag : ∀ F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F)
    (hL : ∀ E ∈ L M, E.Monic ∧ 2*E.natDegree ≤ H) :
    |axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U| ≤
      ‖axisOneFrozen ρ β s (Q 0) h M π a U‖ * ‖axisOneFrozen ρ β s (Q 1) h M π a U‖ *
        ((∑ E ∈ L M, ‖γ M E‖)^2 * ((qK K:ℝ)^m * compactAxisGain (qK K) J H (ρ j₀))) := by
  unfold axisOneCrossRay
  rw [axisOne_tag_congr L γ Q a m hTag]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_mul,norm_star]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply axisOne_gated_norm
  intro E₀ h₀ E₁ h₁
  let R := lcm E₀ E₁
  have hE₀ := (hL E₀ h₀).1
  have hE₁ := (hL E₁ h₁).1
  have hR : R.Monic := by
    unfold R
    rw [← _root_.normalize_lcm]
    exact monic_normalize (ne_zero_of_dvd_ne_zero (mul_ne_zero hE₀.ne_zero hE₁.ne_zero)
      (lcm_dvd_mul ..))
  have hRh : R.natDegree ≤ H := by
    have hdeg := natDegree_le_of_dvd (lcm_dvd_mul E₀ E₁) (mul_ne_zero hE₀.ne_zero hE₁.ne_zero)
    rw [hE₀.natDegree_mul hE₁] at hdeg
    have h₀' := (hL E₀ h₀).2
    have h₁' := (hL E₁ h₁).2
    unfold R
    omega
  let C := axisOnePairC s Q h M π a U
  have hRf := compactLowFreeze_monic C hR
  have hfit : (compactLowFreeze C R).natDegree ≤ m :=
    (compactLowFreeze_degree C hR hRh hfull).trans (by omega)
  have hd : R ∣ compactLowFreeze C R := dvd_lcm_right ..
  exact axisOne_gated_from_classes H (ρ j₀) J hRf hfit
    ((dvd_lcm_left ..).trans hd) ((dvd_lcm_right ..).trans hd)
    (axisOne_good_frozen j₀ hρ hM hs hQ hp hi ha hk hk₀ hH hh hn P hmark hiso
      hunit hfull hR hRh hrow hshort hbox ht)

/-- Trivial bound on a single exceptional ray, with the same frozen and
tag weights and the same q^m normalization as on the good rays. -/
theorem axisOne_plain_ray (Q : Fin 2 → K[X]) (a m : ℕ) (U : MonicDegK K k)
    (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (hTag : ∀ F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F) :
    |axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U| ≤
      ‖axisOneFrozen ρ β s (Q 0) h M π a U‖ * ‖axisOneFrozen ρ β s (Q 1) h M π a U‖ *
        ((∑ E ∈ L M, ‖γ M E‖)^2 * (qK K:ℝ)^m) := by
  unfold axisOneCrossRay
  rw [axisOne_tag_congr L γ Q a m hTag]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_mul,norm_star]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply axisOne_gated_norm
  intro E₀ _ E₁ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x : degreeLT K m, (1:ℝ) := by
      apply sum_le_sum
      intro x _
      unfold axisOneGated
      split
      · rw [Finset.abs_prod]
        refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
        exact_mod_cast abs_muK_le_one _
      · simp
    _ = _ := by simp [card_degreeLTK]


end
end SuperPolyChar2.Part64
