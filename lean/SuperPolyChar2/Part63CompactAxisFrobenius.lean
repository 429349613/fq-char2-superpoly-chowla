import SuperPolyChar2.Part63CompactAxisCollision
import SuperPolyChar2.Part63CompactAxisOffDiagonal
import SuperPolyChar2.Part63CompactAxisMultiBin
import SuperPolyChar2.Part63LowDiagonalFrozenCubic
import SuperPolyChar2.Part63S85FrozenModulus

/-!
# Long-axis nonzero rows: Frobenius products and actual multi-bin savings

The common short coordinate runs through one x-box, not two. For each row
the signed mask implies coprimality of πQ and F(x), and degree control of
the true intercept. Freeze only the squarefull factors and the two short
tags. The marked estimate removes all J degrees before testing the
residual bin, which is necessary for the long axis.
-/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B Char2Chowla.Part27a3A Char2Chowla.Part27b2A Char2Chowla.Part27b2C
open Part32a Part39a
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {π s h M : K[X]} {J r k m a l t H : ℕ} {ρ : Fin J → ℕ} {β : K[X] → ℂ}
  {tag : K[X] → K[X] → ℂ} {U : MonicDegK K k}

/-- A nonzero cross-ray supplies both full frozen coefficients. -/
theorem compact_axis_cross_frozen {Q : Fin 2 → K[X]}
    (hn : compactAxisCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0) :
    ∀ i, compactAxisFrozen ρ β s (Q i) h M π a U ≠ 0 := by
  intro i hn'
  apply hn
  unfold compactAxisCrossRay
  fin_cases i
  · rw [show compactAxisFrozen ρ β s (Q 0) h M π a U = 0 from hn',zero_mul,zero_mul,
      Complex.zero_re]
  · rw [show compactAxisFrozen ρ β s (Q 1) h M π a U = 0 from hn',star_zero,mul_zero,zero_mul,
      Complex.zero_re]

theorem compact_axis_frozen_stats {Q : K[X]} (hM : IsMonicOfDegree M l)
    (hs : s.Monic) (hQ : Q.Monic)
    (hh : h.degree < ((2*s.natDegree+Q.natDegree+l+a:ℕ):WithBot ℕ))
    (hn : compactAxisFrozen ρ β s Q h M π a U ≠ 0) :
    Squarefree Q ∧ ¬ π ∣ Q ∧ ¬ π ∣ compactAxisFibreStart s Q h M π a U ∧
    IsCoprime (s^2*Q) (compactAxisSignedE s Q h M) ∧
    (compactAxisSignedE s Q h M).degree < ((2*s.natDegree+Q.natDegree+a:ℕ):WithBot ℕ) := by
  unfold compactAxisFrozen at hn
  dsimp only at hn
  split at hn
  · rename_i hu
    have hnd : ¬ π ∣ s^2*Q*compactAxisFibreStart s Q h M π a U*h := by
      intro hd
      rw [ite_eq_left hd,mul_zero,zero_div] at hn
      exact hn rfl
    have hd : ¬ π ∣ s^2*Q := fun ht => hnd
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht _) _)
    have hh' : h.degree < (((s^2*Q).natDegree+l+a:ℕ):WithBot ℕ) := by
      rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow]
      exact hh
    obtain ⟨_,hlift,he⟩ := compact_axis_lift_stats ((hs.pow 2).mul hQ) hM hu.2.1 hh'
    have hc := hu.2.2.of_mul_left_left.add_mul_left_right (compactAxisLift (s^2*Q) h M).1
    rw [add_comm,← hlift] at hc
    rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow] at he
    exact ⟨hu.1,fun ht => hd (dvd_mul_of_dvd_right ht _),
      fun ht => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht _) _),
      hc.of_mul_right_right,he⟩
  · exact False.elim (hn rfl)

theorem compact_axis_fibre_conductor (Q : K[X])
    (hp : IsMonicOfDegree π r) (hi : Irreducible π)
    (ha : r+2*m=a+1) (hk : r+a=2*k+1) (U : MonicDegK K k) :
    longConductor π s Q (compactAxisSignedE s Q h M) U.val =
      axisD (π*Q) (compactAxisFibreStart s Q h M π a U) := by
  rw [← compact_axis_section_spec hp hi.squarefree ha hk U]
  exact longConductor_eq_axisD π s Q _ _

/-- The sign formula holds on every x, including points where μ(F)=0.
The companion πQ is squarefree; π need not be coprime to the whole
moving-target space, because its mask has already been enforced. -/
theorem compact_axis_fibre_sign {Q : K[X]} (hM : IsMonicOfDegree M l)
    (hs : s.Monic) (hQ : Q.Monic)
    (hp : IsMonicOfDegree π r) (hi : Irreducible π)
    (ha : r+2*m=a+1) (hk : r+a=2*k+1)
    (hh : h.degree < ((2*s.natDegree+Q.natDegree+l+a:ℕ):WithBot ℕ))
    (hn : compactAxisFrozen ρ β s Q h M π a U ≠ 0) (x : K[X]) :
    let Y := compactAxisFibreF s Q h M π a U x
    let C := longConductor π s Q (compactAxisSignedE s Q h M) U.val
    let V := axisE (π*Q) (compactAxisFibreStart s Q h M π a U)
    Squarefree (π*Q) ∧ IsCoprime (π*Q) Y ∧
    (π*Q)*Y = (V+π*s*Q*x)^2+X*C^2 ∧
    muK Y = muK (π*Q) * muK ((V+π*s*Q*x)^2+X*C^2) := by
  intro Y C V
  obtain ⟨hsq,hπQ,hπY,hc,_⟩ := compact_axis_frozen_stats hM hs hQ hh hn
  have hsqN := squarefree_mul_of_isCoprime (hi.coprime_iff_not_dvd.mpr hπQ) hi.squarefree hsq
  have hπ : IsCoprime π Y := by
    apply hi.coprime_iff_not_dvd.mpr
    unfold Y compactAxisFibreF
    rw [dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_left π (s^2*Q)) (x^2))]
    exact hπY
  have hQY : IsCoprime Q Y := by
    have hv := hc.add_mul_left_right ((compactAxisSection π a U).val+π*x^2)
    rw [add_comm] at hv
    unfold Y
    rw [← compact_axis_fibre_F]
    exact hv.of_mul_left_right
  have hcop := hπ.mul_left hQY
  have heq : (π*Q)*Y = (V+π*s*Q*x)^2+X*C^2 := by
    have hC : C = axisD (π*Q) (compactAxisFibreStart s Q h M π a U) :=
      compact_axis_fibre_conductor Q hp hi ha hk U
    rw [hC,CharTwo.add_sq]
    unfold Y compactAxisFibreF V
    linear_combination axis_frob_identity (π*Q) (compactAxisFibreStart s Q h M π a U)
  refine ⟨hsqN,hcop,heq,?_⟩
  have hsN : muK (π*Q)^2 = 1 := by
    unfold muK
    rw [ite_eq_left hsqN,← pow_mul,mul_comm,pow_mul]
    norm_num
  rw [←heq,muK_mul_coprime hcop,←mul_assoc,←sq,hsN,one_mul]

omit [Fintype K] [CharP K 2] in
/-- Exactly the S85 frozen modulus, using the two specified short tags.
In particular, h is absent from the list of lcm factors. -/
theorem compact_axis_s85_freeze (C : Fin 2 → K[X]) (E₀ E₁ : K[X]) :
    compactLowFreeze C (lcm E₀ E₁) =
      s85FrozenModulus univ (fun i => sqfullPartK (C i)) E₀ E₁ := by
  unfold compactLowFreeze s85FrozenModulus axisFreezeBase Part41e.freezeMod
  exact (lcm_assoc _ _ _).symm

omit [Fintype K] [CharP K 2] in
private theorem compact_axis_mark_simple {P C : K[X]} (hp : P.Monic) (hir : Irreducible P)
    (hC : C.Monic) (hdiv : P ∣ C) (hS : ¬ P^2 ∣ C) :
    P ∈ irredSuppK (sqfreePartK C) := by
  have h₀ := (dvd_iff_multK_pos hp hir.prime hC.ne_zero).mp hdiv
  have h₁ : ¬ 2 ≤ multK C P := fun hh =>
    hS ((pow_dvd_iff_multK_le hp hir.prime hC.ne_zero 2).mpr hh)
  exact mem_irredSuppK_sqfreePartK.mpr
    ⟨(mem_irredSuppK_iff hC.ne_zero).mpr ⟨hp,hir,hdiv⟩,by omega⟩

def compactAxisPairC (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (U : MonicDegK K k) (i : Fin 2) : K[X] :=
  longConductor π s (Q i) (compactAxisSignedE s (Q i) h M) U.val

set_option maxHeartbeats 1200000 in
/-- The joint x-mean on each short-tag class, for the actual two long-axis
rows. H controls both squarefull pieces. Each selected marker is a
separate bin. No marking prime is required to avoid h. -/
theorem compact_axis_good_frozen {Q : Fin 2 → K[X]} {R : K[X]}
    (j₀ : Fin J) (hρ : Function.Injective ρ) (hM : IsMonicOfDegree M l)
    (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t)
    (hp : IsMonicOfDegree π r) (hi : Irreducible π)
    (ha : r+2*m=a+1) (hk : r+a=2*k+1) (hk₀ : 1 ≤ k) (hH : 1 ≤ H)
    (hh : h.degree < ((2*s.natDegree+t+l+a:ℕ):WithBot ℕ))
    (hn : compactAxisCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0)
    (P : Fin 2 → Fin J → K[X])
    (hmark : ∀ i j, P i j ∈ monicIrredFinsetK K (ρ j) ∧
      P i j ∣ compactAxisPairC s Q h M π U i ∧ ¬(P i j)^2 ∣ compactAxisPairC s Q h M π U i)
    (hiso : ¬ P 0 j₀ ∣ compactAxisPairC s Q h M π U 1)
    (hunit : ¬ P 0 j₀ ∣ π*s*Q 0)
    (hfull : ∀ i, (sqfullPartK (compactAxisPairC s Q h M π U i)).natDegree ≤ H)
    (hR : R.Monic) (hRh : R.natDegree ≤ H)
    (hrow : s.natDegree+t+k+6*H+2 ≤ m+∑ j, ρ j)
    (hshort : ∀ j, ρ j+6*H+2 ≤ m) (hbox : 2*ρ j₀+5*H+2 ≤ m) (ht : H < ρ j₀) :
    let Rf := compactLowFreeze (compactAxisPairC s Q h M π U) R
    ∀ w : degreeLT K Rf.natDegree,
    |wAvg (fun x : degreeLT K (m-Rf.natDegree) =>
        ∏ i, (muK (compactAxisFibreF s (Q i) h M π a U (w.val+Rf*x.val)):ℝ))|^(8^(2*J+1)) ≤
      2 / Real.sqrt ((qK K:ℝ)^(ρ j₀)) + ((2:ℝ)^(3*(2*J+1))-1)*((qK K:ℝ)^H)⁻¹ := by
  intro Rf w
  let C := compactAxisPairC s Q h M π U
  let Z := (compactAxisSection π a U).val
  let e := fun i => compactAxisSignedE s (Q i) h M
  have hZ : IsMonicOfDegree Z a :=
    ⟨(compactAxisSection π a U).property.2,(compactAxisSection π a U).property.1⟩
  have hstat (i : Fin 2) := compact_axis_frozen_stats hM hs (hQ i).monic
    (by rw [(hQ i).natDegree_eq]; exact hh) (compact_axis_cross_frozen (Q:=Q) hn i)
  have hc (i : Fin 2) : IsMonicOfDegree (C i) (s.natDegree+t+k) := by
    rw [←(hQ i).natDegree_eq]
    exact compact_axis_conductor_degree hs (hQ i).monic hp U hk (hstat i).2.2.2.2
  have hC : (fun i => compactLowOdd π s (Q i) (e i) Z) = C := by
    funext i
    exact (compact_axis_fibre_conductor (s:=s) (h:=h) (M:=M) (Q i) hp hi ha hk U).symm
  have hRf : Rf.natDegree ≤ 5*H+2 := compactLowFreeze_degree C hR hRh hfull
  have hfit : Rf.natDegree ≤ m := by omega
  have hcut : (compactLowFreeze (fun i => compactLowOdd π s (Q i) (e i) Z) R).natDegree ≤ m := by
    rw [hC]
    exact hfit
  have hfreeze := compactLow_frozen_pair_product hp hi hZ ha hk hk₀ (fun _ => s) Q e (fun _ => hs)
    (fun i => (hQ i).monic) (fun i => (hstat i).1) (fun i => (hstat i).2.1)
    (fun i => (hstat i).2.2.1) (fun i => (hstat i).2.2.2.1)
    (fun i => (hstat i).2.2.2.2) hR hcut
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
    ∏ i, (muK (compactAxisFibreF s (Q i) h M π a U (w.val+Rf*x.val)):ℝ)
  have hEq (x : degreeLT K (m-Rf.natDegree)) : u x = b*g x := by
    unfold u
    simp only [← compact_axis_fibre_F]
    exact hSign x
  have hAvg : wAvg u = b*wAvg g := by
    unfold wAvg
    simp only [hEq,← Finset.mul_sum,mul_div_assoc]
  change |wAvg u|^(8^(2*J+1)) ≤ _
  rw [hAvg,abs_mul]
  exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_le_of_le_one_left (abs_nonneg _) hb) _).trans hw

/-- Explicit gain for one good two-row short box. -/
def compactAxisGain (q J H v : ℕ) : ℝ :=
  (2 / Real.sqrt ((q:ℝ)^v) + ((2:ℝ)^(3*(2*J+1))-1)*((q:ℝ)^H)⁻¹) ^
    (((8^(2*J+1) : ℕ) : ℝ)⁻¹)

theorem compact_axis_gain_nonneg (q J H v : ℕ) : 0 ≤ compactAxisGain q J H v := by
  have ht : 0 ≤ (2:ℝ)^(3*(2*J+1))-1 :=
    sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  unfold compactAxisGain
  positivity

/-- The actual short divisor gate, evaluated simultaneously on the two
rows. The two rows need not give independent classes. -/
def compactAxisGated (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (a : ℕ) (U : MonicDegK K k) (E₀ E₁ x : K[X]) : ℝ :=
  if E₀ ∣ compactAxisFibreF s (Q 0) h M π a U x ∧
      E₁ ∣ compactAxisFibreF s (Q 1) h M π a U x then
     ∏ i, (muK (compactAxisFibreF s (Q i) h M π a U x):ℝ)
  else 0

theorem compact_axis_tag_period (s Q h M π : K[X]) (a : ℕ) (U : MonicDegK K k)
    {E R : K[X]} (hE : E ∣ R) (w x : K[X]) :
    E ∣ compactAxisFibreF s Q h M π a U (w+R*x) ↔
      E ∣ compactAxisFibreF s Q h M π a U w := by
  have hh : compactAxisFibreF s Q h M π a U (w+R*x) =
      compactAxisFibreF s Q h M π a U w+R*(R*(s^2*Q*π*x^2)) := by
    unfold compactAxisFibreF
    rw [CharTwo.add_sq]
    ring
  rw [hh,dvd_add_left (dvd_mul_of_dvd_left hE _)]

/-- Full-box recovery. We do not pay for the number of frozen classes:
a whole class either survives both gates or contributes zero. -/
private theorem compact_axis_gated_from_classes {Q : Fin 2 → K[X]} {Rf E₀ E₁ : K[X]}
    (H v J : ℕ) (hRf : Rf.Monic) (hfit : Rf.natDegree ≤ m)
    (h₀ : E₀ ∣ Rf) (h₁ : E₁ ∣ Rf)
    (hclass : ∀ w : degreeLT K Rf.natDegree,
      |wAvg (fun x : degreeLT K (m-Rf.natDegree) =>
        ∏ i, (muK (compactAxisFibreF s (Q i) h M π a U (w.val+Rf*x.val)):ℝ))|^(8^(2*J+1)) ≤
      2 / Real.sqrt ((qK K:ℝ)^v) + ((2:ℝ)^(3*(2*J+1))-1)*((qK K:ℝ)^H)⁻¹) :
    |∑ x : degreeLT K m, compactAxisGated s Q h M π a U E₀ E₁ x.val| ≤
      (qK K:ℝ)^m * compactAxisGain (qK K) J H v := by
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  rw [mul_comm,← div_le_iff₀ (pow_pos hq m),← abs_of_pos (pow_pos hq m),←abs_div]
  refine Part41f.abs_box_mean_le_of_residue hRf hfit
    (compactAxisGated s Q h M π a U E₀ E₁) _ ?_
  intro w
  simp only [compactAxisGated,compact_axis_tag_period s (Q 0) h M π a U h₀,
    compact_axis_tag_period s (Q 1) h M π a U h₁]
  by_cases hg : E₀ ∣ compactAxisFibreF s (Q 0) h M π a U w.val ∧
      E₁ ∣ compactAxisFibreF s (Q 1) h M π a U w.val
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
def compactAxisShortTag (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (M F : K[X]) : ℂ :=
  ∑ E ∈ (L M).filter (fun E => E ∣ F), γ M E

set_option maxHeartbeats 600000 in
private theorem compact_axis_gated_expand (L : K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (a : ℕ) (U : MonicDegK K k) (x : K[X]) :
    compactAxisLeaf (compactAxisShortTag L γ) s (Q 0) h M π a U x *
      star (compactAxisLeaf (compactAxisShortTag L γ) s (Q 1) h M π a U x) =
      ∑ E₀ ∈ L M, ∑ E₁ ∈ L M, (γ M E₀ * star (γ M E₁)) *
        (compactAxisGated s Q h M π a U E₀ E₁ x:ℂ) := by
  unfold compactAxisLeaf compactAxisShortTag
  dsimp only
  simp only [sum_filter,star_mul,star_sum]
  conv_lhs => lhs; rw [mul_sum]
  conv_lhs => rhs; rw [sum_mul]
  rw [sum_mul_sum]
  refine sum_congr rfl fun E₀ _ => ?_
  refine sum_congr rfl fun E₁ _ => ?_
  by_cases h₀ : E₀ ∣ compactAxisFibreF s (Q 0) h M π a U x <;>
    by_cases h₁ : E₁ ∣ compactAxisFibreF s (Q 1) h M π a U x <;>
      simp [compactAxisGated,h₀,h₁,Fin.prod_univ_two]
  ring

theorem compact_axis_gated_identity (L : K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (a m : ℕ) (U : MonicDegK K k) :
    compactAxisJointLeaf (compactAxisShortTag L γ) s (Q 0) (Q 1) h M π a m U =
      ∑ E₀ ∈ L M, ∑ E₁ ∈ L M, (γ M E₀ * star (γ M E₁)) *
        ((∑ x : degreeLT K m, compactAxisGated s Q h M π a U E₀ E₁ x.val : ℝ) : ℂ) := by
  unfold compactAxisJointLeaf
  simp_rw [compact_axis_gated_expand L γ s Q h M π a U]
  rw [sum_comm]
  refine sum_congr rfl fun E₀ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun E₁ _ => ?_
  rw [Complex.ofReal_sum,mul_sum]

private theorem compact_axis_gated_norm (L : K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) (s : K[X]) (Q : Fin 2 → K[X]) (h M π : K[X])
    (a m : ℕ) (U : MonicDegK K k) (B : ℝ)
    (hB : ∀ E₀ ∈ L M, ∀ E₁ ∈ L M,
      |∑ x : degreeLT K m, compactAxisGated s Q h M π a U E₀ E₁ x.val| ≤ B) :
    ‖compactAxisJointLeaf (compactAxisShortTag L γ) s (Q 0) (Q 1) h M π a m U‖ ≤
      (∑ E ∈ L M, ‖γ M E‖)^2 * B := by
  rw [compact_axis_gated_identity L γ s Q h M π a m U,sq,sum_mul_sum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun E₀ h₀ => ?_)
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun E₁ h₁ => ?_)
  rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hB E₀ h₀ E₁ h₁) (by positivity)

private theorem compact_axis_tag_congr (L : K[X] → Finset K[X])
    (γ : K[X] → K[X] → ℂ) (Q : Fin 2 → K[X]) (a m : ℕ)
    (hTag : ∀ F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F) :
    compactAxisJointLeaf tag s (Q 0) (Q 1) h M π a m U =
      compactAxisJointLeaf (compactAxisShortTag L γ) s (Q 0) (Q 1) h M π a m U := by
  have he (i : Fin 2) (x : K[X]) :
      compactAxisLeaf tag s (Q i) h M π a U x =
        compactAxisLeaf (compactAxisShortTag L γ) s (Q i) h M π a U x := by
    by_cases hz : compactAxisFibreF s (Q i) h M π a U x = 0
    · simp [compactAxisLeaf,hz,muK_zero]
    · simp only [compactAxisLeaf,hTag _ hz]
  simp only [compactAxisJointLeaf,he]

set_option maxHeartbeats 750000 in
/-- The actual joint signed ray, with the two divisor sums reinstated.
Only the short tag list and coefficients are paid for, not their classes. -/
theorem compact_axis_good_ray {Q : Fin 2 → K[X]}
    (j₀ : Fin J) (hρ : Function.Injective ρ) (hM : IsMonicOfDegree M l)
    (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t)
    (hp : IsMonicOfDegree π r) (hi : Irreducible π)
    (ha : r+2*m=a+1) (hk : r+a=2*k+1) (hk₀ : 1 ≤ k) (hH : 1 ≤ H)
    (hh : h.degree < ((2*s.natDegree+t+l+a:ℕ):WithBot ℕ))
    (hn : compactAxisCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0)
    (P : Fin 2 → Fin J → K[X])
    (hmark : ∀ i j, P i j ∈ monicIrredFinsetK K (ρ j) ∧
      P i j ∣ compactAxisPairC s Q h M π U i ∧ ¬(P i j)^2 ∣ compactAxisPairC s Q h M π U i)
    (hiso : ¬ P 0 j₀ ∣ compactAxisPairC s Q h M π U 1)
    (hunit : ¬ P 0 j₀ ∣ π*s*Q 0)
    (hfull : ∀ i, (sqfullPartK (compactAxisPairC s Q h M π U i)).natDegree ≤ H)
    (hrow : s.natDegree+t+k+6*H+2 ≤ m+∑ j, ρ j)
    (hshort : ∀ j, ρ j+6*H+2 ≤ m) (hbox : 2*ρ j₀+5*H+2 ≤ m) (ht : H < ρ j₀)
    (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (hTag : ∀ F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F)
    (hL : ∀ E ∈ L M, E.Monic ∧ 2*E.natDegree ≤ H) :
    |compactAxisCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U| ≤
      ‖compactAxisFrozen ρ β s (Q 0) h M π a U‖ * ‖compactAxisFrozen ρ β s (Q 1) h M π a U‖ *
        ((∑ E ∈ L M, ‖γ M E‖)^2 * ((qK K:ℝ)^m * compactAxisGain (qK K) J H (ρ j₀))) := by
  unfold compactAxisCrossRay
  rw [compact_axis_tag_congr L γ Q a m hTag]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_mul,norm_star]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply compact_axis_gated_norm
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
  let C := compactAxisPairC s Q h M π U
  have hRf := compactLowFreeze_monic C hR
  have hfit : (compactLowFreeze C R).natDegree ≤ m :=
    (compactLowFreeze_degree C hR hRh hfull).trans (by omega)
  have hd : R ∣ compactLowFreeze C R := dvd_lcm_right ..
  exact compact_axis_gated_from_classes H (ρ j₀) J hRf hfit
    ((dvd_lcm_left ..).trans hd) ((dvd_lcm_right ..).trans hd)
    (compact_axis_good_frozen j₀ hρ hM hs hQ hp hi ha hk hk₀ hH hh hn P hmark hiso
      hunit hfull hR hRh hrow hshort hbox ht)

/-- Trivial bound on a single exceptional ray, with the same frozen and
tag weights and the same q^m normalization as on the good rays. -/
theorem compact_axis_plain_ray (Q : Fin 2 → K[X]) (a m : ℕ) (U : MonicDegK K k)
    (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (hTag : ∀ F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F) :
    |compactAxisCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U| ≤
      ‖compactAxisFrozen ρ β s (Q 0) h M π a U‖ * ‖compactAxisFrozen ρ β s (Q 1) h M π a U‖ *
        ((∑ E ∈ L M, ‖γ M E‖)^2 * (qK K:ℝ)^m) := by
  unfold compactAxisCrossRay
  rw [compact_axis_tag_congr L γ Q a m hTag]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_mul,norm_star]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply compact_axis_gated_norm
  intro E₀ _ E₁ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x : degreeLT K m, (1:ℝ) := by
      apply sum_le_sum
      intro x _
      unfold compactAxisGated
      split
      · rw [Finset.abs_prod]
        refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
        exact_mod_cast abs_muK_le_one _
      · simp
    _ = _ := by simp [card_degreeLTK]

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.compact_axis_cross_frozen
#print axioms SuperPolyChar2.Part63.compact_axis_frozen_stats
#print axioms SuperPolyChar2.Part63.compact_axis_fibre_conductor
#print axioms SuperPolyChar2.Part63.compact_axis_fibre_sign
#print axioms SuperPolyChar2.Part63.compact_axis_s85_freeze
#print axioms SuperPolyChar2.Part63.compact_axis_mark_simple
#print axioms SuperPolyChar2.Part63.compact_axis_good_frozen
#print axioms SuperPolyChar2.Part63.compact_axis_gain_nonneg
#print axioms SuperPolyChar2.Part63.compact_axis_tag_period
#print axioms SuperPolyChar2.Part63.compact_axis_gated_from_classes
#print axioms SuperPolyChar2.Part63.compact_axis_gated_expand
#print axioms SuperPolyChar2.Part63.compact_axis_gated_identity
#print axioms SuperPolyChar2.Part63.compact_axis_gated_norm
#print axioms SuperPolyChar2.Part63.compact_axis_tag_congr
#print axioms SuperPolyChar2.Part63.compact_axis_good_ray
#print axioms SuperPolyChar2.Part63.compact_axis_plain_ray
