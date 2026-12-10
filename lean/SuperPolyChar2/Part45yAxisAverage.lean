import SuperPolyChar2.Part45sWitnessReplacement

/-! # Averaging the centred witness over the axes

Expand the square of the axis average before estimating its terms. The
off-diagonal input is already centred at the deterministic density squared,
so this step needs no separate first-moment estimate. The diagonal occurs
with probability the reciprocal of the number of axes.
-/
namespace SuperPolyChar2.Part45y

open Finset Part39a Part39s Part42l
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]

private theorem swap_mean (f : X → Y → ℝ) :
    wAvg (fun x => wAvg (f x)) = wAvg (fun y => wAvg (fun x => f x y)) := by
  simp only [wAvg,←sum_div,div_div]
  rw [sum_comm,mul_comm (Fintype.card Y : ℝ)]

private theorem average_const [Nonempty X] (c : ℝ) : wAvg (fun _ : X => c)=c := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [wAvg,nsmul_eq_mul,hn]

private theorem average_square (f : I → ℝ) :
    (wAvg f)^2 = wAvg (fun i => wAvg (fun j => f i*f j)) := by
  simp only [wAvg,←mul_sum,←sum_div,←sum_mul]
  ring

/-- A diagonal bound and an upper bound for distinct-axis products control
the squared axis average, without conditions on the signs or means. -/
theorem mean_axis_square [Nonempty I] (R : I → X → ℝ) {V E : ℝ} (hE : 0≤E)
    (diag : ∀ i, wAvg (fun x => (R i x)^2) ≤ V)
    (mix : ∀ i j, i≠j → wAvg (fun x => R i x*R j x) ≤ E) :
    wAvg (fun x => (wAvg (fun i => R i x))^2) ≤ V/(Fintype.card I : ℝ)+E := by
  classical
  have he (x : X) : (wAvg (fun i => R i x))^2 =
      wAvg (fun ij : I×I => R ij.1 x * R ij.2 x) :=
    (average_square _).trans (avg_product _).symm
  simp_rw [he]
  rw [swap_mean,avg_product (fun i j => wAvg (fun x => R i x * R j x))]
  have hb (i j : I) : wAvg (fun x => R i x * R j x) ≤ (if i=j then V else 0)+E := by
    by_cases e : i=j
    · subst j;simpa only [ite_true,←sq] using (diag i).trans (le_add_of_nonneg_right hE)
    · simpa [e] using mix i j e
  have hr (i : I) : wAvg (fun j => wAvg (fun x => R i x*R j x)) ≤ V/Fintype.card I+E := by
    apply (Part41a.mean_mono (hb i)).trans_eq
    have hn : (Fintype.card I : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    simp [wAvg,sum_add_distrib,nsmul_eq_mul,add_div,hn]
  exact (Part41a.mean_mono hr).trans_eq (average_const _)

def pairError (Z : I → X → Y → ℝ) (p : ℝ) (i : I) (x : X) (b c : Y) :=
  Z i x b * Z i x c - p^2

/-- The arithmetic mixed input keeps the slope order `b,c` outside the
monic average. Only the diagonal cost is divided by the number of axes. -/
theorem pair_discrepancy [Nonempty I] (Z : I → X → Y → ℝ) (p : ℝ) {V E : ℝ} (hE : 0≤E)
    (diag : ∀ i, wAvg (fun b => wAvg (fun c => wAvg (fun x => (pairError Z p i x b c)^2))) ≤ V)
    (mix : ∀ i j, i≠j → wAvg (fun b => wAvg (fun c => wAvg (fun x =>
      pairError Z p i x b c * pairError Z p j x b c))) ≤ E) :
    wAvg (fun bc : Y×Y => wAvg (fun x => (wAvg (fun i => Z i x bc.1 * Z i x bc.2)-p^2)^2)) ≤
      V/(Fintype.card I:ℝ)+E := by
  let R (i : I) (s : (Y×Y)×X) := pairError Z p i s.2 s.1.1 s.1.2
  have hd (i : I) : wAvg (fun s => (R i s)^2) ≤ V := by
    rw [avg_product (fun bc x => (R i (bc,x))^2),
      avg_product (fun b c => wAvg (fun x => (pairError Z p i x b c)^2))]
    exact diag i
  have hm (i j : I) (ij : i≠j) : wAvg (fun s => R i s * R j s) ≤ E := by
    rw [avg_product (fun bc x => R i (bc,x) * R j (bc,x)),
      avg_product (fun b c => wAvg (fun x => pairError Z p i x b c * pairError Z p j x b c))]
    exact mix i j ij
  have h := mean_axis_square R hE hd hm
  rw [avg_product (fun bc x => (wAvg (fun i => R i (bc,x)))^2)] at h
  have he (bc : Y×Y) (x : X) : wAvg (fun i => R i (bc,x)) =
      wAvg (fun i => Z i x bc.1*Z i x bc.2)-p^2 := by
    have hn : (Fintype.card I : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    simp [R,pairError,wAvg,sum_sub_distrib,nsmul_eq_mul,sub_div,hn]
  simpa only [he] using h

private theorem mean_abs (f : X → ℝ) : |wAvg f| ≤ wAvg (fun x => |f x|) := by
  simp only [wAvg,abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card X) : (0:ℝ)≤_)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

/-- Signed diagonal and off-diagonal slope-pair estimates give a bound for
every pair of complex weights of modulus at most one. The replacement
uses only the centred mixed upper bound and the signed local average. -/
theorem complex_axis_replacement [Nonempty X] [Nonempty Y] [Nonempty I]
    (Z : I → X → Y → ℝ) (K : X → Y → ℝ) (hK : ∀ x b, |K x b|≤1)
    (α : X→ℂ) (β : Y→ℂ) (hα : ∀ x, ‖α x‖≤1) (hβ : ∀ b, ‖β b‖≤1)
    {p V E G : ℝ} (hp : 0<p) (hE : 0≤E)
    (diag : ∀ i, wAvg (fun b => wAvg (fun c => wAvg (fun x => (pairError Z p i x b c)^2))) ≤ V)
    (mix : ∀ i j, i≠j → wAvg (fun b => wAvg (fun c => wAvg (fun x =>
      pairError Z p i x b c * pairError Z p j x b c))) ≤ E)
    (signed : wAvg (fun i => wAvg (fun bc : Y×Y => |wAvg (fun x =>
      (Z i x bc.1 * Z i x bc.2)*(K x bc.1*K x bc.2))|)) ≤ G) :
    ‖complexAvg (fun x => α x * complexAvg (fun b => β b*(K x b:ℂ)))‖^2 ≤
      (G+Real.sqrt (V/(Fintype.card I:ℝ)+E))/p^2 := by
  let W (x : X) (bc : Y×Y) := wAvg (fun i => Z i x bc.1 * Z i x bc.2)
  let T (x : X) (bc : Y×Y) := K x bc.1*K x bc.2
  have bound (x bc) : |T x bc|≤1 := by
    change |K x bc.1*K x bc.2|≤1
    rw [abs_mul]
    exact (mul_le_mul (hK ..) (hK ..) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have rearrange (bc : Y×Y) : wAvg (fun x => W x bc*T x bc) =
      wAvg (fun i => wAvg (fun x => (Z i x bc.1*Z i x bc.2)*T x bc)) := by
    rw [swap_mean (fun i x => (Z i x bc.1*Z i x bc.2)*T x bc)]
    congr 1;funext x
    simp only [W,wAvg,←Finset.sum_mul]
    ring
  have localBound : wAvg (fun bc => |wAvg (fun x => W x bc*T x bc)|) ≤ G := by
    simp_rw [rearrange]
    apply (Part41a.mean_mono (fun bc : Y×Y => mean_abs (fun i => wAvg (fun x =>
      (Z i x bc.1*Z i x bc.2)*T x bc)))).trans
    rw [swap_mean (fun bc : Y×Y => fun i => |wAvg (fun x =>
      (Z i x bc.1*Z i x bc.2)*T x bc)|)]
    exact signed
  have h := bilinear_le_mean_gram K α β hα hβ
  rw [←avg_product (fun b c => |wAvg (fun x => K x b*K x c)|)] at h
  apply h.trans ((averaged_witness T W bound (sq_pos_of_pos hp)).trans ?_)
  exact div_le_div_of_nonneg_right
    (add_le_add localBound (Real.sqrt_le_sqrt (pair_discrepancy Z p hE diag mix))) (sq_nonneg p)

omit [Fintype I] in
/-- Nonnegative counts at most two and a density at most one give a
uniform diagonal cost of sixteen, even for a padded column. -/
theorem pair_diagonal_sixteen [Nonempty X] [Nonempty Y] (Z : I → X → Y → ℝ)
    (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (hz : ∀ i x b, 0≤Z i x b ∧ Z i x b≤2) (i : I) :
    wAvg (fun b => wAvg (fun c => wAvg (fun x => (pairError Z p i x b c)^2))) ≤ 16 := by
  have row (b c : Y) (x : X) : (pairError Z p i x b c)^2≤16 := by
    have hlo := mul_nonneg (hz i x b).1 (hz i x c).1
    have hhi := mul_le_mul (hz i x b).2 (hz i x c).2 (hz i x c).1 (by norm_num : (0:ℝ)≤2)
    have lo : -4 ≤ pairError Z p i x b c := by
      dsimp only [pairError]; nlinarith only [hlo, sq_nonneg p, mul_nonneg hp (sub_nonneg.mpr hp1),hp1]
    have hi : pairError Z p i x b c ≤ 4 := by dsimp only [pairError];nlinarith only [hhi,sq_nonneg p]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]
  have inner (b c) := (Part41a.mean_mono (row b c)).trans_eq (average_const _)
  have outer (b : Y) := (Part41a.mean_mono (inner b)).trans_eq (average_const _)
  exact (Part41a.mean_mono outer).trans_eq (average_const _)

open Polynomial Char2Chowla.Part27a1 Part32a Part45s Part44v
variable {F : Type*} [Field F] [Fintype F] [CharP F 2]
attribute [local instance] fintypeMonicDegK

/-- The squarefree and shift-coprime mask depends only on the slope, never on
the prime axis. All monic cores are kept in the normalized average. -/
noncomputable def blockKernel (f : F[X]→ℤ) (h s a Q : F[X]) : ℝ :=
  if Squarefree Q ∧ IsCoprime Q h then (f (a*(s^2*Q)+h) : ℝ) else 0

noncomputable def blockWitness (t : ℕ) (π h s a Q : F[X]) : ℝ :=
  paddedWitness t π h s (axisD π a) Q

private theorem prime_count_pos {r : ℕ} (hr : 0<r) : 0 < Iq F r := by
  have lo := Iq_lower_bound (K:=F) hr
  by_contra! h
  rw [show Iq F r=0 by omega,mul_zero,mul_zero] at lo
  exact (not_le_of_gt (pow_pos (Fintype.card_pos (α:=F)) r)) lo

theorem scheduled_block_replacement {A B n g r t d L : ℕ}
    (S : ReplacementSchedule A B n g r t d) (hr : 0<r) (hL : 0<L)
    {s h : F[X]} (hs : s≠0) (ds : s.natDegree+L≤B) (dh : h.natDegree≤A+B+1)
    (size : t*qK F^L ≤ qK F^t)
    (f : F[X]→ℤ) (hf : ∀ z, |f z|≤1)
    (α : MonicDegK F A→ℂ) (β : MonicDegK F L→ℂ)
    (hα : ∀ a, ‖α a‖≤1) (hβ : ∀ b, ‖β b‖≤1) {G : ℝ}
    (signed : wAvg (fun π : ↥(monicIrredFinsetK F r) => wAvg
      (fun bc : MonicDegK F L × MonicDegK F L => |wAvg (fun a : MonicDegK F A =>
        (blockWitness t π.1 h s a.1 bc.1.1 * blockWitness t π.1 h s a.1 bc.2.1) *
        (blockKernel f h s a.1 bc.1.1 * blockKernel f h s a.1 bc.2.1))|)) ≤ G) :
    ‖complexAvg (fun a : MonicDegK F A => α a * complexAvg (fun b : MonicDegK F L =>
      β b*(blockKernel f h s a.1 b.1:ℂ)))‖^2 ≤
      (G+Real.sqrt (16/(Iq F r:ℝ) + mixedBudget F t r d (qK F^L)*(primeDensity F t)^4)) /
        (primeDensity F t)^2 := by
  classical
  let _ : Nonempty (MonicDegK F A) := ⟨⟨X^A, monic_X_pow _,natDegree_X_pow _⟩⟩
  let _ : Nonempty (MonicDegK F L) := ⟨⟨X^L, monic_X_pow _,natDegree_X_pow _⟩⟩
  have hcard : Fintype.card ↥(monicIrredFinsetK F r)=Iq F r := by rw [Fintype.card_coe,Iq]
  have _ : Nonempty ↥(monicIrredFinsetK F r) := Fintype.card_pos_iff.mp (hcard ▸ prime_count_pos hr)
  let Z (π : ↥(monicIrredFinsetK F r)) (a : MonicDegK F A) (Q : MonicDegK F L) :=
    blockWitness t π.1 h s a.1 Q.1
  let K (a : MonicDegK F A) (Q : MonicDegK F L) := blockKernel f h s a.1 Q.1
  let p := primeDensity F t
  let E := mixedBudget F t r d (qK F^L)*p^4
  have kt : 0<t := by have := S.marker; have := S.gap;omega
  have pp : 0<p := div_pos (by exact_mod_cast prime_count_pos (F:=F) kt)
    (pow_pos (qK_cast_pos (K:=F)) _)
  have p1 : p ≤ 1 := by
    have ub := Iq_upper_bound (K:=F) kt
    have hn : Iq F t ≤ t * Iq F t := Nat.le_mul_of_pos_left _ kt
    apply (div_le_iff₀ (pow_pos (qK_cast_pos (K:=F)) _)).mpr
    rw [one_mul];exact_mod_cast hn.trans ub
  have H : ReplacementSlopes B t (fun i : MonicDegK F L => i.1) s :=
    ⟨Subtype.val_injective,hs,fun i => i.2.1,fun i => by simpa only [i.2.2] using hL,
      fun i => by rw [natDegree_mul hs i.2.1.ne_zero,i.2.2];exact ds,
      by rwa [card_monicDegK]⟩
  have bound (a : MonicDegK F A) (i : MonicDegK F L) : |K a i|≤1 := by
    dsimp [K,blockKernel]
    split_ifs
    · exact_mod_cast hf _
    · norm_num
  have he : 0≤E := by dsimp [E,mixedBudget];positivity
  have result := complex_axis_replacement Z K bound α β hα hβ pp he
    (pair_diagonal_sixteen Z p pp.le p1 (fun π a i => scheduled_axis_bounds S H π.2 dh a i))
    (fun π τ hne => by
      have mixed := scheduled_axis_mixed S H π.2 τ.2 (fun h => hne (Subtype.ext h)) dh
      rw [card_monicDegK] at mixed
      exact mixed) signed
  rw [hcard] at result
  exact result

end SuperPolyChar2.Part45y
