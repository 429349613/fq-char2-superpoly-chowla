import SuperPolyChar2.Part64AxisTwoBlocks

/-! Actual normalized Cauchy, including the exact class-size diagonal. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part46f SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {J d e a r : ℕ}
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 1500000

def axisTwoSignedW (ρ : Fin J → ℕ) (S : Finset ℕ) (d e a r : ℕ)
    (α β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H : K[X]) : ℂ :=
  (∑ b∈S, ∑ s : MonicDegK K b, ∑ D : MonicDegK K d,
    ∑ Z : degreeLT K a, ∑ Q : MonicDegK K (e-2*b),
      axisTwoSignedRow ρ r α β tag s.val Q.val H D.val a Z.val)/(qK K:ℂ)^(e+d+a)

def axisTwoBlockedOuter (α : K[X]→ℂ) (H : K[X]) (i : AxisTwoBlockIndex K d a) : ℂ :=
  axisTwoBlockOuter α i.2.1.val H i.2.2.1.val i.2.2.2.2.1.val i.2.2.2.2.2.1 a
    i.2.2.2.1.val

def axisTwoBlockedInner (ρ : Fin J → ℕ) (e : ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (H : K[X]) (i : AxisTwoBlockIndex K d a) : ℂ :=
  let s := i.2.1.val
  let D := i.2.2.1
  let Z := i.2.2.2.1
  let u := i.2.2.2.2.1
  let c := i.2.2.2.2.2.1
  let π := i.2.2.2.2.2.2
  (∑ Q∈axisTwoClass D u c (e-2*i.1),axisTwoSignedQ ρ β tag s Q.val H D.val a Z.val π) /
    (qK K:ℂ)^(e-2*i.1-d-1)

omit [CharP K 2] in
private theorem axisTwo_scale (K : Type*) [Field K] [Fintype K]
    (x y : ℂ) (e d a r b : ℕ) :
    x*y/(Iq K r:ℂ)/(qK K:ℂ)^(e+d+a) =
      (axisTwoBlockWeight K e d a r b:ℂ)*x*(y/(qK K:ℂ)^(e-2*b-d-1)) := by
  have hq : (qK K:ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=K)).ne'
  have hqp := pow_ne_zero (e-2*b-d-1) hq
  unfold axisTwoBlockWeight
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_natCast]
  simp only [div_eq_mul_inv,mul_inv]
  apply Eq.trans _ (show (qK K:ℂ)^(e-2*b-d-1)*((qK K:ℂ)^(e-2*b-d-1))⁻¹*
      (x*y*(Iq K r:ℂ)⁻¹*((qK K:ℂ)^(e+d+a))⁻¹) = _ by ring)
  rw [mul_inv_cancel₀ hqp,one_mul]

theorem axisTwo_block_identity (ρ : Fin J → ℕ) (S : Finset ℕ) (d e a r : ℕ)
    (α β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H : K[X]) :
    axisTwoSignedW ρ S d e a r α β tag H =
      ∑ i∈axisTwoBlocks K S d a r,
        (axisTwoBlockWeight K e d a r i.1:ℂ)*axisTwoBlockedOuter α H i*
          axisTwoBlockedInner ρ e β tag H i := by
  rw [axisTwoSignedW,axisTwoBlocks,sum_sigma,sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_div,sum_product]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_div,sum_product]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_div,sum_product]
  refine sum_congr rfl fun Z _ => ?_
  rw [axisTwo_signed_block_split,sum_div,sum_product]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_div,sum_product]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun π _ => ?_
  exact axisTwo_scale K _ _ e d a r b

private theorem axisTwo_cs {ι : Type*} (S : Finset ι) (w : ι→ℝ)
    (f g : ι→ℂ) (hw : ∀ i∈S,0 ≤ w i) {B : ℝ}
    (hf : ∀ i∈S,‖f i‖ ≤ B) (hm : (∑ i∈S,w i) ≤ 2) :
    ‖∑ i∈S,(w i:ℂ)*f i*g i‖^2 ≤ 2*B^2*∑ i∈S,w i*‖g i‖^2 := by
  have hcs : (∑ i∈S,‖(w i:ℂ)*f i*g i‖)^2 ≤
      (∑ i∈S,w i*‖f i‖^2)*∑ i∈S,w i*‖g i‖^2 := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
      (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) ?_
    intro i hi
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i hi)]
    exact le_of_eq (by ring)
  have ha : (∑ i∈S,w i*‖f i‖^2) ≤ 2*B^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hf i hi) 2) (hw i hi)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_right ha
      (sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)))))

def axisTwoBlockDiag (ρ : Fin J → ℕ) (e : ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (H : K[X]) (i : AxisTwoBlockIndex K d a) : ℝ :=
  let s := i.2.1.val
  let D := i.2.2.1
  let Z := i.2.2.2.1
  let u := i.2.2.2.2.1
  let c := i.2.2.2.2.2.1
  let π := i.2.2.2.2.2.2
  (∑ Q∈axisTwoClass D u c (e-2*i.1), ‖axisTwoSignedQ ρ β tag s Q.val H D.val a Z.val π‖^2) /
    ((qK K:ℝ)^(e-2*i.1-d-1))^2

def axisTwoBlockCross (ρ : Fin J → ℕ) (e : ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (H : K[X]) (i : AxisTwoBlockIndex K d a) : ℝ :=
  let s := i.2.1.val
  let D := i.2.2.1
  let Z := i.2.2.2.1
  let u := i.2.2.2.2.1
  let c := i.2.2.2.2.2.1
  let π := i.2.2.2.2.2.2
  let C := axisTwoClass D u c (e-2*i.1)
  let f := fun Q : MonicDegK K (e-2*i.1) => axisTwoSignedQ ρ β tag s Q.val H D.val a Z.val π
  (∑ Q∈C,∑ Q'∈C.erase Q,(f Q*star (f Q')).re)/((qK K:ℝ)^(e-2*i.1-d-1))^2

private theorem axisTwo_norm_split {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι→ℂ) :
    ‖∑ i∈S,f i‖^2 = (∑ i∈S,‖f i‖^2)+∑ i∈S,∑ j∈S.erase i,(f i*star (f j)).re := by
  have hn (z : ℂ) : ‖z‖^2=(z*star z).re := by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  rw [hn,star_sum,sum_mul_sum,Complex.re_sum,←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [Complex.re_sum,←sum_erase_add S _ hi,hn,add_comm]

theorem axisTwo_block_inner_sq (ρ : Fin J → ℕ) (e : ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (H : K[X]) (i : AxisTwoBlockIndex K d a) :
    ‖axisTwoBlockedInner ρ e β tag H i‖^2 =
      axisTwoBlockDiag ρ e β tag H i+axisTwoBlockCross ρ e β tag H i := by
  unfold axisTwoBlockedInner axisTwoBlockDiag axisTwoBlockCross
  dsimp only
  rw [norm_div,norm_pow,Complex.norm_natCast,div_pow,axisTwo_norm_split,add_div]

def axisTwoDiagonal (ρ : Fin J → ℕ) (S : Finset ℕ) (e d a r : ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (H : K[X]) : ℝ :=
  ∑ i∈axisTwoBlocks K S d a r,
    axisTwoBlockWeight K e d a r i.1*axisTwoBlockDiag ρ e β tag H i

def axisTwoOffDiagonal (ρ : Fin J → ℕ) (S : Finset ℕ) (e d a r : ℕ) (β : K[X]→ℂ)
    (tag : K[X]→K[X]→ℂ) (H : K[X]) : ℝ :=
  ∑ i∈axisTwoBlocks K S d a r,
    axisTwoBlockWeight K e d a r i.1*axisTwoBlockCross ρ e β tag H i

theorem axisTwo_block_cauchy_split (ρ : Fin J → ℕ) (S : Finset ℕ) (d e a r : ℕ)
    (α β : K[X]→ℂ) (tag : K[X]→K[X]→ℂ) (H : K[X])
    (ht : ∀ b∈S,2*b+d+1 ≤ e) (hr : 0 < r)
    {B : ℝ} (hb : 0 ≤ B) (hα : ∀ P : K[X],‖α P‖ ≤ B) :
    ‖axisTwoSignedW ρ S d e a r α β tag H‖^2 ≤
      2*B^2*(axisTwoDiagonal ρ S e d a r β tag H+axisTwoOffDiagonal ρ S e d a r β tag H) := by
  rw [axisTwo_block_identity]
  have cap (i : AxisTwoBlockIndex K d a) : ‖axisTwoBlockedOuter α H i‖ ≤ B := by
    unfold axisTwoBlockedOuter axisTwoBlockOuter
    dsimp only
    split
    · exact hα _
    · rw [norm_zero]
      exact hb
  have ht' := axisTwo_cs (axisTwoBlocks K S d a r)
    (fun i => axisTwoBlockWeight K e d a r i.1) (axisTwoBlockedOuter α H)
    (axisTwoBlockedInner ρ e β tag H) (fun _ _ => by unfold axisTwoBlockWeight; positivity)
    (fun i _ => cap i)
    (axisTwo_block_mass K S e d a r ht hr).2
  refine ht'.trans_eq ?_
  simp only [axisTwo_block_inner_sq,mul_add,sum_add_distrib,axisTwoDiagonal,axisTwoOffDiagonal]

end
end SuperPolyChar2.Part64
#print axioms SuperPolyChar2.Part64.axisTwo_block_identity
#print axioms SuperPolyChar2.Part64.axisTwo_block_cauchy_split
