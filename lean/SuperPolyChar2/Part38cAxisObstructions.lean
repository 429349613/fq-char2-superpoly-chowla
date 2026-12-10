import SuperPolyChar2.Part37aCofactorBounds
import SuperPolyChar2.Part32d1aAxisSubgroupsAndCrossColl
import Char2Chowla.Part25d1GowersNormAndParsevalLift
import Mathlib.LinearAlgebra.Lagrange
import SuperPolyChar2.Part39aWitnessVariance

/-! # Scoped obstructions for sequential axes and completion on a single fibre -/

namespace SuperPolyChar2.Part38c

open Polynomial Finset
open Char2Chowla.Part25d1 Char2Chowla.Part27a1 Char2Chowla.Part27a3A
open Char2Chowla.Part27b1A Char2Chowla.Part27b1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part32c SuperPolyChar2.Part32d
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

/-- Two different prime axes cannot annihilate the same nonzero polynomial. -/
theorem axisD_common_kernel {π τ F : K[X]} (hπm : π.Monic) (hπ : Irreducible π)
    (hτm : τ.Monic) (hτ : Irreducible τ) (hne : π ≠ τ)
    (ha : axisD π F = 0) (hb : axisD τ F = 0) : F = 0 := by
  by_contra h0
  exact hne (SuperPolyChar2.Part37.eq_of_two_axis_products_sq hπm hπ hτm hτ h0
    (by simpa [ha] using axis_frob_identity π F)
    (by simpa [hb] using axis_frob_identity τ F))

/-- A balanced Frobenius box has trivial congruence subgroup as soon as the
modulus has degree at least the entire box dimension. -/
theorem subgroupFNK_eq_bot {α β : ℕ} (hbal : α = β ∨ α = β+1) {B : K[X]}
    (hdeg : α+β ≤ B.natDegree) : subgroupFNK α β B = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  have hd : B ∣ frobNormMapK (gboxValK g) := hg
  have hm : frobNormMapK (gboxValK g) ∈ degreeLT K (α+β) := by
    apply (mem_subBoxK_zero_iff_frobNormMapK_mem hbal _).mp
    simpa only [mem_subBoxK_iff, Prod.fst_zero, Prod.snd_zero, add_zero, gboxValK] using
      And.intro g.1.2 g.2.2
  have hz : frobNormMapK (gboxValK g) = 0 := by
    by_contra! h0
    exact (not_lt_of_ge (hdeg.trans (Polynomial.natDegree_le_of_dvd hd h0)))
      (natDegree_lt_of_mem_degreeLTK hm h0)
  change g = 0
  exact gboxValK_injective (frobNormMapK_injective (hz.trans (by rw [gboxValK_zero, frobNormMapK_zero])))

private theorem probMonic_complement (n : ℕ) (A : K[X] → Prop) :
    probMonicDegK K n (fun x => ¬ A x) + probMonicDegK K n A = 1 := by
  classical
  rw [probMonicDegK_eq_div, probMonicDegK_eq_div, ← add_div, ← Nat.cast_add,
    add_comm ((univ.filter (fun F : MonicDegK K n => ¬ A F.1)).card),
    Finset.card_filter_add_card_filter_not, Finset.card_univ, card_monicDegK, Nat.cast_pow]
  exact div_self (pow_pos (qK_cast_pos (K := K)) n).ne'

/-- On axes of the required opposite parity the conductor is exactly uniform,
for any event on monic polynomials of its degree. -/
theorem prob_axisD_eq {n r d m : ℕ} {π h : K[X]} (hπm : π.Monic) (hπ : Irreducible π)
    (hπd : π.natDegree = r) (hodd : n+r=2*d+1) (hs : d+m=n) (hh : h.natDegree<n)
    (A : K[X] → Prop) :
    probMonicDegK K n (fun F => A (axisD π (F+h))) = probMonicDegK K d A := by
  apply le_antisymm (prob_axisD_le hπm hπ hπd hodd hs hh A)
  have hn := probMonic_complement n (fun F => A (axisD π (F+h)))
  have hd := probMonic_complement d A
  have he := prob_axisD_le hπm hπ hπd hodd hs hh (fun F => ¬ A F)
  linarith only [hn,hd,he]

/-- Exact single-axis prime-conductor density; there are no independence
hypotheses on additional axes in this one-axis statement. -/
theorem prob_axisD_irred {n r d m : ℕ} {π h : K[X]} (hπm : π.Monic) (hπ : Irreducible π)
    (hπd : π.natDegree = r) (hodd : n+r=2*d+1) (hs : d+m=n) (hh : h.natDegree<n) :
    probMonicDegK K n (fun F => Irreducible (axisD π (F+h))) = (Iq K d : ℝ)/(qK K : ℝ)^d := by
  classical
  rw [prob_axisD_eq hπm hπ hπd hodd hs hh, probMonicDegK_eq_div]
  congr 2
  let S := (univ : Finset (MonicDegK K d)).filter (fun F => Irreducible F.1)
  change S.card = (monicIrredFinsetK K d).card
  rw [← Finset.card_image_of_injective S (f := Subtype.val) Subtype.val_injective]
  congr 1
  ext p
  simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_monicIrredFinsetK]
  exact ⟨fun ⟨x,hx,he⟩ => he ▸ ⟨x.2.1,x.2.2,hx⟩,
    fun hp => ⟨⟨p,hp.1,hp.2.1⟩,hp.2.2,rfl⟩⟩

/-- Parseval prevents a uniform per-fibre Walsh bound below the square-root
scale for a function of unit mean square. -/
theorem walsh_fibre_lower {G : Type*} [AddCommGroup G] [Fintype G]
    (h2 : ∀ x : G, x+x=0) (g : G → ℝ)
    (hunit : (1/(Fintype.card G : ℝ))*∑ x, g x ^ 2 = 1) :
    1 ≤ (Fintype.card G : ℝ) * walshLinfty g ^ 2 := by
  have hp := parseval_l2 h2 g
  rw [hunit] at hp
  rw [← hp]
  calc
    _ ≤ ∑ _γ : G →+ ZMod 2, walshLinfty g ^ 2 := Finset.sum_le_sum fun γ _ => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_walshHat_le_walshLinfty g γ) 2
    _ = _ := by simp [nsmul_eq_mul,card_dual_eq_card h2]

/-- Lower bound for the product of the *untruncated* ratios in sequential
congruence freezing, under an explicit doubling condition on each active step. -/
theorem sequential_freeze_lower (D W : ℕ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hD : ∀ j, 0 < D j) (hW : L ≤ W 0) (hstep : ∀ j, 2*D j ≤ W (j+1))
    (d : ℕ) : 2^d*L/D d ≤ ∏ j ∈ Finset.range (d+1), W j / D j := by
  induction d with
  | zero => simpa using div_le_div_of_nonneg_right hW (hD 0).le
  | succ d ih =>
    rw [Finset.prod_range_succ]
    calc _ = (2^d*L/D d) * (2*D d / D (d+1)) := by rw [pow_succ]; field_simp [(hD d).ne']
         _ ≤ _ := mul_le_mul ih (div_le_div_of_nonneg_right (hstep d) (hD _).le)
           (div_nonneg (mul_nonneg (by norm_num) (hD d).le) (hD _).le)
           ((div_nonneg (mul_nonneg (by positivity) hL) (hD d).le).trans ih)

/-- The truncated contraction still telescopes to a single power when every
new cofactor cutoff covers all preceding sieve levels. -/
theorem truncated_freeze_lower (D W : ℕ → ℝ) {L : ℝ} (hL : 0 < L)
    (hD : ∀ j, 0 < D j) (hW : ∀ j, L ≤ W j) (hstep : ∀ i j, i < j → D i ≤ W j)
    (d : ℕ) (R : ℝ) (hR : L ≤ R) (hcap : ∀ i < d, D i ≤ R) :
    L/R ≤ ∏ j ∈ Finset.range d, min 1 (W j/D j) := by
  induction d generalizing R with
  | zero => simpa using (div_le_one (hL.trans_le hR)).mpr hR
  | succ d ih =>
    rw [Finset.prod_range_succ]
    by_cases h : D d ≤ W d
    · rw [min_eq_left ((one_le_div (hD d)).mpr h),mul_one]
      exact ih R hR (fun i hi => hcap i (by omega))
    · have hw := hL.trans_le (hW d)
      rw [min_eq_right ((div_le_one (hD d)).mpr (le_of_not_ge h))]
      calc
        _ ≤ L/D d := div_le_div_of_nonneg_left hL.le (hD d) (hcap d (by omega))
        _ = (L/W d)*(W d/D d) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (ih (W d) (hW d) (fun i hi => hstep i d hi))
          (div_nonneg hw.le (hD d).le)

/-- Total degree imposes a lower bound on the number of nontrivial
sequential subgroup bins, for any particular assignment of the conductors. -/
theorem packing_needs_bins {k b cap : ℕ} (w : Fin k → ℕ) (bin : Fin k → Fin b)
    (hbin : ∀ j, (∑ i : Fin k, if bin i = j then w i else 0) ≤ cap)
    (htotal : (k-2)*cap < ∑ i, w i) : k-1 ≤ b := by
  classical
  have hs : ∑ i, w i ≤ b*cap := calc
    _ = ∑ j : Fin b, ∑ i : Fin k, if bin i = j then w i else 0 := by rw [Finset.sum_comm]; simp
    _ ≤ ∑ _j : Fin b, cap := Finset.sum_le_sum (fun j _ => hbin j)
    _ = _ := by simp
  by_contra! hh
  exact (not_lt_of_ge (Nat.mul_le_mul_right cap (show b ≤ k-2 by omega))) (htotal.trans_le hs)

/-- The local residue with `P ∣ F` but `P ∤ split1K F` simultaneously avoids
vanishing conductor on every axis prime to `P`. -/
theorem axisD_local_admissible {P F π : K[X]} (hP : Prime P) (hπ : ¬ P ∣ π)
    (hf : P ∣ F) (h1 : ¬ P ∣ split1K F) : ¬ P ∣ axisD π F := by
  intro he
  have hident : π*(split1K F)^2 = (axisD π F)^2 + (split1K π)^2*F := by
    rw [axisD_eq, CharTwo.add_sq]
    linear_combination (split1K F)^2 * (frobenius_split_exists_K π) -
      (split1K π)^2 * (frobenius_split_exists_K F) - (add_self_polyK ((split1K π)^2*(split0K F)^2))
  have hd : P ∣ π*(split1K F)^2 := hident ▸ dvd_add (dvd_pow he (by decide)) (dvd_mul_of_dvd_right hf _)
  exact h1 (hP.dvd_of_dvd_pow ((hP.dvd_or_dvd hd).resolve_left hπ))

private theorem prod_nat_differences {d b : ℕ} (h : b ≤ d) :
    (∏ j ∈ range b, ((d:ℝ)-(j:ℝ))) = (d.descFactorial b : ℝ) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  exact Finset.prod_congr rfl fun j hj => (Nat.cast_sub (by have := mem_range.mp hj; omega)).symm

private theorem cardinal_basis_bound {b r d : ℕ} (hbr : b ≤ r) (hrd : r ≤ d) :
    |∏ j ∈ (range (r+1)).erase b, ((d:ℝ)-j)/((b:ℝ)-j)| ≤
      (d.choose b : ℝ) * ((d-1 : ℕ) : ℝ)^(r-b) := by
  induction r, hbr using Nat.le_induction generalizing d with
  | base =>
    rw [range_add_one, erase_insert (notMem_range_self), Finset.prod_div_distrib,
      prod_nat_differences hrd, prod_nat_differences (le_refl b),
      Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    simp [Nat.factorial_ne_zero]
  | succ r hr ih =>
    have hneq : r+1 ≠ b := by omega
    have hnew : r+1 ∉ (range (r+1)).erase b := by simp
    have hsub : ((d-1 : ℕ):ℝ) = (d:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ d)]; norm_num
    have hj : 1 ≤ (r+1:ℕ) - (b:ℝ) := by
      have hbr : (b:ℝ) ≤ r := by exact_mod_cast hr
      push_cast
      linarith
    have hnum : (0:ℝ) ≤ (d:ℝ)-(r+1:ℕ) := sub_nonneg.mpr (by exact_mod_cast hrd)
    have hden : (0:ℝ) < (r+1:ℕ)-(b:ℝ) := by linarith
    have hs : |((d:ℝ)-(r+1:ℕ))/((b:ℝ)-(r+1:ℕ))| ≤ ((d-1 : ℕ) : ℝ) := by
      rw [abs_div, abs_of_nonneg hnum, abs_of_nonpos (by linarith), neg_sub, div_le_iff₀ hden, hsub]
      have hp := mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr (show (1:ℝ) ≤ d by exact_mod_cast (by omega : 1≤d)))
      push_cast at *
      linarith
    rw [range_add_one, Finset.erase_insert_of_ne hneq, Finset.prod_insert hnew, abs_mul,
      show r+1-b=(r-b)+1 by omega, pow_succ]
    exact (mul_le_mul hs (ih (by omega)) (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- A symmetric degree-`r` residual normalized at `d` keeps weighted
absolute mass at least `η^r`. The threshold is the referee's `(d-1)η ≤ 1`. -/
theorem weighted_low_degree_residual {r d : ℕ} (hrd : r < d) (g : ℝ[X])
    (hdeg : g.natDegree ≤ r) (hg : g.eval (d:ℝ) = 1) {η : ℝ} (hη : 0 ≤ η)
    (hsmall : ((d-1 : ℕ) : ℝ)*η ≤ 1) :
    η^r ≤ ∑ b ∈ range (d+1), |g.eval (b:ℝ)| * (d.choose b : ℝ) * η^b := by
  classical
  let v : ℕ → ℝ := Nat.cast
  have hvinj : Set.InjOn v (range (r+1) : Set ℕ) := fun _ _ _ _ he => by dsimp [v] at he; exact_mod_cast he
  have hpol : g.degree < ((range (r+1)).card : ℕ) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (by simp; exact_mod_cast (show g.natDegree < r+1 by omega))
  have he := congrArg (Polynomial.eval (d:ℝ)) (Lagrange.eq_interpolate hvinj hpol)
  rw [hg, Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at he
  let w (b : ℕ) : ℝ := ∏ j ∈ (range (r+1)).erase b, ((d:ℝ)-j)/((b:ℝ)-j)
  have heval (b : ℕ) : (Lagrange.basis (range (r+1)) v b).eval (d:ℝ) = w b := by
    simp [Lagrange.basis, Lagrange.basisDivisor,w,v,Polynomial.eval_prod,div_eq_mul_inv,mul_comm]
  simp only [Polynomial.eval_mul, Polynomial.eval_C,heval] at he
  have htri := Finset.abs_sum_le_sum_abs (fun b => g.eval (v b)*w b) (range (r+1))
  rw [← he, abs_one] at htri
  calc
    _ = 1*η^r := (one_mul _).symm
    _ ≤ (∑ b ∈ range (r+1), |g.eval (v b)*w b|)*η^r :=
      mul_le_mul_of_nonneg_right htri (pow_nonneg hη _)
    _ ≤ ∑ b ∈ range (r+1), |g.eval (b:ℝ)| * (d.choose b : ℝ)*η^b := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun b hb => ?_
      have hbr : b ≤ r := by have := Finset.mem_range.mp hb; omega
      rw [abs_mul]
      calc
        _ ≤ (|g.eval (v b)| *((d.choose b : ℝ) * ((d-1:ℕ):ℝ)^(r-b)))*η^r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (cardinal_basis_bound hbr hrd.le) (abs_nonneg _)) (pow_nonneg hη _)
        _ = (|g.eval (v b)| *(d.choose b:ℝ)*η^b)*((((d-1:ℕ):ℝ)*η)^(r-b)) := by
            rw [mul_pow, show η^r = η^b*η^(r-b) by rw [← pow_add, Nat.add_sub_of_le hbr]]; ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hsmall)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)

/-- On a constant input each multiplicative difference squares its value,
regardless of repeated directions or degeneracies. -/
theorem deltaListR_constant {G : Type*} [Add G] (ds : List G) (c : ℝ) (x : G) :
    deltaListR ds (fun _ => c) x = c^(2^ds.length) := by
  induction ds generalizing c with
  | nil => simp [deltaListR]
  | cons s ds ih =>
    change deltaListR ds (fun _ => c*c) x = c^(2^(ds.length+1))
    rw [ih (c*c), ← sq, ← pow_mul, pow_succ, mul_comm 2]

private theorem exponent_of_constant_test {m : ℕ} {C p : ℝ} (hp : 0 < p)
    (h : ∀ z : ℝ, 0 < z → z ≤ 1 → z ≤ C*(z^m)^(1/p:ℝ)) : (m:ℝ) ≤ p := by
  by_contra! hlt
  let a := (m:ℝ)/p-1
  have ha : 0 < a := sub_pos.mpr ((one_lt_div hp).mpr hlt)
  let t := (max C 0 + 1)/a
  have ht : 0 < t := div_pos (by linarith [le_max_right C (0:ℝ)]) ha
  have hi := h (Real.exp (-t)) (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith))
  rw [← Real.exp_nat_mul, ← Real.exp_mul] at hi
  have hmul := mul_le_mul_of_nonneg_right hi (Real.exp_pos ((m:ℝ)*t/p)).le
  rw [← Real.exp_add,mul_assoc,← Real.exp_add,
    show (m:ℝ) * -t * (1/p) + (m:ℝ)*t/p = 0 by ring,
    Real.exp_zero,mul_one] at hmul
  have hta : -t+(m:ℝ)*t/p = max C 0+1 := by
    calc _ = t*a := by dsimp only [a]; ring
         _ = _ := div_mul_cancel₀ _ ha.ne'
  rw [hta] at hmul
  linarith [Real.add_one_le_exp (max C 0+1), le_max_left C (0:ℝ)]

/-- Any box estimate valid for all real one-bounded inputs, even just with
trivial invariant factors, needs root denominator at least `2^t`. -/
theorem box_root_necessary {G I : Type*} [Add G] [Fintype G] [Nonempty G]
    [Fintype I] [Nonempty I] (ds : I → List G) {t : ℕ} (hlen : ∀ i, (ds i).length=t)
    {C p : ℝ} (hp : 0 < p) (h : ∀ f : G → ℝ, (∀ x, |f x|≤1) →
      |SuperPolyChar2.Part39a.wAvg f| ≤ C*(SuperPolyChar2.Part39a.wAvg
        (fun i => |SuperPolyChar2.Part39a.wAvg (deltaListR (ds i) f)|))^(1/p:ℝ)) :
    ((2^t : ℕ):ℝ) ≤ p := by
  have avG (v : ℝ) : SuperPolyChar2.Part39a.wAvg (fun _ : G => v) = v := by
    have hx : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    simp [SuperPolyChar2.Part39a.wAvg,nsmul_eq_mul,hx.ne']
  have avI (v : ℝ) : SuperPolyChar2.Part39a.wAvg (fun _ : I => v) = v := by
    have hx : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    simp [SuperPolyChar2.Part39a.wAvg,nsmul_eq_mul,hx.ne']
  apply exponent_of_constant_test (C := C) hp
  intro z hz hle
  have he := h (fun _ => z) (fun _ => by rwa [abs_of_pos hz])
  have hf (i : I) : deltaListR (ds i) (fun _ => z) = fun _ => z^(2^t) :=
    funext fun x => (deltaListR_constant (ds i) z x).trans (by rw [hlen])
  simpa only [avG,avI,abs_of_pos hz,hf,abs_of_nonneg (pow_nonneg hz.le _)] using he

end SuperPolyChar2.Part38c
