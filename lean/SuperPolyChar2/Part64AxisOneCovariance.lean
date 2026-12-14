import SuperPolyChar2.Part64AxisOneCentered
import SuperPolyChar2.Part63CompactAxisCovariance

/-!
# Full-pair covariance on the actual unequal-degree box

Each factor uses a rebased coordinate for the *same* row conductor.
Pairing is over both true projections, then over the shared label.
Neither arbitrary rows nor their individual means are treated as independent.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Part32a Part63
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {r a m k J l : ℕ} {p t Δ s Q h : K[X]}


/-- The two stored rows are monic but their physical arguments are
the unshifted `V_k` projections. A common labelled product results. -/
theorem axisOne_matched_rebased
    (hp : IsMonicOfDegree p r) (ht : IsMonicOfDegree t r)
    (hsp : Squarefree p) (hst : Squarefree t) (hΔ : axisDet p t ≠ 0)
    (hm : r+2*m=a) (hk : r+a=2*k) :
    ∃ base : degreeLT K r → MonicDegK K a,
      ∃ e : degreeLT K r × degreeLT K m × degreeLT K m ≃ MonicDegK K a,
      ∃ row col : degreeLT K r × degreeLT K m ≃ MonicDegK K k,
      ∀ i u v,
        axisD p ((e (i,u,v)).val+X^(a+1)) = (row (i,u)).val ∧
        axisD t ((e (i,u,v)).val+X^(a+1)) = (col (i,v)).val ∧
        (row (i,u)).val = axisD p ((base i).val+X^(a+1))+axisDet p t*u.val ∧
        (col (i,v)).val = axisD t ((base i).val+X^(a+1))+axisDet p t*v.val := by
  obtain ⟨base,e,row,col,H⟩ := axisOne_matched_projections hp ht hsp hst hΔ hm hk
  have hmono (P : K[X]) (hP : IsMonicOfDegree P r) :
      IsMonicOfDegree (axisD P (X^(a+1))) k := by
    have hN : (P*X^(a+1)).natDegree = 2*k+1 := by
      rw [hP.monic.natDegree_mul (monic_X_pow _),hP.natDegree_eq,natDegree_X_pow]
      omega
    have h' := axisD_monic_and_deg_of_odd_prod hP.monic (monic_X_pow _) hN
    exact ⟨h'.2.1,h'.1⟩
  obtain ⟨P,hP⟩ := axisOne_degreeLT_translate (hmono p hp)
  obtain ⟨T,hT⟩ := axisOne_degreeLT_translate (hmono t ht)
  refine ⟨base,e,row.trans P,col.trans T,?_⟩
  intro i u v
  simp only [Equiv.trans_apply,hP,hT,axisD_add]
  obtain ⟨_,hp',ht',hrow,hcol⟩ := H i u v
  refine ⟨by rw [hp']; ring,by rw [ht']; ring, by rw [hrow]; ring, by rw [hcol]; ring⟩

omit [CharP K 2] in
private theorem axis_pair_energy_normalize {I : Type*} [Fintype I]
    (R : I × degreeLT K m ≃ MonicDegK K k) (f : K[X] → ℂ) :
    (∑ i : I, ‖∑ z : degreeLT K m, f (R (i,z)).val‖^2) =
      (qK K:ℝ)^(2*m) * ∑ i : I,
        ‖(∑ z : degreeLT K m, f (R (i,z)).val) / (qK K:ℂ)^m‖^2 := by
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos (α := K))
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [norm_div, norm_pow, Complex.norm_natCast, div_pow, mul_comm 2 m, pow_mul,
    mul_div_cancel₀ _ (pow_pos (pow_pos hq m) _).ne']

private theorem axis_pair_scalar {U V : Type*} [Fintype U] [Fintype V] (a : U → ℂ) (b : V → ℂ) :
    2 * (∑ u, ∑ v, (a u * star (b v)).re) ≤ ‖∑ u, a u‖^2 + ‖∑ v, b v‖^2 := by
  have h (z w : ℂ) : 2*(z*star w).re ≤ ‖z‖^2+‖w‖^2 := by
    have hr := Complex.re_le_norm (z*star w)
    rw [norm_mul,norm_star] at hr
    nlinarith only [hr,sq_nonneg (‖z‖-‖w‖)]
  have he : (∑ u, ∑ v, (a u*star (b v)).re) =
      ((∑ u, a u)*star (∑ v, b v)).re := by
    rw [star_sum, sum_mul_sum, Complex.re_sum]
    simp_rw [Complex.re_sum]
  rw [he]
  exact h _ _


/-- The two projections are first matched on the same original sample.
Only the *sums* of row energies are then replaced by those of R and S. -/
theorem axisOne_pair_covariance
    (hp : IsMonicOfDegree p r) (ht : IsMonicOfDegree t r)
    (hsp : Squarefree p) (hst : Squarefree t) (hΔ : axisDet p t ≠ 0)
    (hm : r+2*m = a) (hk : r+a = 2*k)
    (f g : K[X] → ℂ)
    (R S : degreeLT K r × degreeLT K m ≃ MonicDegK K k)
    (hR : ∀ i z, (R (i,z)).val = (R (i,0)).val + axisDet p t*z.val)
    (hS : ∀ i z, (S (i,z)).val = (S (i,0)).val + axisDet p t*z.val) :
    2 * (∑ F : MonicDegK K a, (f (axisD p (F.val+X^(a+1))) * star (g (axisD t (F.val+X^(a+1))))).re) ≤
      (qK K:ℝ)^(2*m) *
        ((∑ i, ‖(∑ z, f (R (i,z)).val) / (qK K:ℂ)^m‖^2) +
         (∑ i, ‖(∑ z, g (S (i,z)).val) / (qK K:ℂ)^m‖^2)) := by
  obtain ⟨base,e,row,col,he⟩ := axisOne_matched_rebased hp ht hsp hst hΔ hm hk
  have hrw : ∀ i z, (row (i,z)).val = (row (i,0)).val + axisDet p t*z.val := by
    intro i z
    rw [(he i z 0).2.2.1, (he i 0 0).2.2.1]
    simp
  have hcl : ∀ i z, (col (i,z)).val = (col (i,0)).val + axisDet p t*z.val := by
    intro i z
    rw [(he i 0 z).2.2.2, (he i 0 0).2.2.2]
    simp
  rw [mul_add, ← axis_pair_energy_normalize R f, ← axis_pair_energy_normalize S g,
    compact_axis_row_energy_eq R row hR hrw f, compact_axis_row_energy_eq S col hS hcl g,
    ← e.sum_comp (fun F => (f (axisD p (F.val+X^(a+1))) * star (g (axisD t (F.val+X^(a+1))))).re),
    Fintype.sum_prod_type, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Fintype.sum_prod_type]
  simp_rw [fun u v => (he i u v).1, fun u v => (he i u v).2.1]
  exact axis_pair_scalar (fun z => f (row (i,z)).val) (fun z => g (col (i,z)).val)


private def compactReverse (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r)
    (b : CompactTriple Δ.val r) : CompactTriple Δ.val r :=
  if hi : b ∈ compactTriples s Q h l Δ then
    (⟨(b.1.val.2,b.1.val.1),b.1.property.2.2.1,(compactTriples_mem.mp hi).prime,
      b.1.property.1,(axisDet_symm _ _).trans b.1.property.2.2.2⟩,b.2)
  else b

private theorem compactReverse_spec {Δ : degreeLT K r} {b : CompactTriple Δ.val r}
    (hb : b ∈ compactTriples s Q h l Δ) :
    compactReverse s Q h l Δ b ∈ compactTriples s Q h l Δ ∧
      (compactReverse s Q h l Δ b).1.val = (b.1.val.2,b.1.val.1) ∧
      (compactReverse s Q h l Δ b).2 = b.2 := by
  have h' := compactTriples_mem.mp hb
  rw [compactReverse,dite_eq_left hb]
  exact ⟨compactTriples_mem.mpr ⟨h'.monic,h'.nonzero,b.1.property.2.1,
    h'.distinct.symm,h'.good₂,h'.good₁,h'.cop₂,h'.cop₁,h'.lift,h'.target⟩,rfl,rfl⟩

private theorem compactReverse_sum (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r)
    (f : CompactTriple Δ.val r → ℝ) :
    (∑ b ∈ compactTriples s Q h l Δ, f (compactReverse s Q h l Δ b)) =
    ∑ b ∈ compactTriples s Q h l Δ, f b := by
  have inv (b) (hb : b ∈ compactTriples s Q h l Δ) :
      compactReverse s Q h l Δ (compactReverse s Q h l Δ b) = b := by
    obtain ⟨hb',hx,hy⟩ := compactReverse_spec hb
    obtain ⟨_,hx',hy'⟩ := compactReverse_spec hb'
    exact Prod.ext (Subtype.ext (hx'.trans (by rw [hx]))) (hy'.trans hy)
  exact sum_bij' (fun b _ => compactReverse s Q h l Δ b)
    (fun b _ => compactReverse s Q h l Δ b)
    (fun _ hb => (compactReverse_spec hb).1) (fun _ hb => (compactReverse_spec hb).1)
    inv inv (fun _ _ => rfl)

/-- The summand before projection onto one of the two row coordinates. -/

def axisOneCenteredValue (ρ : Fin J → ℕ) (s Q h : K[X]) (a : ℕ)
    (M π U : K[X]) : ℂ :=
  axisDivisorCount ρ (s^2*Q) (longConductor π s Q (axisOneRebasedOffset s Q h M a) U) -
    compactWitnessDensity ρ (s^2*Q)

theorem axisOne_centered_value_eq (ρ : Fin J → ℕ) (s Q h : K[X]) (a : ℕ) (M π F : K[X]) :
    axisOneCenteredValue ρ s Q h a M π (axisD π (F+X^(a+1))) =
      compactAxisCenteredValue ρ s Q h M π (axisD π F) := by
  unfold axisOneCenteredValue compactAxisCenteredValue compactAxisValue
  rw [axisOne_rebased_conductor,longConductor_eq_axisD]

private theorem compact_center_transpose (row : AxisOneRows K r k m) (ρ : Fin J → ℕ)
    (Δ : degreeLT K r) (b : CompactTriple Δ.val r) (i : degreeLT K r) :
    (∑ z : degreeLT K m, axisOneCenteredValue ρ s Q h (2*k-r) b.2 b.1.val.1
        (row Δ b.1 (i,z)).val) / (qK K:ℂ)^m =
      axisOneCompactOriginalError s Q h row ρ Δ (b.1,b.2,i) := by
  unfold axisOneCenteredValue
  rw [sum_sub_distrib,sum_const,card_univ,card_degreeLTK,nsmul_eq_mul,Nat.cast_pow,
    sub_div,mul_div_cancel_left₀ _ (pow_ne_zero _ (by
      exact_mod_cast (Fintype.card_pos (α := K)).ne'))]
  rfl

def axisOneRowCost (row : AxisOneRows K r k m) (ρ : Fin J → ℕ)
    (s Q h : K[X]) (Δ : degreeLT K r) (b : CompactTriple Δ.val r) : ℝ :=
  ∑ i : degreeLT K r, ‖axisOneCompactOriginalError s Q h row ρ Δ (b.1,b.2,i)‖^2

set_option maxHeartbeats 580000 in
private theorem compact_offdiag_pair
    (row : AxisOneRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hm : r+2*m = a) (hk : r+a = 2*k)
    {Δ : degreeLT K r} {b : CompactTriple Δ.val r}
    (hb : b ∈ compactTriples s Q h l Δ) :
    2 * compactOffDiag ρ s Q h a b.2 b.1.val.1 b.1.val.2 ≤
      (qK K:ℝ)^(2*m) * (axisOneRowCost row ρ s Q h Δ b +
        axisOneRowCost row ρ s Q h Δ (compactReverse s Q h l Δ b)) := by
  have hs := compactTriples_mem.mp hb
  obtain ⟨_,hx,hy⟩ := compactReverse_spec hb
  obtain ⟨hp,hi,ht,hΔ⟩ := b.1.property
  let c := compactReverse s Q h l Δ b
  have hπ : c.1.val.1 = b.1.val.2 := congrArg Prod.fst hx
  have hbnd := axisOne_pair_covariance hp ht hi.squarefree hs.prime.squarefree
    (hΔ.trans_ne hs.nonzero) hm hk
    (axisOneCenteredValue ρ s Q h (2*k-r) b.2 b.1.val.1)
    (axisOneCenteredValue ρ s Q h (2*k-r) b.2 b.1.val.2)
    (row Δ b.1) (row Δ c.1)
    (fun i z => by rw [hΔ]; exact hrow Δ hs.nonzero b.1 i z)
    (fun i z => by rw [hΔ]; exact hrow Δ hs.nonzero c.1 i z)
  have hL : 2*compactOffDiag ρ s Q h a b.2 b.1.val.1 b.1.val.2 =
      2*(∑ F : MonicDegK K a,
        (axisOneCenteredValue ρ s Q h (2*k-r) b.2 b.1.val.1 (axisD b.1.val.1 (F.val+X^(a+1))) *
          star (axisOneCenteredValue ρ s Q h (2*k-r) b.2 b.1.val.2 (axisD b.1.val.2 (F.val+X^(a+1))))).re) := by
    unfold compactOffDiag
    simp only [show 2*k-r=a by omega,axisOne_centered_value_eq]
  rw [hL]
  refine hbnd.trans_eq (congrArg (fun x => (qK K:ℝ)^(2*m)*x) (congrArg₂ (·+·) ?_ ?_))
  · exact sum_congr rfl fun i _ => congrArg (fun x : ℂ => ‖x‖^2)
      (compact_center_transpose row ρ Δ b i)
  · refine sum_congr rfl fun i _ => congrArg (fun x : ℂ => ‖x‖^2) ?_
    refine Eq.trans ?_ (compact_center_transpose row ρ Δ c i)
    change c.2 = b.2 at hy
    rw [hπ,hy]

/-- A single determinant.  The two diagonal row costs have the same
sum by transposition. This step does not assume a termwise bound on
an individual covariance. -/
theorem axisOne_exchange_cost
    (row : AxisOneRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hm : r+2*m = a) (hk : r+a = 2*k)
    (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r) :
    (∑ b ∈ compactTriples s Q h l Δ, compactOffDiag ρ s Q h a b.2 b.1.val.1 b.1.val.2) ≤
      (qK K:ℝ)^(2*m) * ∑ i ∈ axisOneCompactAllLabels s Q h l Δ,
        ‖axisOneCompactOriginalError s Q h row ρ Δ i‖^2 := by
  apply le_of_mul_le_mul_left _ zero_lt_two
  rw [mul_sum]
  refine (sum_le_sum (s:=compactTriples s Q h l Δ)
    (fun _ hb => compact_offdiag_pair row ρ hrow hm hk hb)).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,compactReverse_sum,axisOneSumAllLabels]
  unfold axisOneRowCost
  ring

/-- Nonpositive contributions have not been dropped in the change of
variables: the left side is the true sum of the off-diagonal terms. -/
theorem axisOne_covariance
    (row : AxisOneRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hr : 0 < r) (hm : r+2*m = a) (hk : r+a = 2*k)
    (s Q h : K[X]) (l : ℕ) :
    (∑ M ∈ compactShortSide (s^2*Q) h l, ∑ π ∈ compactGoodAxes (s^2*Q) h M r,
      ∑ τ ∈ (compactGoodAxes (s^2*Q) h M r).erase π, compactOffDiag ρ s Q h a M π τ) ≤
      (qK K:ℝ)^(2*m) * ∑ Δ, ∑ i ∈ axisOneCompactAllLabels s Q h l Δ,
        ‖axisOneCompactOriginalError s Q h row ρ Δ i‖^2 := by
  rw [← compact_axis_exchange s Q h l hr (compactOffDiag ρ s Q h a),mul_sum]
  exact sum_le_sum fun Δ _ => axisOne_exchange_cost row ρ hrow hm hk s Q h l Δ


end
end SuperPolyChar2.Part64
