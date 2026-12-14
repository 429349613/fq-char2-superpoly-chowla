import SuperPolyChar2.Part63CompactAxisCentered
import SuperPolyChar2.Part63CompactAxisPair
import SuperPolyChar2.Part63CompactAxisMask
import SuperPolyChar2.Part63CompactAxisSquare

/-!
# Compact long axes: from restored row energies to the actual witness weight

The determinant keeps its scalar. All ordered pairs of distinct good axes
are used once on each side and matched on the same sample. The comparison
with W keeps the exact π ∤ D F h mask and the original density p(D).
-/

namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Part32a
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K]
  {s Q D h M π τ : K[X]} {r l k m a J B : ℕ} {ρ : Fin J → ℕ}

/-- Full short side before the two-axis step. -/
def compactShortSide (D h : K[X]) (l : ℕ) : Finset K[X] :=
  ((univ : Finset (MonicDegK K l)).image Subtype.val).filter
    (fun M => IsCoprime D M ∧ IsCoprime (D*M) h)

theorem compactShortSide_mem :
    M ∈ compactShortSide D h l ↔
      IsMonicOfDegree M l ∧ IsCoprime D M ∧ IsCoprime (D*M) h := by
  rw [compactShortSide, mem_filter]
  refine and_congr_left' ?_
  constructor
  · rintro hm
    obtain ⟨U,_,rfl⟩ := mem_image.mp hm
    exact ⟨U.property.2,U.property.1⟩
  · intro hm
    exact mem_image.mpr ⟨⟨M,hm.monic,hm.natDegree_eq⟩,mem_univ _,rfl⟩

theorem compactShortSide_card (D h : K[X]) (l : ℕ) :
    (compactShortSide D h l).card ≤ qK K^l := by
  unfold compactShortSide
  refine (card_filter_le _ _).trans (card_image_le.trans ?_)
  rw [card_univ,card_monicDegK]

def compactGoodAxes (D h M : K[X]) (r : ℕ) : Finset K[X] :=
  (monicIrredFinsetK K r).filter fun π => ¬ π ∣ D*h*M

theorem compactGoodAxes_mem :
    π ∈ compactGoodAxes D h M r ↔
      IsMonicOfDegree π r ∧ Irreducible π ∧ ¬ π ∣ D*h ∧ IsCoprime π M := by
  rw [compactGoodAxes,mem_filter,mem_monicIrredFinsetK]
  constructor
  · rintro ⟨⟨hm,hd,hi⟩,hne⟩
    exact ⟨⟨hd,hm⟩,hi,(fun h₁ => hne (dvd_mul_of_dvd_left h₁ _)),
      hi.coprime_iff_not_dvd.mpr (fun h₂ => hne (dvd_mul_of_dvd_right h₂ _))⟩
  · rintro ⟨hm,hi,hne,hc⟩
    refine ⟨⟨hm.monic,hm.natDegree_eq,hi⟩,?_⟩
    intro hd
    exact (hi.prime.dvd_or_dvd hd).elim hne (hi.coprime_iff_not_dvd.mp hc)

variable [CharP K 2]

private theorem compact_axis_det_lt (hr : 0 < r)
    (hp : π.natDegree = r) (ht : τ.natDegree = r) :
    (axisDet π τ).natDegree < r := by
  rw [show axisDet π τ = split1K (π*τ) from (axisD_eq π τ).symm]
  by_cases hz : split1K (π*τ) = 0
  · rw [hz,natDegree_zero]; exact hr
  by_contra! hbig
  have hdeg := Polynomial.natDegree_mul_le (p := π) (q := τ)
  have hc : (split1K (π*τ)).coeff (split1K (π*τ)).natDegree = 0 := by
    rw [coeff_split1K,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
  rw [Polynomial.coeff_natDegree] at hc
  exact (Polynomial.leadingCoeff_ne_zero.mpr hz) hc

/-- Exact enumeration, without quotienting out the leading coefficient
of the determinant. In particular no extra factor q−1 occurs. -/
theorem compact_axis_exchange (s Q h : K[X]) (l : ℕ) (hr : 0 < r)
    (f : K[X] → K[X] → K[X] → ℝ) :
    (∑ Δ : degreeLT K r, ∑ b ∈ compactTriples s Q h l Δ, f b.2 b.1.val.1 b.1.val.2) =
      ∑ M ∈ compactShortSide (s^2*Q) h l, ∑ π ∈ compactGoodAxes (s^2*Q) h M r,
        ∑ τ ∈ (compactGoodAxes (s^2*Q) h M r).erase π, f M π τ := by
  let A := compactShortSide (s^2*Q) h l
  let G (M : K[X]) := compactGoodAxes (s^2*Q) h M r
  let T (M : K[X]) := (G M).sigma (fun π => (G M).erase π)
  have hc : (∑ i ∈ A.sigma T, f i.1 i.2.1 i.2.2) =
      ∑ M ∈ A, ∑ π ∈ G M, ∑ τ ∈ (G M).erase π, f M π τ := by
    rw [sum_sigma]
    exact sum_congr rfl fun _ _ => sum_sigma _ _ _
  rw [← hc, sum_sigma']
  apply sum_bij (fun x _ => ⟨x.2.2,⟨x.2.1.val.1,x.2.1.val.2⟩⟩)
  · rintro ⟨Δ,b⟩ hb
    have h' := compactTriples_mem.mp (show b ∈ compactTriples s Q h l Δ from (mem_sigma.mp hb).2)
    obtain ⟨hp,hi,ht,_⟩ := b.1.property
    exact mem_sigma.mpr ⟨compactShortSide_mem.mpr ⟨h'.monic,h'.lift,h'.target⟩,
      mem_sigma.mpr ⟨compactGoodAxes_mem.mpr ⟨hp,hi,h'.good₁,h'.cop₁⟩,
        mem_erase.mpr ⟨Ne.symm h'.distinct,compactGoodAxes_mem.mpr ⟨ht,h'.prime,h'.good₂,h'.cop₂⟩⟩⟩⟩
  · rintro ⟨Δ,b⟩ _ ⟨Δ',b'⟩ _ he
    have h₁ : b.2 = b'.2 := congrArg Sigma.fst he
    have h₂ : b.1.val = b'.1.val :=
      Prod.ext (congrArg (fun x => x.2.1) he) (congrArg (fun x => x.2.2) he)
    have hd : Δ = Δ' := by
      apply Subtype.ext
      rw [← b.1.property.2.2.2,← b'.1.property.2.2.2,h₂]
    subst Δ'
    exact congrArg (Sigma.mk Δ) (Prod.ext (Subtype.ext h₂) h₁)
  · rintro ⟨M,π,τ⟩ hi
    obtain ⟨hM,hc,hh⟩ := compactShortSide_mem.mp (show M ∈ A from (mem_sigma.mp hi).1)
    have hi' : (⟨π,τ⟩ : Σ _ : K[X], K[X]) ∈ T M := (mem_sigma.mp hi).2
    obtain ⟨hp,hi₁,h₁,h₂⟩ := compactGoodAxes_mem.mp (show π ∈ G M from (mem_sigma.mp hi').1)
    obtain ⟨hne,ht⟩ := mem_erase.mp (show τ ∈ (G M).erase π from (mem_sigma.mp hi').2)
    obtain ⟨ht,hi₂,h₃,h₄⟩ := compactGoodAxes_mem.mp ht
    let Δ : degreeLT K r := ⟨axisDet π τ,mem_degreeLTK_of_natDegree_lt
      (compact_axis_det_lt hr hp.natDegree_eq ht.natDegree_eq)⟩
    have hn : Δ.val ≠ 0 :=
      axisDet_ne_zero_of_monic_irred_ne hp.monic hi₁ ht.monic hi₂ (Ne.symm hne)
    let b : RayAxis Δ.val r := ⟨(π,τ),hp,hi₁,ht,rfl⟩
    exact ⟨⟨Δ,b,M⟩,mem_sigma.mpr ⟨mem_univ _,compactTriples_mem.mpr
      ⟨hM,hn,hi₂,Ne.symm hne,h₁,h₃,h₂,h₄,hc,hh⟩⟩,rfl⟩
  · intros; rfl

/-- Changing the order of the original primes preserves the *same*
determinant, even when it is not monic. -/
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
def compactAxisValue (ρ : Fin J → ℕ) (s Q h M π U : K[X]) : ℂ :=
  axisDivisorCount ρ (s^2*Q) (longConductor π s Q (compactAxisLift (s^2*Q) h M).2 U)

def compactAxisCenteredValue (ρ : Fin J → ℕ) (s Q h M π U : K[X]) : ℂ :=
  compactAxisValue ρ s Q h M π U - compactWitnessDensity ρ (s^2*Q)

private theorem compact_center_transpose (row : CompactAxisRows K r k m) (ρ : Fin J → ℕ)
    (Δ : degreeLT K r) (b : CompactTriple Δ.val r) (i : degreeLT K (r-1)) :
    (∑ z : degreeLT K m, compactAxisCenteredValue ρ s Q h b.2 b.1.val.1
        (row Δ b.1 (i,z)).val) / (qK K:ℂ)^m =
      compactOriginalError s Q h row ρ Δ (b.1,b.2,i) := by
  unfold compactAxisCenteredValue
  rw [sum_sub_distrib,sum_const,card_univ,card_degreeLTK,nsmul_eq_mul,Nat.cast_pow,
    sub_div,mul_div_cancel_left₀ _ (pow_ne_zero _ (by
      exact_mod_cast (Fintype.card_pos (α := K)).ne'))]
  rfl

def compactOffDiag (ρ : Fin J → ℕ) (s Q h : K[X]) (a : ℕ) (M π τ : K[X]) : ℝ :=
  ∑ X : MonicDegK K a, (compactAxisCenteredValue ρ s Q h M π (axisD π X.val) *
    star (compactAxisCenteredValue ρ s Q h M τ (axisD τ X.val))).re

def compactRowCost (row : CompactAxisRows K r k m) (ρ : Fin J → ℕ)
    (s Q h : K[X]) (Δ : degreeLT K r) (b : CompactTriple Δ.val r) : ℝ :=
  ∑ i : degreeLT K (r-1), ‖compactOriginalError s Q h row ρ Δ (b.1,b.2,i)‖^2

set_option maxHeartbeats 580000 in
private theorem compact_offdiag_pair
    (row : CompactAxisRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hr : 0 < r) (hm : r+2*m = a+1) (hk : r+a = 2*k+1)
    {Δ : degreeLT K r} {b : CompactTriple Δ.val r}
    (hb : b ∈ compactTriples s Q h l Δ) :
    2 * compactOffDiag ρ s Q h a b.2 b.1.val.1 b.1.val.2 ≤
      (qK K:ℝ)^(2*m) * (compactRowCost row ρ s Q h Δ b +
        compactRowCost row ρ s Q h Δ (compactReverse s Q h l Δ b)) := by
  have hs := compactTriples_mem.mp hb
  obtain ⟨_,hx,hy⟩ := compactReverse_spec hb
  obtain ⟨hp,hi,ht,hΔ⟩ := b.1.property
  let c := compactReverse s Q h l Δ b
  have hπ : c.1.val.1 = b.1.val.2 := congrArg Prod.fst hx
  have hbnd := compact_axis_pair_covariance hp ht hi.squarefree hs.prime.squarefree
    (hΔ.trans_ne hs.nonzero) hr hm hk
    (compactAxisCenteredValue ρ s Q h b.2 b.1.val.1)
    (compactAxisCenteredValue ρ s Q h b.2 b.1.val.2)
    (row Δ b.1) (row Δ c.1)
    (fun i z => by rw [hΔ]; exact hrow Δ hs.nonzero b.1 i z)
    (fun i z => by rw [hΔ]; exact hrow Δ hs.nonzero c.1 i z)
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
theorem compact_axis_exchange_cost
    (row : CompactAxisRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hr : 0 < r) (hm : r+2*m = a+1) (hk : r+a = 2*k+1)
    (s Q h : K[X]) (l : ℕ) (Δ : degreeLT K r) :
    (∑ b ∈ compactTriples s Q h l Δ, compactOffDiag ρ s Q h a b.2 b.1.val.1 b.1.val.2) ≤
      (qK K:ℝ)^(2*m) * ∑ i ∈ compactAllLabels s Q h l Δ,
        ‖compactOriginalError s Q h row ρ Δ i‖^2 := by
  apply le_of_mul_le_mul_left _ zero_lt_two
  rw [mul_sum]
  refine (sum_le_sum (s:=compactTriples s Q h l Δ)
    (fun _ hb => compact_offdiag_pair row ρ hrow hr hm hk hb)).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,compactReverse_sum,compact_sum_all_labels]
  unfold compactRowCost
  ring

/-- Nonpositive contributions have not been dropped in the change of
variables: the left side is the true sum of the off-diagonal terms. -/
theorem compact_axis_covariance
    (row : CompactAxisRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hr : 0 < r) (hm : r+2*m = a+1) (hk : r+a = 2*k+1)
    (s Q h : K[X]) (l : ℕ) :
    (∑ M ∈ compactShortSide (s^2*Q) h l, ∑ π ∈ compactGoodAxes (s^2*Q) h M r,
      ∑ τ ∈ (compactGoodAxes (s^2*Q) h M r).erase π, compactOffDiag ρ s Q h a M π τ) ≤
      (qK K:ℝ)^(2*m) * ∑ Δ, ∑ i ∈ compactAllLabels s Q h l Δ,
        ‖compactOriginalError s Q h row ρ Δ i‖^2 := by
  rw [← compact_axis_exchange s Q h l hr (compactOffDiag ρ s Q h a),mul_sum]
  exact sum_le_sum fun Δ _ => compact_axis_exchange_cost row ρ hrow hr hm hk s Q h l Δ

private theorem compact_raw_cap (s Q h M : K[X]) (ρ : Fin J → ℕ)
    (hs : s.Monic) (hQ : Q.Monic)
    (he : (compactAxisLift (s^2*Q) h M).2.degree <
      (((s^2*Q).natDegree+a : ℕ) : WithBot ℕ))
    (hk : r+a = 2*k+1) (hρ : ∀ i, 0 < ρ i)
    (hB : ∀ i, (s.natDegree + Q.natDegree + k)/ρ i ≤ B)
    (π : K[X]) (hπ : π ∈ monicIrredFinsetK K r) (X : MonicDegK K a) :
    ‖compactAxisValue ρ s Q h M π (axisD π X.val)‖ ≤ (B:ℝ)^J := by
  obtain ⟨hp,hd,_⟩ := mem_monicIrredFinsetK.mp hπ
  obtain ⟨hm,hk',_⟩ := axisD_monic_and_deg_of_odd_prod hp X.property.1 (M:=k)
    (by rw [hp.natDegree_mul X.property.1, hd, X.property.2,hk])
  rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow] at he
  have hu := compact_axis_conductor_degree hs hQ (show IsMonicOfDegree π r from ⟨hd,hp⟩)
    (⟨axisD π X.val,hm,hk'⟩ : MonicDegK K k) hk he
  exact compact_axis_divisor_mass hu hρ hB (s^2*Q)

private theorem compact_Iq_pos (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (hr : 0 < r) : 0 < (Iq K r : ℝ) := by
  have hi := Iq_lower_bound (K := K) hr
  have hq : 0 < qK K ^ r := pow_pos Fintype.card_pos _
  exact_mod_cast Nat.pos_of_ne_zero (fun he : Iq K r = 0 => by
    rw [he, Nat.mul_zero, Nat.mul_zero] at hi; omega)

/-- The pointwise centering is at the full count of axes times p(D):
the true moving-target mask acts only on the uncentered witness. -/
theorem compact_axis_weight_center (ρ : Fin J → ℕ) (s Q h M X : K[X]) (hr : 0 < r)
    (hp : 0 < compactWitnessDensity ρ (s^2*Q)) :
    let D := s^2*Q
    let p := compactWitnessDensity ρ D
    let e := (compactAxisLift D h M).2
    ‖compactAxisWeight ρ r s Q h e X - 1‖^2 * ((Iq K r:ℝ)^2*p^2) =
      ‖∑ π ∈ monicIrredFinsetK K r,
        ((if π ∣ D*(D*X+e)*h then 0 else compactAxisValue ρ s Q h M π (axisD π X)) -
          (p:ℂ))‖^2 := by
  intro D p e
  have hi := compact_Iq_pos K hr
  have hid : (Iq K r : ℂ) ≠ 0 := by exact_mod_cast (Nat.cast_ne_zero.mp hi.ne')
  have hp' : (p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hu : compactAxisWeight ρ r s Q h e X - 1 =
      (∑ π ∈ monicIrredFinsetK K r,
        ((if π ∣ D*(D*X+e)*h then 0 else compactAxisValue ρ s Q h M π (axisD π X)) -
          (p:ℂ))) / ((Iq K r:ℂ) * (p:ℂ)) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div]
    change _ = _ - ((Iq K r:ℂ)*p)/((Iq K r:ℂ)*p)
    rw [div_self (mul_ne_zero hid hp'),compactAxisWeight_eq]
    unfold compactAxisValue
    simp_rw [longConductor_eq_axisD]
    rfl
  rw [hu,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp,div_pow,mul_pow,div_mul_cancel₀ _ (by positivity)]

def compactWError (ρ : Fin J → ℕ) (s Q h : K[X]) (l a r : ℕ) : ℝ :=
  ∑ M ∈ compactShortSide (s^2*Q) h l, ∑ X : MonicDegK K a,
    ‖compactAxisWeight ρ r s Q h (compactAxisLift (s^2*Q) h M).2 X.val - 1‖^2

set_option maxHeartbeats 800000 in
/-- Including the diagonal, π ∣ F, and every axis dividing D, M or h.
The denominator still uses the unrestricted number of primes Iq(K,r). -/
theorem compact_axis_w_raw
    (row : CompactAxisRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hs : s.Monic) (hQ : Q.Monic) (hne : h ≠ 0)
    (hh : h.degree < (((s^2*Q).natDegree+l+a : ℕ) : WithBot ℕ))
    (hr : 0 < r) (hm : r+2*m = a+1) (hk : r+a = 2*k+1)
    (hρ : ∀ i, 0 < ρ i)
    (hB : ∀ i, (s.natDegree + Q.natDegree + k)/ρ i ≤ B)
    (hp : 0 < compactWitnessDensity ρ (s^2*Q)) :
    let T := (2*(s^2*Q).natDegree+h.natDegree+l+a)/r
    compactWError ρ s Q h l a r * ((Iq K r:ℝ)^2*(compactWitnessDensity ρ (s^2*Q))^2) ≤
      (qK K:ℝ)^(2*m) * (∑ Δ, ∑ i ∈ compactAllLabels s Q h l Δ,
        ‖compactOriginalError s Q h row ρ Δ i‖^2) +
      (qK K:ℝ)^l * ((qK K:ℝ)^a * (Iq K r:ℝ) * (1+4*(T:ℝ)) * ((B:ℝ)^J+1)^2) := by
  intro T
  let D := s^2*Q
  let Z := compactAxisValue ρ s Q h
  let I := (Iq K r:ℝ)
  let p := compactWitnessDensity ρ D
  let G (M : K[X]) := compactGoodAxes D h M r
  let U := (qK K:ℝ)^a * I * (1+4*(T:ℝ)) * ((B:ℝ)^J+1)^2
  have hp' : ‖(p:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs,abs_of_pos hp]
    exact compact_axis_density_le_one ρ D
  have hrow' (M) (hM : M ∈ compactShortSide D h l) :
      (∑ X : MonicDegK K a,
        ‖compactAxisWeight ρ r s Q h (compactAxisLift D h M).2 X.val - 1‖^2) *
        (I^2*p^2) ≤
      (∑ π ∈ G M, ∑ τ ∈ (G M).erase π, compactOffDiag ρ s Q h a M π τ) + U := by
    obtain ⟨hM,hc,_⟩ := compactShortSide_mem.mp hM
    have he := (compact_axis_lift_stats ((hs.pow 2).mul hQ) hM hc hh).2.2
    have hbnd := compact_axis_mask_second ((hs.pow 2).mul hQ) hM.monic hne he hr
      (fun π X => Z M π (axisD π X.val)) hp' (by positivity : 0 ≤ (B:ℝ)^J)
      (compact_raw_cap s Q h M ρ hs hQ he hk hρ hB)
    dsimp only at hbnd
    rw [hM.natDegree_eq] at hbnd
    rw [sum_mul]
    refine le_trans (le_of_eq (sum_congr rfl fun X _ => ?_)) hbnd
    exact compact_axis_weight_center ρ s Q h M X.val hr hp
  unfold compactWError
  rw [sum_mul]
  refine (sum_le_sum hrow').trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add (compact_axis_covariance row ρ hrow hr hm hk s Q h l)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast compactShortSide_card D h l)
      (by unfold U I; positivity))

private theorem compact_w_divide {F I X Y p R L C E V : ℝ}
    (hf : 0 < F) (hi : 0 < I) (hR : 0 < R) (hl : 0 < L) (hp : 0 < p)
    (hX : X = F * R)
    (hx : V * (I^2*p^2) ≤ F*Y + L * (X*I*C*E)) :
    V / (X*L) ≤ Y/(I^2*R*L*p^2) + C*E/(I*p^2) := by
  subst X
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (show 0 < I^2*p^2 by positivity)
  refine hx.trans_eq ?_
  field_simp

/-- Cost of replacing 1 by W, averaged on the full short side and X₀.
No assumption on the size of the admissible side is needed. -/
theorem compact_axis_w_finite
    (row : CompactAxisRows K r k m) (ρ : Fin J → ℕ)
    (hrow : ∀ Δ : degreeLT K r, Δ.val ≠ 0 → ∀ b i z,
      (row Δ b (i,z)).val = (row Δ b (i,0)).val + Δ.val*z.val)
    (hs : s.Monic) (hQ : Q.Monic) (hne : h ≠ 0)
    (hh : h.degree < (((s^2*Q).natDegree+l+a : ℕ) : WithBot ℕ))
    (hr : 0 < r) (hm : r+2*m = a+1) (hk : r+a = 2*k+1)
    (hρ : ∀ i, 0 < ρ i)
    (hB : ∀ i, (s.natDegree + Q.natDegree + k)/ρ i ≤ B)
    (hp : 0 < compactWitnessDensity ρ (s^2*Q)) :
    let T := (2*(s^2*Q).natDegree+h.natDegree+l+a)/r
    let p := compactWitnessDensity ρ (s^2*Q)
    compactWError ρ s Q h l a r / ((qK K:ℝ)^a * (qK K:ℝ)^l) ≤
      (∑ Δ, ∑ i ∈ compactAllLabels s Q h l Δ, ‖compactOriginalError s Q h row ρ Δ i‖^2) /
        ((Iq K r:ℝ)^2 * (qK K:ℝ)^(r-1) * (qK K:ℝ)^l * p^2) +
      (1+4*(T:ℝ)) * ((B:ℝ)^J+1)^2 / ((Iq K r:ℝ)*p^2) := by
  intro T p
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  exact compact_w_divide (pow_pos hq _) (compact_Iq_pos K hr)
    (pow_pos hq _) (pow_pos hq _) hp
    (show (qK K:ℝ)^a = (qK K:ℝ)^(2*m) * (qK K:ℝ)^(r-1) by
      rw [← pow_add,show 2*m+(r-1)=a by omega])
    (compact_axis_w_raw row ρ hrow hs hQ hne hh hr hm hk hρ hB hp)

private theorem compact_diag_decay {n A T : ℕ} {p : ℝ}
    (hr : 0 < r) (hrn : r ≤ n) (hn : 4 ≤ n) (hT : T ≤ 3*n)
    (hp : 1 ≤ p*(n:ℝ)^(2*J))
    (hpow : (n:ℝ)^(6*J+3+A) ≤ (qK K:ℝ)^r) :
    (1+4*(T:ℝ))*((n:ℝ)^J+1)^2 / ((Iq K r:ℝ)*p^2) ≤ 52/(n:ℝ)^A := by
  have hi := compact_Iq_pos K hr
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 := zero_lt_one.trans_le hn'
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have hp' : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hT' : (T:ℝ) ≤ 3*n := by exact_mod_cast hT
  have h₁ : 1+4*(T:ℝ) ≤ 13*(n:ℝ) := by linarith only [hn',hT']
  have h₂ : (n:ℝ)^J+1 ≤ 2*(n:ℝ)^J := by linarith [one_le_pow₀ (n:=J) hn']
  have h₃ : 1/p ≤ (n:ℝ)^(2*J) := (div_le_iff₀ hp').mpr (by rwa [mul_comm _ p])
  have h₄ : (qK K:ℝ)^r / (Iq K r:ℝ) ≤ (n:ℝ)^2 := by
    rw [div_le_iff₀ hi]
    have hi₀ := Iq_lower_bound (K:=K) hr
    have hle : 2*r ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) hrn
    rw [← Nat.mul_assoc] at hi₀
    exact_mod_cast hi₀.trans (Nat.mul_le_mul_right _ hle)
  rw [div_le_div_iff₀ (mul_pos hi (pow_pos hp' _)) (pow_pos hn0 _)]
  apply le_of_mul_le_mul_right _ (show 0 < (1/p)^2*((qK K:ℝ)^r / Iq K r) by positivity)
  calc
    _ ≤ 13*(n:ℝ)*(2*(n:ℝ)^J)^2 * (n:ℝ)^A *
        (((n:ℝ)^(2*J))^2*(n:ℝ)^2) := by gcongr
    _ = 52*(n:ℝ)^(6*J+3+A) := by
      rw [show 6*J+3+A = J*2+1+A+(2*J)*2+2 by omega, pow_add,pow_add,pow_add,
        pow_add,pow_mul,pow_mul]
      ring
    _ ≤ 52*(qK K:ℝ)^r := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = _ := by field_simp

set_option maxHeartbeats 2100000 in
/-- Uniform actual compact witness estimate, with both original masks
and the logarithmic square-part cutoff. The same r,k,m serve all shifts,
all admissible D, and all short moduli. This justifies the replacement
1 = W + (1−W); it does not estimate the signed W main term. -/
theorem compact_axis_weight_uniform (H : HayesSqrtRoots K) (hJ : 0 < J) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ A : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ d l v : ℕ, l ≤ d → 68*n ≤ J*(n-2*d) → J*v ≤ n →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k+1 = r+m ∧ d+l+(n-d-l) = n ∧
      r+2*m = n-d-l+1 ∧ r+(n-d-l) = 2*k+1 ∧
    let ρ := witnessDegree J (d+r+v)
    StrictMono ρ ∧ (∑ i, ρ i) = d+r+v ∧
      (∀ i, 0 < ρ i ∧ d+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r) ∧
    ∀ (s Q h : K[X]), s.Monic → Q.Monic → Squarefree Q → IsCoprime Q h → h ≠ 0 →
      h.degree < (n : WithBot ℕ) → Q.natDegree+2*s.natDegree = d →
      s.natDegree ≤ (Nat.clog 2 n)^2 →
    1 ≤ compactWitnessDensity ρ (s^2*Q) * (n:ℝ)^(2*J) ∧
    compactWError ρ s Q h l (n-d-l) r / ((qK K:ℝ)^(n-d-l)*(qK K:ℝ)^l) ≤
      C₁ / (n:ℝ)^A := by
  obtain ⟨C₁,hC,h⟩ := compact_axis_good_uniform H hJ
  refine ⟨C₁+52,by positivity,?_⟩
  intro A
  obtain ⟨N,hN⟩ := h A
  refine ⟨max N (max (2^(10+J)) ((J*(16+J*J+J) + J*(16*(6*J+5+A)) + 6)^2)),?_⟩
  intro n hn d l v hl hd hv z
  obtain ⟨hn₀,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn'
  obtain ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hpos⟩ := hN n hn₀ d l v hl hd hv
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  obtain ⟨hroom,hbig,hJn,hu,hlog,_,hv'⟩ := compact_axis_schedule (A:=A) hq hJ hn₂ hd hv
  have htn : d+r+v ≤ n := by omega
  have hmJ := Nat.mul_le_mul_left J hm
  have hrJ := Nat.mul_le_mul_left J hr
  obtain ⟨hmono,_,hsum,hdeg⟩ := longAxis_witnessDegrees_of_budget
    (J:=J) (t:=d+r+v) (m:=m) (r:=r) hJ (by omega) (by omega) (by omega)
  refine ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,?_⟩
  intro ρ
  refine ⟨hmono,hsum,fun i => ⟨(hdeg i).1,(hdeg i).2.1,(hdeg i).2.2.2.1,(hdeg i).2.2.2.2.1⟩,?_⟩
  intro s Q h hs hQ hsq hc hne hh hD hsmall
  have hcut := compact_axis_square_cut (J:=J) hJ hn₁ hsmall (le_refl z)
  obtain ⟨row,hrow,hmain⟩ := hpos s Q h hs hQ hsq hc hh hD hcut
  have hdD : (s^2*Q).natDegree = d := by rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow]; omega
  have hhh : h.degree < (((s^2*Q).natDegree+l+(n-d-l):ℕ) : WithBot ℕ) := by rwa [hdD,ha]
  have hB (i) : (s.natDegree + Q.natDegree + k)/ρ i ≤ n := (Nat.div_le_self _ _).trans (by omega)
  have hρ (i) : 0 < ρ i ∧ ρ i ≤ n ∧ 4*(s^2*Q).natDegree ≤ qK K ^ ρ i := by
    obtain ⟨hp,ht,_,hm',_⟩ := hdeg i
    have hsg := Nat.mul_le_mul_left n.sqrt (show J*2 ≤ 6*J+5+A by omega)
    rw [Nat.mul_comm J 2, Nat.mul_left_comm, Nat.mul_comm n.sqrt J] at hsg
    have hbig' : 2*n.sqrt ≤ ρ i := by
      apply Nat.le_of_mul_le_mul_left _ hJ
      rw [Nat.mul_left_comm]
      unfold ρ
      omega
    refine ⟨hp,by unfold ρ; omega,?_⟩
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) hbig')
    rw [Nat.mul_comm 2, pow_mul]
    exact (Nat.mul_le_mul (by omega : 4 ≤ n) (by omega : (s^2*Q).natDegree ≤ n)).trans
      ((sq n).symm.le.trans (Nat.pow_le_pow_left hu _))
  have hp := compact_axis_density_lower ((hs.pow 2).mul hQ).ne_zero (n:=n) (by omega) ρ hρ
  have hp' := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hadj := compact_axis_w_finite row ρ (fun Δ hΔ => (hrow Δ hΔ).1) hs hQ hne hhh
    (by omega) hrm hk (fun i => (hρ i).1) hB hp'
  have hcost : (n:ℝ)^(6*J+3+A) ≤ (qK K:ℝ)^r := by
    have hb := Nat.mul_le_mul_left n.sqrt (show 6*J+3+A ≤ 6*J+5+A by omega)
    exact_mod_cast ((Nat.pow_le_pow_left hu (6*J+3+A)).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (show n.sqrt*(6*J+3+A) ≤ r by omega)))
  have hdg : h.natDegree < n := by rwa [degree_eq_natDegree hne, Nat.cast_lt] at hh
  have ht : (2*(s^2*Q).natDegree+h.natDegree+l+(n-d-l))/r ≤ 3*n :=
    (Nat.div_le_self _ _).trans (by omega)
  exact ⟨hp,hadj.trans ((add_le_add hmain (compact_diag_decay (by omega) (by omega)
    (by omega) ht hp hcost)).trans_eq (add_div _ _ _).symm)⟩

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.compactShortSide_mem
#print axioms SuperPolyChar2.Part63.compactShortSide_card
#print axioms SuperPolyChar2.Part63.compactGoodAxes_mem
#print axioms SuperPolyChar2.Part63.compact_axis_exchange
#print axioms SuperPolyChar2.Part63.compactOffDiag
#print axioms SuperPolyChar2.Part63.compactAxisValue
#print axioms SuperPolyChar2.Part63.compact_axis_exchange_cost
#print axioms SuperPolyChar2.Part63.compact_axis_covariance
#print axioms SuperPolyChar2.Part63.compact_axis_weight_center
#print axioms SuperPolyChar2.Part63.compact_axis_w_raw
#print axioms SuperPolyChar2.Part63.compact_axis_w_finite
#print axioms SuperPolyChar2.Part63.compact_axis_weight_uniform
