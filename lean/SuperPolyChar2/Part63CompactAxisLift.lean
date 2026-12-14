import SuperPolyChar2.Part63CompactAxisCovariance
import SuperPolyChar2.Part63HayesCharTwo
import SuperPolyChar2.Part63CompactAxisSquareTail
import SuperPolyChar2.Part34a1SquareDivisorReduction

/-!
# Moving long axes: restore the true labels and weights

For each permitted (D,M), the original monic A satisfying M | DA+h
is exactly A=a_*+MX₀ on the unrestricted monic X₀ box. The mask
(A,h)=1, if present, stays in the coefficient. All identities include
the short modulus M=1 and the lift a_*=h allowed by the moving target.
-/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Part36b1b
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] {D M h : K[X]} {d l a : ℕ}
variable {W : Type*} [AddCommMonoid W]

/-- The genuine short side of DA+h when D and A are specified. -/
def compactAxisInnerSet (D A h : K[X]) (l : ℕ) : Finset K[X] :=
  (monicDivisorsK (D*A+h)).filter fun M => M.natDegree = l ∧ IsCoprime (D*M) h

/-- The omitted coprimality is automatic, not an added hypothesis. -/
theorem compact_axis_inner_eq {A : K[X]} (hne : D*A+h ≠ 0) (l : ℕ) :
    compactAxisInnerSet D A h l =
      (compactShortSide D h l).filter (fun M => M ∣ D*A+h) := by
  ext M
  rw [compactAxisInnerSet,mem_filter,mem_monicDivisorsK hne,mem_filter,compactShortSide_mem]
  constructor
  · rintro ⟨⟨hm,hd⟩,hl,hg⟩
    have hD : IsCoprime D (D*A+h) := by
      rw [add_comm]
      exact hg.of_mul_left_left.add_mul_left_right A
    exact ⟨⟨⟨hl,hm⟩,hD.of_isCoprime_of_dvd_right hd,hg⟩,hd⟩
  · rintro ⟨⟨hm,_,hg⟩,hd⟩
    exact ⟨⟨hm.monic,hd⟩,hm.natDegree_eq,hg⟩

/-- The change of variables on one affine fiber, with both the original
A and the true quotient F in an arbitrary coupled summand. -/
theorem compact_axis_lift_sum (a : ℕ) (hM : IsMonicOfDegree M l)
    (hc : IsCoprime D M) (h : K[X]) (w : K[X] → K[X] → W) :
    (∑ A ∈ (univ : Finset (MonicDegK K (l+a))).filter (fun A => M ∣ D*A.val+h),
      w A.val ((D*A.val+h) /ₘ M)) =
      ∑ X₀ : MonicDegK K a, w ((compactAxisLift D h M).1+M*X₀.val)
        (D*X₀.val+(compactAxisLift D h M).2) := by
  let p := compactAxisLift D h M
  have hp : p.1.degree < M.degree ∧ M*p.2 = D*p.1+h := by
    unfold p compactAxisLift
    rw [dite_eq_left (show M.Monic ∧ IsCoprime D M from ⟨hM.monic,hc⟩)]
    exact (compact_axis_lift_exists hM.monic hc h).choose_spec
  have H (F : K[X]) (hm : F.Monic) (hf : F.natDegree = l+a) : p.1.degree < F.degree := by
    refine hp.1.trans_le ?_
    rw [degree_eq_natDegree hM.monic.ne_zero,degree_eq_natDegree hm.ne_zero,hf,
      hM.natDegree_eq]
    exact_mod_cast Nat.le_add_right l a
  let g : MonicDegK K a → MonicDegK K (l+a) := fun X₀ => by
    have hm := hM.monic.mul X₀.property.1
    have hf : (M*X₀.val).natDegree = l+a := by
      rw [hM.monic.natDegree_mul X₀.property.1,hM.natDegree_eq,X₀.property.2]
    have hlt := H _ hm hf
    exact ⟨p.1+M*X₀.val,by rw [add_comm]; exact hm.add_of_left hlt,
      (natDegree_add_eq_right_of_degree_lt hlt).trans hf⟩
  have he (X₀ : MonicDegK K a) : D*(g X₀).val+h = M*(D*X₀.val+p.2) :=
    (compact_axis_lift_gate hM.monic hc h X₀.val).1
  symm
  refine sum_bij (fun X₀ _ => g X₀) ?_ ?_ ?_ ?_
  · intro X₀ _
    exact mem_filter.mpr ⟨mem_univ _,⟨_,he X₀⟩⟩
  · intro X₀ _ X₁ _ hEq
    have hv : p.1+M*X₀.val = p.1+M*X₁.val := congrArg Subtype.val hEq
    exact Subtype.ext (mul_left_cancel₀ hM.monic.ne_zero (add_left_cancel hv))
  · intro A hA
    have hd : M ∣ D*A.val+h := (mem_filter.mp hA).2
    have hd' : M ∣ D*p.1+h := ⟨p.2,hp.2.symm⟩
    have hs : M ∣ A.val-p.1 := by
      apply hc.symm.dvd_of_dvd_mul_left
      rw [mul_sub,← add_sub_add_right_eq_sub _ _ h]
      exact dvd_sub hd hd'
    obtain ⟨x,hx⟩ := hs
    have hlt : (-p.1).degree < A.val.degree := by
      rw [degree_neg]
      exact H _ A.property.1 A.property.2
    have hprod : (M*x).Monic := by
      rw [← hx,sub_eq_add_neg]
      exact A.property.1.add_of_left hlt
    have hmon := Monic.of_mul_monic_left hM.monic hprod
    have hnat : (M*x).natDegree = l+a := by
      rw [← hx,sub_eq_add_neg,natDegree_add_eq_left_of_degree_lt hlt,A.property.2]
    rw [hM.monic.natDegree_mul hmon,hM.natDegree_eq] at hnat
    refine ⟨⟨x,hmon,Nat.add_left_cancel hnat⟩,mem_univ _,Subtype.ext ?_⟩
    change p.1+M*x = A.val
    rw [← hx,add_comm,sub_add_cancel]
  · intro X₀ _
    rw [he X₀,mul_divByMonic_cancel_left _ hM.monic]

/-- Exact full interchange over A,M. No prime, coprimality, or other
gate on X₀ has been introduced. -/
theorem compact_axis_full_sum (l a : ℕ) (hD : D.Monic)
    (hh : h.degree < ((D.natDegree+l+a:ℕ) : WithBot ℕ))
    (w : K[X] → K[X] → K[X] → W) :
    (∑ A : MonicDegK K (l+a), ∑ M ∈ compactAxisInnerSet D A.val h l,
      w A.val M ((D*A.val+h) /ₘ M)) =
    ∑ M ∈ compactShortSide D h l, ∑ X₀ : MonicDegK K a,
      w ((compactAxisLift D h M).1+M*X₀.val) M (D*X₀.val+(compactAxisLift D h M).2) := by
  have hne (A : MonicDegK K (l+a)) : D*A.val+h ≠ 0 := by
    apply Monic.ne_zero
    apply (hD.mul A.property.1).add_of_left
    rw [degree_eq_natDegree (hD.mul A.property.1).ne_zero,hD.natDegree_mul A.property.1,
      A.property.2,← Nat.add_assoc]
    exact hh
  simp_rw [fun A => compact_axis_inner_eq (hne A) l, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun M hM => ?_
  rw [← sum_filter]
  obtain ⟨hm,hc,_⟩ := compactShortSide_mem.mp hM
  exact compact_axis_lift_sum a hm hc h (fun A F => w A M F)

/-- Explicit description of the weight after the affine bijection. -/
def compactAxisLiftedWeight (h : K[X]) (w : K[X] → K[X] → K[X] → K[X] → W)
    (D M X₀ : K[X]) : W :=
  w D ((compactAxisLift D h M).1+M*X₀) M (D*X₀+(compactAxisLift D h M).2)

variable [CharP K 2]

/-- The exponent of the polynomial loss for a source term bounded by
(τ(X) τ(X+h))^c. The extra power pays for the number of M's. -/
def compactAxisLiftExponent (c : ℕ) : ℕ := 2^((2*c+2)*2)-1

/-- The second moment of the lifted source term, paid from the original
full box. The number of short moduli costs one divisor, never q^l. -/
theorem compact_axis_lift_second (R : Finset (MonicDegK K d)) (l a c : ℕ)
    (hh : h.degree < ((d+(l+a):ℕ) : WithBot ℕ))
    (w : K[X] → K[X] → K[X] → K[X] → ℂ)
    (hw : ∀ D ∈ R, ∀ A : MonicDegK K (l+a), ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖w D.val A.val M ((D.val*A.val+h) /ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    (∑ D ∈ R, ∑ M ∈ compactShortSide D.val h l, ∑ X₀ : MonicDegK K a,
      ‖compactAxisLiftedWeight h w D.val M X₀.val‖^2) ≤
      ((↑(d+(l+a):ℕ):ℝ)+1)^compactAxisLiftExponent c * (qK K:ℝ)^(d+(l+a)) := by
  let T := fun (D : MonicDegK K d) (A : MonicDegK K (l+a)) =>
    compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h)
  have hT (D A) : 0 ≤ T D A := mul_nonneg
    (compactDivisorMass_nonneg _) (compactDivisorMass_nonneg _)
  have hsum : (∑ D, ∑ A, T D A^(2*c+1)) ≤
      ((↑(d+(l+a):ℕ):ℝ)+1)^compactAxisLiftExponent c * (qK K:ℝ)^(d+(l+a)) :=
    divisor_shifted_product_moment d (l+a) (2*c+1) hh
  refine le_trans ?_ hsum
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ R)
    (fun D _ _ => sum_nonneg fun A _ => pow_nonneg (hT D A) _))
  refine sum_le_sum fun D hD => ?_
  have hh' : h.degree < ((D.val.natDegree+l+a:ℕ) : WithBot ℕ) := by
    rwa [D.property.2,Nat.add_assoc]
  have he := compact_axis_full_sum l a D.property.1 hh'
    (fun A M F => ‖w D.val A M F‖^2)
  refine le_trans (le_of_eq he.symm) ?_
  refine sum_le_sum fun A _ => ?_
  have hX := (D.property.1.mul A.property.1).ne_zero
  have hc : ((compactAxisInnerSet D.val A.val h l).card:ℝ) ≤ T D A :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans
      (le_mul_of_one_le_left (compactDivisorMass_nonneg _) (compactDivisorMass_one_le hX))
  refine (sum_le_sum (fun M hM => pow_le_pow_left₀ (norm_nonneg _) (hw D hD A M hM) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul,pow_succ' (T D A), Nat.mul_comm 2 c,pow_mul (T D A)]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

private theorem compact_weight_sum_cs {ι : Type*} (S : Finset ι)
    (w : ι → ℂ) (b c : ι → ℝ) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hw : ∀ i ∈ S, ‖w i‖^2 ≤ b i*c i) :
    ‖∑ i ∈ S, w i‖^2 ≤ (∑ i ∈ S, b i)*(∑ i ∈ S, c i) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sum_sq_le_sum_mul_sum_of_sq_le_mul S hb hc hw)

open Part34

/-- The source sum is taken in the original A-coordinate. -/
def compactAxisSourceSum (h : K[X]) (R : Finset (MonicDegK K d)) (l a : ℕ)
    (w : K[X] → K[X] → K[X] → K[X] → ℂ) : ℂ :=
  ∑ D ∈ R, ∑ A : MonicDegK K (l+a), ∑ M ∈ compactAxisInnerSet D.val A.val h l,
    w D.val A.val M ((D.val*A.val+h) /ₘ M)

/-- The inserted W uses the canonical D=s²Q, even when s and Q
share factors, and uses the actual short modulus and lift. -/
def compactAxisInsertedSum {J : ℕ} (h : K[X]) (R : Finset (MonicDegK K d))
    (l a r : ℕ) (ρ : Fin J → ℕ) (w : K[X] → K[X] → K[X] → K[X] → ℂ) : ℂ :=
  ∑ D ∈ R, ∑ M ∈ compactShortSide D.val h l, ∑ X₀ : MonicDegK K a,
    compactAxisLiftedWeight h w D.val M X₀.val *
      compactAxisWeight ρ r (sqPartK D.val) (sqfCoreK D.val) h (compactAxisLift D.val h M).2 X₀.val

set_option maxHeartbeats 600000 in
/-- Restoration on the complete sample by Cauchy–Schwarz. The only
error on the axis side is exactly the existing compactWError. -/
theorem compact_axis_insert_weight {J : ℕ} (R : Finset (MonicDegK K d)) (l a r c : ℕ)
    (ρ : Fin J → ℕ) (hh : h.degree < ((d+(l+a):ℕ) : WithBot ℕ))
    (w : K[X] → K[X] → K[X] → K[X] → ℂ)
    (hw : ∀ D ∈ R, ∀ A : MonicDegK K (l+a), ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖w D.val A.val M ((D.val*A.val+h) /ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    ‖compactAxisInsertedSum h R l a r ρ w - compactAxisSourceSum h R l a w‖^2 ≤
      (((↑(d+(l+a):ℕ):ℝ)+1)^compactAxisLiftExponent c * (qK K:ℝ)^(d+(l+a))) *
        ∑ D ∈ R, compactWError ρ (sqPartK D.val) (sqfCoreK D.val) h l a r := by
  let f := fun D M (X₀ : MonicDegK K a) => compactAxisLiftedWeight h w D M X₀.val
  let g := fun D M (X₀ : MonicDegK K a) =>
    compactAxisWeight ρ r (sqPartK D) (sqfCoreK D) h (compactAxisLift D h M).2 X₀.val - 1
  let B := fun (D : MonicDegK K d) =>
    ∑ M ∈ compactShortSide D.val h l, ∑ X₀, ‖f D.val M X₀‖^2
  let C := fun (D : MonicDegK K d) =>
    ∑ M ∈ compactShortSide D.val h l, ∑ X₀, ‖g D.val M X₀‖^2
  have hC (D : MonicDegK K d) :
      compactWError ρ (sqPartK D.val) (sqfCoreK D.val) h l a r = C D := by
    unfold compactWError
    rw [← (sqPartK_props D.property.1).2.2.2]
  let L := fun D => ∑ M ∈ compactShortSide D h l, ∑ X₀, f D M X₀ * g D M X₀
  have he :
      compactAxisInsertedSum h R l a r ρ w - compactAxisSourceSum h R l a w =
        ∑ D ∈ R, L D.val := by
    unfold compactAxisSourceSum compactAxisInsertedSum
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun D _ => ?_
    have hh' : h.degree < ((D.val.natDegree+l+a:ℕ) : WithBot ℕ) := by
      rwa [D.property.2,Nat.add_assoc]
    rw [compact_axis_full_sum l a D.property.1 hh' (w D.val)]
    unfold L f g compactAxisLiftedWeight
    simp_rw [mul_sub,mul_one,sum_sub_distrib]
  rw [he]
  simp_rw [hC]
  have hpos (D : MonicDegK K d) : 0 ≤ C D := by unfold C; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (compact_axis_lift_second R l a c hh w hw)
    (sum_nonneg fun D _ => hpos D))
  refine compact_weight_sum_cs R (fun D => L D.val) B C
    (fun D _ => by unfold B; positivity) (fun D _ => hpos D) ?_
  intro D _
  refine compact_weight_sum_cs (compactShortSide D.val h l)
    (fun M => ∑ X₀, f D.val M X₀*g D.val M X₀)
    (fun M => ∑ X₀, ‖f D.val M X₀‖^2)
    (fun M => ∑ X₀, ‖g D.val M X₀‖^2)
    (fun _ _ => by positivity) (fun _ _ => by positivity) ?_
  intro M _
  exact compact_weight_sum_cs univ (fun X₀ => f D.val M X₀*g D.val M X₀)
    (fun X₀ => ‖f D.val M X₀‖^2) (fun X₀ => ‖g D.val M X₀‖^2)
    (fun _ _ => by positivity) (fun _ _ => by positivity)
    (fun _ _ => by rw [norm_mul,mul_pow])

private theorem compact_axis_pay_power {B E : ℕ} {z Q V n : ℝ}
    (hn : 2 ≤ n) (hQ : 0 ≤ Q)
    (hz : z^2 ≤ ((n+1)^E*Q)*V)
    (hV : V*n^(2*E+B*2) ≤ Q) :
    z * n^B ≤ Q := by
  have hn0 : 0 < n := by linarith
  have hp : (n+1)^E ≤ n^(2*E) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  apply le_of_sq_le_sq _ hQ
  apply le_of_mul_le_mul_right _ (pow_pos hn0 (2*E))
  calc
    (z*n^B)^2*n^(2*E) = z^2*n^(2*E+B*2) := by
      rw [mul_pow,←pow_mul,pow_add,mul_right_comm,mul_assoc]
    _ ≤ ((n+1)^E*Q)*V*n^(2*E+B*2) := mul_le_mul_of_nonneg_right hz (by positivity)
    _ ≤ ((n+1)^E*Q)*Q := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hV (by positivity)
    _ ≤ n^(2*E)*Q*Q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hQ) hQ
    _ = Q^2*n^(2*E) := by ring

/-- Sharp full-box normalization for a supplied bound on the mean
square of the existing compact W. -/
theorem compact_axis_insert_power {J : ℕ} (R : Finset (MonicDegK K d))
    (l a r c B : ℕ) (ρ : Fin J → ℕ)
    (hh : h.degree < ((d+(l+a):ℕ) : WithBot ℕ)) (hn : 2 ≤ d+(l+a))
    (C : ℝ) (hC : C ≤ (↑(d+(l+a):ℕ):ℝ))
    (hW : ∀ D ∈ R, compactWError ρ (sqPartK D.val) (sqfCoreK D.val) h l a r /
      ((qK K:ℝ)^a*(qK K:ℝ)^l) ≤ C/(↑(d+(l+a):ℕ):ℝ)^(2*compactAxisLiftExponent c+B*2+1))
    (w : K[X] → K[X] → K[X] → K[X] → ℂ)
    (hw : ∀ D ∈ R, ∀ A : MonicDegK K (l+a), ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖w D.val A.val M ((D.val*A.val+h) /ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) :
    ‖compactAxisInsertedSum h R l a r ρ w - compactAxisSourceSum h R l a w‖ *
      (↑(d+(l+a):ℕ):ℝ)^B ≤ (qK K:ℝ)^(d+(l+a)) := by
  let n := d+(l+a)
  let p := 2*compactAxisLiftExponent c+B*2
  let q := (qK K:ℝ)
  have hq : 0 < q := by
    unfold q
    exact_mod_cast (show 0 < qK K from Fintype.card_pos)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  refine compact_axis_pay_power hn' (pow_pos hq _).le
    (compact_axis_insert_weight R l a r c ρ hh w hw) ?_
  have hD (D) (hd : D ∈ R) :
      compactWError ρ (sqPartK D.val) (sqfCoreK D.val) h l a r * (n:ℝ)^p ≤ q^a*q^l := by
    have h : compactWError ρ (sqPartK D.val) (sqfCoreK D.val) h l a r / (q^a*q^l) ≤
        C / (n:ℝ)^(p+1) := hW D hd
    rw [div_le_div_iff₀ (by positivity) (by positivity),pow_succ,←mul_assoc] at h
    apply le_of_mul_le_mul_right _ hn0
    exact h.trans ((mul_le_mul_of_nonneg_right hC (by positivity)).trans_eq (mul_comm _ _))
  rw [sum_mul]
  refine (sum_le_sum hD).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hcard : (R.card:ℝ) ≤ q^d := by
    have hle : R.card ≤ qK K^d := (card_le_univ _).trans_eq (card_monicDegK d)
    unfold q
    exact_mod_cast hle
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  change q^d*(q^a*q^l) = q^(d+(l+a))
  rw [mul_comm (q^a),← pow_add,← pow_add]

set_option maxHeartbeats 800000 in
/-- Unconditional moving-shift insertion on every retained D subset.
Neither the W main term nor a prime-pair conclusion is inferred here. -/
theorem compact_axis_insert_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0 < J) (c B : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d l v : ℕ, l ≤ d →
    68*n ≤ J*(n-2*d) → J*v ≤ n →
    let z := 16*n/J
    ∃ r k m : ℕ, z ≤ r ∧ z ≤ m ∧ k+1 = r+m ∧ d+l+(n-d-l) = n ∧
      r+2*m = n-d-l+1 ∧ r+(n-d-l) = 2*k+1 ∧
    let ρ := witnessDegree J (d+r+v)
    StrictMono ρ ∧ (∑ i, ρ i) = d+r+v ∧
      (∀ i, 0 < ρ i ∧ d+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r) ∧
    ∀ h : K[X], h ≠ 0 → h.degree < (n : WithBot ℕ) →
    ∀ R : Finset (MonicDegK K d), (∀ D ∈ R, D ∉ compactAxisBadSquare K d ((Nat.clog 2 n)^2)) →
    ∀ w : K[X] → K[X] → K[X] → K[X] → ℂ,
    (∀ D ∈ R, ∀ A : MonicDegK K (l+(n-d-l)), ∀ M ∈ compactAxisInnerSet D.val A.val h l,
      ‖w D.val A.val M ((D.val*A.val+h) /ₘ M)‖ ≤
        (compactDivisorMass (D.val*A.val)*compactDivisorMass (D.val*A.val+h))^c) →
    ‖compactAxisInsertedSum h R l (n-d-l) r ρ w - compactAxisSourceSum h R l (n-d-l) w‖ *
      (n:ℝ)^B ≤ (qK K:ℝ)^n := by
  obtain ⟨C,hC,h⟩ := compact_axis_weight_uniform (hayesSqrtRoots_charTwo K) hJ
  let p := 2*compactAxisLiftExponent c+B*2+1
  obtain ⟨N,hN⟩ := h p
  obtain ⟨L,hL⟩ := exists_nat_gt C
  refine ⟨max N (max L 2),?_⟩
  intro n hn d l v hl hd hv z
  obtain ⟨h₁,h₂,h₃⟩ := show N ≤ n ∧ L ≤ n ∧ 2 ≤ n by omega
  have hCn : C ≤ (n:ℝ) := hL.le.trans (Nat.cast_le.mpr h₂)
  obtain ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hpos⟩ := hN n h₁ d l v hl hd hv
  obtain ⟨hmon,ht,hgap,hW⟩ := hpos
  refine ⟨r,k,m,hr,hm,hkr,ha,hrm,hk,hmon,ht,hgap,?_⟩
  intro h hne hh R hR w hw
  let ρ := witnessDegree J (d+r+v)
  have ha' : d+(l+(n-d-l)) = n := by omega
  have hW' (D : MonicDegK K d) (hD : D ∈ R) :
      compactWError ρ (sqPartK D.val) (sqfCoreK D.val) h l (n-d-l) r /
        ((qK K:ℝ)^(n-d-l)*(qK K:ℝ)^l) ≤ C/(n:ℝ)^p := by
    obtain ⟨hs,hQ,hsq,he⟩ := sqPartK_props D.property.1
    by_cases hu : IsCoprime D.val h
    · have hu' : IsCoprime (sqfCoreK D.val) h := by
        have hco : IsCoprime ((sqPartK D.val)^2*sqfCoreK D.val) h := he ▸ hu
        exact hco.of_mul_left_right
      have hd' : (sqfCoreK D.val).natDegree+2*(sqPartK D.val).natDegree = d := by
        have hdeg := congrArg natDegree he
        rw [D.property.2,(hs.pow 2).natDegree_mul hQ,natDegree_pow] at hdeg
        omega
      have hcut : (sqPartK D.val).natDegree ≤ (Nat.clog 2 n)^2 := by
        by_contra! hbad
        exact hR D hD (mem_filter.mpr ⟨mem_univ _,_,hs,hbad,_,he⟩)
      exact (hW _ _ h hs hQ hsq hu' hne hh hd' hcut).2
    · have hempty : compactShortSide D.val h l = ∅ := by
        apply eq_empty_of_forall_notMem
        intro M hM
        exact hu (compactShortSide_mem.mp hM).2.2.of_mul_left_left
      unfold compactWError
      rw [← he,hempty,sum_empty,zero_div]
      positivity
  have H : h.degree < ((d+(l+(n-d-l)):ℕ) : WithBot ℕ) := by rwa [ha']
  have big : 2 ≤ d+(l+(n-d-l)) := by omega
  have hc' := compact_axis_insert_power R l (n-d-l) r c B ρ H big C
    (by rwa [ha']) (by intro D hD; rw [ha']; exact hW' D hD) w hw
  rw [ha'] at hc'
  exact hc'

end
end SuperPolyChar2.Part63
