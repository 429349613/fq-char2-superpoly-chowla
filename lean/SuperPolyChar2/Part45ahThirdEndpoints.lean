import SuperPolyChar2.Part44x2PrimeConsequences
import SuperPolyChar2.Part45afClassDecay

/-! # Complete bilinear normalization for the one-third band -/

namespace SuperPolyChar2.Part45ah
open Filter Polynomial Char2Chowla.Part27a1 Part40d Part40f Part44x
open scoped Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def FieldThird (f : K[X] → ℤ) (ε : ℝ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B → (B:ℝ)≤(1/3-ε)*n →
    ∀ h : K[X], ((A+B=n ∧ h≠0 ∧ h.natDegree<A+B) ∨ (A+B+1=n ∧ h.natDegree=n)) →
    ∀ α β : K[X]→ℂ, (∀ a, ‖α a‖≤1) → (∀ b, ‖β b‖≤1) →
    ‖weightedShift f h A B α β‖ ≤ (qK K:ℝ)^(-(B:ℝ)/2)+(qK K:ℝ)^(-c*n)

/-- Uniform to integer gap g=floor(sqrt n), with a degree threshold
independent of g. Here n is always the degree of the unshifted product. -/
def GapThird (f : K[X] → ℤ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B g : ℕ, A+B=n → 1≤B → 3*B+g=n →
    n.sqrt≤g → ∀ h : K[X], ((h≠0 ∧ h.natDegree<n) ∨ h.natDegree=n+1) →
    ∀ α β : K[X]→ℂ, (∀ a, ‖α a‖≤1) → (∀ b, ‖β b‖≤1) →
    ‖weightedShift f h A B α β‖ ≤ (qK K:ℝ)^(-(B:ℝ)/2)+(qK K:ℝ)^(-c*g)

omit [CharP K 2] in
theorem gap_third_of_wide (f : K[X] → ℤ) (hinv : ∀ s d p, f (scaleDegree s d p)=f p)
    (base : FieldQuarter f (1/36)) (wide : Part45af.WideWindow f) : GapThird f := by
  obtain ⟨b,hb,HB⟩ := base
  obtain ⟨u,hu,HW⟩ := wide
  obtain ⟨N,hN⟩ := eventually_atTop.mp HB
  have q1 : 1 ≤ (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  refine ⟨min b u,lt_min hb hu,?_⟩
  filter_upwards [HW,eventually_ge_atTop N] with n hn hlarge
  intro A B g degrees hB gap sqr h height α β hα hβ
  by_cases hw : 2*n≤9*B
  · have H := hn A B g degrees gap hw sqr
    have hz : ‖weightedShift f h A B α β‖ ≤ (qK K:ℝ)^(-u*g) := by
      rcases height with hlo | hi
      · exact H h (Or.inl (degrees ▸ hlo)) α β hα hβ
      · obtain ⟨s,hm,hd⟩ := top_shift_monic (n:=A+B) (by omega : h.natDegree=A+B+1)
        rw [← weightedShift_scale f hinv s h A B α β]
        exact H _ (Or.inr ⟨hm,hd⟩) _ _ (fun _ => hα _) (fun _ => hβ _)
    exact hz.trans ((Real.rpow_le_rpow_of_exponent_le q1 (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_right b u)) (Nat.cast_nonneg g))).trans (le_add_of_nonneg_left (by positivity)))
  · have narrow (m : ℕ) (hnm : n≤ m) :
        (B:ℝ) ≤ (1/4-1/36)*m := by
      have h₁ : 9*(B:ℝ) ≤ 2*n := by exact_mod_cast (by omega : 9*B≤2*n)
      have h₂ : (n:ℝ) ≤ m := by exact_mod_cast hnm
      linarith
    have rate (m : ℕ) (hnm : n≤ m) :
        (qK K:ℝ)^(-b*m) ≤ (qK K:ℝ)^(-(min b u)*g) := by
      apply Real.rpow_le_rpow_of_exponent_le q1
      have gm : (g:ℝ)≤ m := by exact_mod_cast (by omega : g≤ m)
      linarith only [mul_le_mul_of_nonneg_left gm hb.le,
        mul_le_mul_of_nonneg_right (min_le_left b u) (Nat.cast_nonneg g)]
    rcases height with ⟨h0,dh⟩ | dh
    · exact (hN n hlarge A B hB (narrow n le_rfl) h (Or.inl ⟨degrees,h0,degrees ▸ dh⟩)
        α β hα hβ).trans (add_le_add_right (rate n le_rfl) _)
    · exact (hN (n+1) (by omega) A B hB (narrow _ (by omega)) h
        (Or.inr ⟨by omega,dh⟩) α β hα hβ).trans (add_le_add_right (rate _ (by omega)) _)

private theorem sqrt_eventually {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ (n.sqrt:ℝ) ∧ (n.sqrt:ℝ) ≤ ε*n := by
  obtain ⟨M,hm⟩ := exists_nat_gt (1/ε)
  have hM : 1 ≤ ε*M := by linarith [(div_lt_iff₀ hε).mp hm]
  filter_upwards [eventually_ge_atTop ((M+1)^2)] with n hn
  have hlarge : M+1 ≤ n.sqrt := Nat.le_sqrt'.mpr hn
  have hmul := (Nat.mul_le_mul_right n.sqrt (show M≤n.sqrt by omega)).trans (Nat.sqrt_le n)
  constructor
  · exact_mod_cast (by omega : 1≤n.sqrt)
  · calc (n.sqrt:ℝ) ≤ (ε*M)*n.sqrt := by
           simpa using mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg n.sqrt)
         _ ≤ ε*n := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmul) hε.le

omit [CharP K 2] in
/-- Splice the old narrow-band result below 2n/9 and normalize the leading
coefficient of the upper target before using the wide estimate. Both degree
thresholds are uniform in the shifts and complex weights. -/
theorem field_third_of_wide (f : K[X] → ℤ) (hinv : ∀ s d p, f (scaleDegree s d p)=f p)
    (base : FieldQuarter f (1/36)) (wide : Part45af.WideWindow f) {ε : ℝ} (hε : 0<ε) :
    FieldThird f ε := by
  obtain ⟨b,hb,base⟩ := base
  obtain ⟨u,hu,wide⟩ := wide
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp wide
  let c := min b (u*ε)
  have q1 : 1 ≤ (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  refine ⟨c,lt_min hb (mul_pos hu hε),?_⟩
  filter_upwards [base,sqrt_eventually hε,eventually_ge_atTop (n₀+1)] with n hn hs hlarge
  intro A B hB hband h height α β hα hβ
  have heightN : A+B=n ∨ A+B+1=n := height.elim (fun z => Or.inl z.1) (fun z => Or.inr z.1)
  have hnlo : A+B≤n := by omega
  have hnhi : n≤A+B+1 := by omega
  by_cases hw : 2*(A+B) ≤ 9*B
  · have basic : 3*(B:ℝ)+3*ε*n ≤ n := by linarith only [hband]
    have hnhiR : (n:ℝ) ≤ (A+B:ℕ)+1 := by exact_mod_cast hnhi
    have e1 : 1 ≤ ε*n := hs.1.trans hs.2
    have hgood : 3*B≤A+B := by
      exact_mod_cast (by linarith only [basic,hnhiR,e1] : 3*(B:ℝ)≤(A+B:ℕ))
    let g := A+B-3*B
    have gspec : 3*B+g=A+B := by dsimp [g];omega
    have gr : 3*(B:ℝ)+(g:ℝ)=(A+B:ℕ) := by exact_mod_cast gspec
    have eg : ε*n ≤ g := by linarith only [gr,basic,hnhiR,e1]
    have sqr : (A+B).sqrt ≤ g := by
      exact (Nat.sqrt_le_sqrt hnlo).trans (by exact_mod_cast hs.2.trans eg)
    have applyWide := hn₀ (A+B) (by omega) A B g rfl gspec hw sqr
    have hraw : ‖weightedShift f h A B α β‖ ≤ (qK K:ℝ)^(-u*(g:ℝ)) := by
      rcases height with ⟨_,h0,dh⟩ | ⟨he,dh⟩
      · exact applyWide h (Or.inl ⟨h0,dh⟩) α β hα hβ
      · obtain ⟨s,hm,hd⟩ := top_shift_monic (dh.trans he.symm)
        rw [← weightedShift_scale f hinv s h A B α β]
        exact applyWide _ (Or.inr ⟨hm,hd⟩) _ _ (fun a => hα _) (fun a => hβ _)
    have small := mul_le_mul_of_nonneg_right (min_le_right b (u*ε)) (Nat.cast_nonneg n)
    apply hraw.trans ((Real.rpow_le_rpow_of_exponent_le q1 ?_).trans
      (le_add_of_nonneg_left (by positivity)))
    dsimp [c]
    linarith only [small,mul_le_mul_of_nonneg_left eg hu.le]
  · have cut : (B:ℝ) ≤ (1/4-(1/36:ℝ))*n := by
      have H : 9*(B:ℝ) ≤ 2*n := by exact_mod_cast (by omega : 9*B≤2*n)
      linarith
    apply (hn A B hB cut h height α β hα hβ).trans (add_le_add_right ?_ _)
    exact Real.rpow_le_rpow_of_exponent_le q1 (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left b (u*ε))) (Nat.cast_nonneg n))

/-- Normalized average over the two irreducible inputs, including bounded
short degrees. Taking B proportional to n gives exponential decay. -/
def PrimePairThird (f : K[X] → ℤ) (ε : ℝ) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤A → 1≤B → (B:ℝ)≤(1/3-ε)*n →
    ∀ h : K[X], ((A+B=n ∧ h≠0 ∧ h.natDegree<A+B) ∨ (A+B+1=n ∧ h.natDegree=n)) →
    let q := (qK K:ℝ)
    let P := |Part42o.primePairMean f h A B|
    P≤4*(A:ℝ)*B*(q^(-(B:ℝ)/2)+q^(-c*((A:ℝ)+B))) ∧
    ∀ θ : ℝ, 0<θ → θ*(n:ℝ)≤B → let r := min ((Real.log q/2)*θ) (c*Real.log q)/2
      P≤(16/r^2)*Real.exp (-(r/2)*(n:ℝ))

theorem prime_pair_of_third {f : K[X] → ℤ} {ε : ℝ} (H : FieldThird f ε) :
    PrimePairThird f ε := by
  have he : (1/4 : ℝ) - (ε-1/12) = 1/3-ε := by ring
  have H' : FieldQuarter f (ε-1/12) := by
    unfold FieldQuarter
    rw [he]
    exact H
  obtain ⟨c,hc,T⟩ := field_prime_from_typeII H'
  refine ⟨c,hc,?_⟩
  filter_upwards [T] with n hn
  intro A B hA hB hband h hh
  have out := hn A B hA hB (he ▸ hband) h hh
  exact ⟨out.1,out.2.2⟩

/-- Complete complex-weight Type II bounds, uniform in each admissible shift. -/
theorem field_mobius_third {ε : ℝ} (hε : 0<ε) : FieldThird (muK (K:=K)) ε :=
  field_third_of_wide _ mu_scaleDegree (field_mobius_quarter (by norm_num)) Part45af.wide_mobius hε

theorem field_liouville_third {ε : ℝ} (hε : 0<ε) : FieldThird (lambdaK (K:=K)) ε :=
  field_third_of_wide _ lambda_scaleDegree (field_liouville_quarter (by norm_num))
    Part45af.wide_liouville hε

/-- The two estimates also hold with one exponent on the shrinking-gap window. -/
theorem field_mobius_gap : GapThird (muK (K:=K)) :=
  gap_third_of_wide _ mu_scaleDegree (field_mobius_quarter (by norm_num)) Part45af.wide_mobius

theorem field_liouville_gap : GapThird (lambdaK (K:=K)) :=
  gap_third_of_wide _ lambda_scaleDegree (field_liouville_quarter (by norm_num)) Part45af.wide_liouville

theorem field_mobius_prime_third {ε : ℝ} (hε : 0<ε) : PrimePairThird (muK (K:=K)) ε :=
  prime_pair_of_third (field_mobius_third hε)

theorem field_liouville_prime_third {ε : ℝ} (hε : 0<ε) : PrimePairThird (lambdaK (K:=K)) ε :=
  prime_pair_of_third (field_liouville_third hε)

end SuperPolyChar2.Part45ah
