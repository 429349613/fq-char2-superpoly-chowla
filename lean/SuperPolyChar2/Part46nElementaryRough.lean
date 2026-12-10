import SuperPolyChar2.Part46jPrimeTypeII
import SuperPolyChar2.Part46j2SmallTypeI
import SuperPolyChar2.Part46hSeparatedSums
import SuperPolyChar2.Part46iSmallPrimeSieve
import SuperPolyChar2.Part47eArithmeticInputs
import SuperPolyChar2.Part47fSieveSchedule

/-! # Elementary cancellation on the one-third rough layer -/

namespace SuperPolyChar2.Part46n

open Finset Filter Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part45ah Part46a Part46c Part46f Part46g Part46h Part46i Part46j Part46j2 Part47f
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

/-- The truncated small-prime sum consists of actual progression rows,
one per squarefree modulus. The unsieved remainder is controlled in L¹. -/
theorem small_rough_bound (f : K[X]→ℤ) (hf : ∀ a, |f a|≤1) (h : K[X]) {n z k D : ℕ}
    (hz : 0<z) (hD : (k-1)*(z-1)≤D) {L : ℝ} (hL : 0≤L)
    (rows : ∀ M : K[X], M.Monic → M.natDegree≤D → |(classSum f n M 0 h:ℝ)|≤L) :
    |(baseRough f h n z:ℝ)| ≤ (qK K:ℝ)^n*(Real.exp 2*z^2/2^k)+2*(qK K:ℝ)^D*L := by
  classical
  let T := supports K z k
  let m (U : Finset K[X]) := ∏ p ∈ U,p
  let w (U : Finset K[X]) := (-1:ℝ)^U.card
  let F := monics K n
  let S := ∑ a ∈ F, roughWeight K z k a*(f (a+h):ℝ)
  have mark (U : Finset K[X]) : (classSum f n (m U) 0 h:ℝ) =
      ∑ a ∈ F, if m U∣a then (f (a+h):ℝ) else 0 := by
    simp [classSum,F]
  have expand : S = ∑ U ∈ T, w U * (classSum f n (m U) 0 h:ℝ) := by
    dsimp only [S]
    simp_rw [rough_weight_eq_moduli,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro U _
    rw [mark,Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    by_cases ha : m U∣a
    · simp only [m] at ha
      simp [w,m,ha]
    · simp only [m] at ha
      simp [w,m,ha]
  have hm (U : Finset K[X]) (hU : U∈T) : (m U).Monic ∧ (m U).natDegree≤D :=
    ⟨(modulus_spec K hU).1,(modulus_spec K hU).2.1.trans hD⟩
  have count := Part47e.count_monic_indices (D:=D) T m (modulus_injective K) hm
  have main : |S|≤2*(qK K:ℝ)^D*L := by
    rw [expand]
    calc
      _ ≤ ∑ U ∈ T, |w U * (classSum f n (m U) 0 h:ℝ)| := abs_sum_le_sum_abs ..
      _ ≤ ∑ _U ∈ T,L := sum_le_sum fun U hU => by
        rw [abs_mul,show |w U|=1 by simp [w],one_mul]
        exact rows _ (hm U hU).1 (hm U hU).2
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right count hL
  let w₀ (a : K[X]) : ℝ := if Rough z a then 1 else 0
  have base : (baseRough f h n z:ℝ) = ∑ a ∈ F, w₀ a*(f (a+h):ℝ) := by
    simp only [baseRough,roughSum,roughIndicator,w₀,F,Int.cast_sum,Int.cast_mul,Int.cast_ite,
      Int.cast_one,Int.cast_zero]
  have residual : |(baseRough f h n z:ℝ)-S|≤(qK K:ℝ)^n*(Real.exp 2*z^2/2^k) := by
    rw [base,show S=∑ a ∈ F, roughWeight K z k a*(f (a+h):ℝ) from rfl,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ a ∈ F, |w₀ a-roughWeight K z k a| := sum_le_sum fun a _ => by
        rw [←sub_mul,abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (by exact_mod_cast hf (a+h))
      _ ≤ _ := by
        rw [show (∑ a ∈ F, |w₀ a-roughWeight K z k a|) =
              ∑ a : MonicDegK K n, |w₀ a.1-roughWeight K z k a.1| from
          Finset.sum_image (fun _ _ _ _ eq => Subtype.ext eq)]
        exact (rough_weight_L1 K z k n).trans (by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (small_prime_error_exp K hz k) (by positivity))
  calc |(baseRough f h n z:ℝ)| = |((baseRough f h n z:ℝ)-S)+S| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le ..).trans (add_le_add residual main)

omit [CharP K 2] in
private theorem level_bound (f : K[X]→ℤ) (hf : ∀ a, |f a|≤1) (h : K[X])
    {n z Z : ℕ} (hz : z≤Z) (hZ : Z≤n) :
    |(baseRough f h n Z:ℝ)| ≤ |(baseRough f h n z:ℝ)| +
      (∑ d ∈ Ico z Z, |(primeLayer f h n d (roughIndicator (K:=K) (d+1)):ℝ)|) +
      (firstTie K n z (Z-z)).card := by
  classical
  let φ := fun a => f (a+h)
  have decomp := roughSum_levels φ hz hZ
  change baseRough f h n Z = baseRough f h n z - (∑ d ∈ Ico z Z,
    primeLayer f h n d (roughIndicator (K:=K) (d+1))) - tieSum φ n z Z at decomp
  have tie : |(tieSum φ n z Z:ℝ)| ≤ (firstTie K n z (Z-z)).card := by
    let T := firstTie K n z (Z-z)
    have eq : (tieSum φ n z Z:ℝ) =
        ∑ a ∈ (monics K n).filter (·∈T), (φ a:ℝ) := by
      unfold tieSum; push_cast; rw [Finset.sum_filter]; apply sum_congr rfl
      intro a _
      have e : tieIndicator K n z Z a = (if a∈T then (1:ℤ) else 0) := rfl
      rw [e]
      by_cases ha : a∈T <;> simp [ha]
    rw [eq]; apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _a ∈ (monics K n).filter (·∈T), (1:ℝ) := sum_le_sum fun a _ => by exact_mod_cast hf (a+h)
      _ ≤ (T.card:ℝ) := by
        simp only [sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast card_le_card (fun a ha => (mem_filter.mp ha).2 : (monics K n).filter (·∈T)⊆T)
  rw [decomp]; push_cast
  exact (abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add_right (abs_sum_le_sum_abs ..) _)) tie)

private theorem sum_bounds {f : K[X]→ℤ} (ff : ∀ a, |f a|≤1) (ap : ElementaryAP f)
    (G : GapThird f) {h : K[X]} (hh : h≠0) :
    ∀ᶠ n : ℕ in atTop, |(baseRough f h n (roughCut n):ℝ)| ≤
      (qK K:ℝ)^n * (Real.exp 2/(n:ℝ)^2 + 2/(n:ℝ)^2 + 9/(smallPrimeCut n:ℝ)^2) +
      (Iq K n:ℝ)/((n:ℝ)+1) := by
  classical
  obtain ⟨δ,hδ,rows⟩ := ap
  let Q : ℝ := qK K
  have hQ : 1<Q := by dsimp only [Q,qK]; exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  have Qpos := zero_lt_one.trans hQ
  have pay := Part41k.absorb_q_polynomial (q:=Q) (a:=δ/2) (δ:=0) (C:=1) hQ (by linarith) (by norm_num) 2
  simp only [one_mul,neg_zero,zero_mul,Real.rpow_zero] at pay
  filter_upwards [rows, prime_band_rapid G 1, small_cut_bounds, depth_saving, polynomial_costs,
    typeII_room (show (0:ℝ)≤0 by norm_num), cutoff_geometry (show (0:ℝ)≤0 by norm_num),
    rate_zero.eventually_lt_const (by linarith : 0<δ/2),pay,eventually_ge_atTop (h.natDegree+1),
    eventually_ge_atTop (1:ℕ)] with n row prime cut saving costs room geom tiny paid hdh hn
  let z := smallPrimeCut n
  let Z := roughCut n
  let k := depth n
  let D := modulusBudget n
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have zpos : 0<z := lt_of_lt_of_le (by decide : 0<2) cut.1
  have zZ : z≤Z := geom.2.1
  have Zn : Z≤n := by dsimp [Z,roughCut]; omega
  have dh : h.natDegree<n := by omega
  have hD : (k-1)*(z-1)≤D := Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)
  have base := small_rough_bound f ff h zpos hD (by positivity : 0≤Q^n*Q^(-δ*n))
    (fun M hm _ => row M 0 h hm dh)
  have rat : (D:ℝ)≤δ/2*n :=
    (div_le_iff₀ np).mp (costs.2.1.trans tiny.le)
  have shrink : Q^D*Q^(-δ*n) ≤ Q^(-(δ/2)*(n:ℝ)) := by
    rw [←Real.rpow_natCast,←Real.rpow_add Qpos]
    exact Real.rpow_le_rpow_of_exponent_le hQ.le (by linarith)
  have inv : Q^(-(δ/2)*(n:ℝ)) ≤ 1/(n:ℝ)^2 := by
    rw [le_div_iff₀ (pow_pos np _)]; linarith only [paid,mul_comm (Q^(-(δ/2)*(n:ℝ))) ((n:ℝ)^2)]
  have frac : (z:ℝ)^2 / (2:ℝ)^k ≤ 1/(n:ℝ)^2 := by
    rw [div_le_div_iff₀ (by positivity) (pow_pos np _),one_mul]
    have zz : (z:ℝ)≤n := by exact_mod_cast zZ.trans Zn
    have hpow : (n:ℝ)^4 ≤ (n:ℝ)^12 := pow_le_pow_right₀ (by exact_mod_cast hn) (by decide)
    apply le_trans _ (hpow.trans saving)
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg z) zz 2) (sq_nonneg (n:ℝ))]
  have base' : |(baseRough f h n z:ℝ)| ≤ Q^n*(Real.exp 2/(n:ℝ)^2+2/(n:ℝ)^2) := by
    have H₁ := mul_le_mul_of_nonneg_left frac (show 0≤Q^n*Real.exp 2 by positivity)
    have H₂ := mul_le_mul_of_nonneg_left (shrink.trans inv) (show 0≤2*Q^n by positivity)
    change |(baseRough f h n z:ℝ)| ≤ Q^n*(Real.exp 2*z^2/2^k)+2*Q^D*(Q^n*Q^(-δ*n)) at base
    apply base.trans; simp only [div_eq_mul_inv] at H₁ H₂ ⊢; linarith only [H₁,H₂]
  have pterm := prime (Ico z Z) (fun d hd => by
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hd
    have H := room d hlo hhi.le
    have Gg : 3*Z≤n := by dsimp [Z,roughCut]; omega
    exact ⟨H.1,by omega⟩) h (Or.inl ⟨hh,dh⟩) (fun d => roughIndicator (K:=K) (d+1))
      (fun d _ a _ => by unfold roughIndicator; split_ifs <;> simp; omega)
  have prime' : (∑ d ∈ Ico z Z, |(primeLayer f h n d (roughIndicator (K:=K) (d+1)):ℝ)|) ≤
      (Iq K n:ℝ)/((n:ℝ)+1) := by
    rw [le_div_iff₀ (by positivity),mul_comm]; simpa only [pow_one] using pterm
  have tie := (div_le_iff₀ (pow_pos (qK_cast_pos (K:=K)) n)).mp (first_tie_card K n z (Z-z) zpos)
  have wide := level_bound f ff h zZ Zn
  apply wide.trans
  change _ ≤ Q^n*_ + _
  linarith only [base',prime',tie,show (qK K:ℝ)^n=Q^n from rfl]

/-- Fully elementary bound on the signed rough layer after normalization
by the degree-n prime count. The shift is any fixed nonzero polynomial. -/
theorem elementary_rough_rate {f : K[X]→ℤ} (ff : ∀ a, |f a|≤1)
    (ap : ElementaryAP f) (G : GapThird f) {h : K[X]} (hh : h≠0) :
    ∀ᶠ n : ℕ in atTop, |(baseRough f h n (roughCut n):ℝ)| / Iq K n ≤
      (2*Real.exp 2+77)*rate n := by
  filter_upwards [sum_bounds ff ap G hh,polynomial_costs,small_cut_bounds,eventually_ge_atTop (1:ℕ)]
    with n bounds costs small hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have n1 : 0 < (n:ℝ)+1 := by positivity
  have sp : 0 < (smallPrimeCut n:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) small.1
  have P : (qK K:ℝ)^n ≤ 2*((n:ℝ)*(Iq K n:ℝ)) := by exact_mod_cast Iq_lower_bound (K:=K) hn
  have ip : 0 < (Iq K n:ℝ) := by
    by_contra! ng
    nlinarith only [P,pow_pos (qK_cast_pos (K:=K)) n,mul_nonpos_of_nonneg_of_nonpos np.le ng]
  rw [div_le_iff₀ ip]
  apply bounds.trans
  let e := Real.exp 2/(n:ℝ)^2 + 2/(n:ℝ)^2 + 9/(smallPrimeCut n:ℝ)^2
  have nn : 0≤e := by dsimp [e]; positivity
  have hc : 2*(n:ℝ)*e + 1/((n:ℝ)+1) ≤ (2*Real.exp 2+77)*rate n := by
    have he : 2*(n:ℝ)*e = (2*Real.exp 2+4)*(n:ℝ)⁻¹ + 18*((n:ℝ)/(smallPrimeCut n:ℝ)^2) := by
      dsimp only [e]; field_simp; ring
    rw [he]
    have lin := mul_le_mul_of_nonneg_left costs.2.2 (show 0≤2*Real.exp 2+4 by positivity)
    have ipr : 1/((n:ℝ)+1)≤(n:ℝ)⁻¹ := by
      rw [←one_div]; exact one_div_le_one_div_of_le np (by linarith)
    linarith only [lin,costs.1,ipr,costs.2.2]
  have first := mul_le_mul_of_nonneg_right P nn
  have last := mul_le_mul_of_nonneg_right hc ip.le
  change (qK K:ℝ)^n*e + _ ≤ _
  nlinarith only [first,last,show (Iq K n:ℝ)/((n:ℝ)+1) = (1/((n:ℝ)+1))*(Iq K n:ℝ) by ring]

omit [CharP K 2] in
private theorem rough_zero {f : K[X]→ℤ} {h : K[X]}
    (H : ∀ᶠ n : ℕ in atTop, |(baseRough f h n (roughCut n):ℝ)| / Iq K n ≤
        (2*Real.exp 2+77)*rate n) :
    Tendsto (fun n : ℕ => (baseRough f h n (roughCut n):ℝ)/Iq K n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
  · simpa only [Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg (Iq K _): (0:ℝ)≤_)] using H
  · simpa only [mul_zero] using rate_zero.const_mul (2*Real.exp 2+77)

theorem mobius_rough_zero {h : K[X]} (hh : h≠0) :
    Tendsto (fun n : ℕ => (baseRough muK h n (roughCut n):ℝ)/Iq K n) atTop (𝓝 0) :=
  rough_zero (elementary_rough_rate abs_muK_le_one mobius_elementary_ap field_mobius_gap hh)

theorem liouville_rough_zero {h : K[X]} (hh : h≠0) :
    Tendsto (fun n : ℕ => (baseRough lambdaK h n (roughCut n):ℝ)/Iq K n) atTop (𝓝 0) :=
  rough_zero (elementary_rough_rate Part34.abs_lamK_le_one liouville_elementary_ap field_liouville_gap hh)

end SuperPolyChar2.Part46n
