import SuperPolyChar2.Part64CollarTrichotomy

namespace SuperPolyChar2.Part64
open Polynomial Finset Filter MeasureTheory
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S86CaseTwo SuperPolyChar2.Part63.S94Splice
open SuperPolyChar2.Part63.S86.CaseOne
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK
set_option maxHeartbeats 3900000
set_option maxRecDepth 4096

theorem unsigned_collar_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∃ C : ℝ, 0<C ∧ ∀ x : ℝ, 20000<x → ∀ᶠ n : ℕ in atTop,
      ∀ H : K[X], Admissible n H → ∀ m k : ℕ, n-1≤ m → m≤ n → n-1≤ k → k≤ n →
      unsignedCollar x m k H ≤ s86MovingScale m H * (C*smoothCollarRate x) := by
  obtain ⟨B,b₀,L⟩ := unequal_light_uniform K
  let D := heavyConst K * expAbsorptionConst
  have d₀ : 0≤D := mul_nonneg heavyConst_nonneg expAbsorptionConst_pos.le
  refine ⟨B+D+1,by positivity,?_⟩
  intro x hx
  have xp : 0<x := by linarith
  have rp : 0<smoothCollarRate x := rate_pos (by linarith)
  obtain ⟨E,e₀,T⟩ := collar_trichotomy (K:=K) hx
  obtain ⟨N,EN⟩ := eventually_atTop.1 ((exceptional_decay (K:=K) E (one_div_pos.mpr xp)).eventually
    (gt_mem_nhds (show 0<smoothCollarRate x/9 by positivity)))
  filter_upwards [L x hx,eventually_ge_atTop (N+1),eventually_ge_atTop 3] with n HN J Q
  intro H ha m k ml mu kl ku
  let σ := movingSingular H
  let R := smoothCollarRate x
  let q := (qK K:ℝ)^m
  have q₀ : 0<q := pow_pos (qK_cast_pos (K:=K)) _
  have σ₁ : (1:ℝ)/9≤σ := movingSingular_ge_ninth ha.2.2
  have σ₀ : 0<σ := by linarith
  have Lm := HN H ha.1.ne_zero ha.2.1.le ha.2.2 k m kl ku ml mu
  have P := T Q ml mu kl ku ha.1.ne_zero ha.2.2
  have e : E*(m:ℝ)^2*(qK K:ℝ)^(-(1/x)*m/4:ℝ) ≤ σ*R := by
    apply ((EN m (show N≤ m by omega)).le).trans
    have z := mul_le_mul_of_nonneg_right σ₁ rp.le
    linarith only [z]
  change unsignedCollar x m k H ≤ (q*σ)*((B+D+1)*R)
  have LB : (∑ F∈family x m H,entry x m H (guardedGamma k) F)/q ≤ σ*(B*R) := by
    apply (div_le_iff₀ q₀).mpr
    exact Lm.trans_eq (by unfold s86MovingScale q σ R; ring)
  have HB : heavyConst K*σ*Real.exp (-(3:ℝ)/(100*(1/x)))≤σ*(D*R) := by
    exact (mul_le_mul_of_nonneg_left (exp_absorb (show (2:ℝ)≤ x by linarith)) (mul_nonneg heavyConst_nonneg σ₀.le)).trans_eq
      (by unfold D R; ring)
  exact ((div_le_iff₀ q₀).mp (P.trans (add_le_add (add_le_add LB HB) e))).trans_eq (by ring)

/-- The two actual collar terms, with their correct n-1 and n scales,
bounded jointly. Each bracket is unnormalized, as in the compact
assembly. -/
def CollarTerms (K : Type*) [Field K] [Fintype K] [CharP K 2] : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ x : ℝ, 20000<x → ∀ᶠ n : ℕ in atTop,
    ∀ H : K[X], Admissible n H →
      |movingGatedBracket (n-1) H (movingSmoothCollar (n-1) (s86SmoothDegreeWeight x (n-1)))
          (fixedGammaUnnormalized n)| / scale n H +
      |movingGatedBracket (n-1) H (fixedGammaUnnormalized (n-1))
          (movingSmoothCollar n (s86SmoothDegreeWeight x n))| / scale n H
      ≤ C*smoothCollarRate x

omit [CharP K 2] in
theorem left_collar_to_unsigned {n : ℕ} (hn : 0 < n) {H : K[X]}
    (hm : H.Monic) (hd : H.natDegree=n) (x : ℝ) :
    |movingGatedBracket (n-1) H (movingSmoothCollar (n-1) (s86SmoothDegreeWeight x (n-1)))
      (fixedGammaUnnormalized n)| ≤ unsignedCollar x (n-1) n H := by
  unfold movingGatedBracket unsignedCollar
  apply (abs_sum_le_sum_abs _ _).trans_eq
  rw [monics,sum_image Subtype.val_injective.injOn]
  apply sum_congr rfl
  intro F _
  by_cases e : IsCoprime H F.val
  · have h := monic_add_full hm hd (by rw [F.prop.2]; omega)
    simp only [e,ite_true,abs_mul,absoluteEntry,guardedGamma,ite_eq_left h]
  · simp only [e,ite_false,abs_zero]

theorem right_collar_to_unsigned {n : ℕ} (hn : 0 < n) {H : K[X]}
    (hm : H.Monic) (hd : H.natDegree=n) (x : ℝ) :
    |movingGatedBracket (n-1) H (fixedGammaUnnormalized (n-1))
      (movingSmoothCollar n (s86SmoothDegreeWeight x n))| ≤ unsignedCollar x n (n-1) H := by
  unfold movingGatedBracket unsignedCollar
  let f (G : K[X]) := if IsCoprime H G then absoluteEntry x n (n-1) H G else 0
  apply (abs_sum_le_sum_abs _ _).trans
  have eq :
      (∑ F : MonicDegK K (n-1), |if IsCoprime H F.val then
        fixedGammaUnnormalized (n-1) F.val * movingSmoothCollar n (s86SmoothDegreeWeight x n) (F.val+H)
        else 0|) =
      ∑ F∈monics K (n-1), f (F+H) := by
    rw [monics,sum_image Subtype.val_injective.injOn]
    apply sum_congr rfl
    intro F _
    have hit : F.val+H+H=F.val := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
    by_cases e : IsCoprime H F.val
    · have ee := (equal_coprime_reflection H F.val).mpr e
      simp only [f,e,ee,ite_true,absoluteEntry,guardedGamma,hit,ite_eq_left F.prop,abs_mul]
      ring
    · have ee : ¬ IsCoprime H (F.val+H) := fun h=>e ((equal_coprime_reflection H F.val).mp h)
      simp only [f,e,ee,ite_false,abs_zero]
  rw [eq,trace_reflect_add_sum hn hm hd f]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun j _ _ => by
    unfold f
    split
    · exact absoluteEntry_nonneg ..
    · exact le_rfl)

theorem unequal_collar_terms : CollarTerms K := by
  obtain ⟨C,c₀,U⟩ := unsigned_collar_uniform K
  let q := (qK K:ℝ)
  have q₀ : 0<q := qK_cast_pos (K:=K)
  refine ⟨(1+q)*C,by positivity,?_⟩
  intro x hx
  filter_upwards [U x hx,eventually_ge_atTop 3] with n W N
  intro H ha
  let σ := movingSingular H
  let R := smoothCollarRate x
  have σ₀ : 0<σ := (by norm_num : (0:ℝ)<1/9).trans_le (movingSingular_ge_ninth ha.2.2)
  have p : 0<scale n H := mul_pos (pow_pos q₀ _) σ₀
  have L := (left_collar_to_unsigned (show 0 < n by omega) ha.1 ha.2.1 x).trans
    (W H ha (n-1) n (by omega) (by omega) (by omega) (by omega))
  have RR := (right_collar_to_unsigned (show 0 < n by omega) ha.1 ha.2.1 x).trans
    (W H ha n (n-1) (by omega) (by omega) (by omega) (by omega))
  have eq₁ : s86MovingScale (n-1) H = scale n H := rfl
  have eq₂ : s86MovingScale n H = scale n H * q := by
    unfold s86MovingScale scale q
    conv_lhs => rw [show n=(n-1)+1 by omega,pow_succ]
    ring
  rw [eq₁] at L
  rw [eq₂] at RR
  have LC : |movingGatedBracket (n-1) H (movingSmoothCollar (n-1) (s86SmoothDegreeWeight x (n-1)))
      (fixedGammaUnnormalized n)| / scale n H ≤ C*R := (div_le_iff₀ p).mpr (L.trans_eq (by unfold R; ring))
  have RC : |movingGatedBracket (n-1) H (fixedGammaUnnormalized (n-1))
      (movingSmoothCollar n (s86SmoothDegreeWeight x n))| / scale n H ≤ q*C*R :=
    (div_le_iff₀ p).mpr (RR.trans_eq (by unfold R; ring))
  exact (add_le_add LC RC).trans_eq (by ring)

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.unsigned_collar_uniform
#print axioms SuperPolyChar2.Part64.left_collar_to_unsigned
#print axioms SuperPolyChar2.Part64.right_collar_to_unsigned
#print axioms SuperPolyChar2.Part64.unequal_collar_terms