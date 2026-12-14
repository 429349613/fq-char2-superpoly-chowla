
import SuperPolyChar2.Part64AxisTwoPairGain

/-! Exact short-tag recovery for both Orientation 2 signed leaves. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27b2A
open Part32a Part39a SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J a r k m t H : ℕ} {ρ : Fin J → ℕ} {s π : K[X]}
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
set_option maxHeartbeats 1200000

def axisTwoPairGated (s : K[X]) (Q E : Fin 2 → K[X]) (π : K[X]) (a : ℕ)
    (U : MonicDegK K k) (E₀ E₁ x : K[X]) : ℝ :=
  if E₀ ∣ axisTwoPairF s Q E π a U x 0 ∧ E₁ ∣ axisTwoPairF s Q E π a U x 1 then
    ∏ i, (muK (axisTwoPairF s Q E π a U x i):ℝ)
  else 0

def axisTwoPairLeaf (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ) (D s : K[X])
    (Q E : Fin 2 → K[X]) (π : K[X]) (a : ℕ) (U : MonicDegK K k) (i : Fin 2) (x : K[X]) : ℂ :=
  (muK (axisTwoPairF s Q E π a U x i):ℂ)*compactAxisShortTag L γ D (axisTwoPairF s Q E π a U x i)

def axisTwoPairJoint (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ) (D s : K[X])
    (Q E : Fin 2 → K[X]) (π : K[X]) (a m : ℕ) (U : MonicDegK K k) : ℂ :=
  ∑ x : degreeLT K m,
    axisTwoPairLeaf L γ D s Q E π a U 0 x.val * star (axisTwoPairLeaf L γ D s Q E π a U 1 x.val)

theorem axisTwo_pair_tag_period {Q E : Fin 2 → K[X]} {U : MonicDegK K k}
    {T R : K[X]} (hE : T∣R) (i : Fin 2) (w x : K[X]) :
    T∣axisTwoPairF s Q E π a U (w+R*x) i ↔ T∣axisTwoPairF s Q E π a U w i := by
  have hh : axisTwoPairF s Q E π a U (w+R*x) i =
      axisTwoPairF s Q E π a U w i+R*(R*(s^2*Q i*π*x^2)) := by
    unfold axisTwoPairF
    rw [CharTwo.add_sq]
    ring
  rw [hh,dvd_add_left (dvd_mul_of_dvd_left hE _)]

theorem axisTwo_pair_class_to_gated {Q E : Fin 2 → K[X]} {U : MonicDegK K k}
    {Rf E₀ E₁ : K[X]} (v : ℕ) (hRf : Rf.Monic) (hfit : Rf.natDegree ≤ m)
    (h₀ : E₀∣Rf) (h₁ : E₁∣Rf)
    (hclass : ∀ w : degreeLT K Rf.natDegree,
      |wAvg (fun x : degreeLT K (m-Rf.natDegree) => 
          ∏ i,(muK (axisTwoPairF s Q E π a U (w.val+Rf*x.val) i):ℝ))|^(8^(2*J+1)) ≤ 
        2 / Real.sqrt ((qK K:ℝ)^v)+((2:ℝ)^(3*(2*J+1))-1)*((qK K:ℝ)^H)⁻¹) :
    |∑ x : degreeLT K m, axisTwoPairGated s Q E π a U E₀ E₁ x.val| ≤ 
      (qK K:ℝ)^m*compactAxisGain (qK K) J H v := by
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  rw [mul_comm,←div_le_iff₀ (pow_pos hq m),←abs_of_pos (pow_pos hq m),←abs_div]
  refine Part41f.abs_box_mean_le_of_residue hRf hfit (axisTwoPairGated s Q E π a U E₀ E₁) _ ?_
  intro w
  simp only [axisTwoPairGated,axisTwo_pair_tag_period h₀,axisTwo_pair_tag_period h₁]
  by_cases good : E₀∣axisTwoPairF s Q E π a U w.val 0 ∧
      E₁∣axisTwoPairF s Q E π a U w.val 1
  · simp only [ite_eq_left good]
    have hc := hclass w
    have hn := (pow_nonneg (abs_nonneg _) _).trans hc
    unfold compactAxisGain
    refine (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) hn (by positivity)).mpr ?_
    rw [Real.rpow_natCast]
    simpa only [wAvg,card_degreeLTK,Nat.cast_pow] using hc
  · simp only [ite_eq_right good,sum_const_zero,zero_div,abs_zero]
    exact compact_axis_gain_nonneg _ _ _ _

private theorem axisTwo_pair_gated_expand (L : K[X]→Finset K[X])
    (γ : K[X]→K[X]→ℂ) (D : K[X]) (Q E : Fin 2 → K[X]) (U : MonicDegK K k) (x : K[X]) :
    axisTwoPairLeaf L γ D s Q E π a U 0 x*star (axisTwoPairLeaf L γ D s Q E π a U 1 x) =
      ∑ E₀∈L D,∑ E₁∈L D,(γ D E₀*star (γ D E₁))*
        (axisTwoPairGated s Q E π a U E₀ E₁ x:ℂ) := by
  unfold axisTwoPairLeaf compactAxisShortTag
  simp only [sum_filter,star_mul,star_sum]
  conv_lhs => lhs;rw [mul_sum]
  conv_lhs => rhs;rw [sum_mul]
  rw [sum_mul_sum]
  refine sum_congr rfl (fun E₀ _ => sum_congr rfl (fun E₁ _ => ?_))
  by_cases h₀ : E₀∣axisTwoPairF s Q E π a U x 0 <;> 
    by_cases h₁ : E₁∣axisTwoPairF s Q E π a U x 1 <;> 
      simp [axisTwoPairGated,h₀,h₁,Fin.prod_univ_two]
  ring

theorem axisTwo_pair_joint_identity (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ)
    (D : K[X]) (Q E : Fin 2 → K[X]) (U : MonicDegK K k) :
    axisTwoPairJoint L γ D s Q E π a m U =
      ∑ E₀∈L D,∑ E₁∈L D,(γ D E₀*star (γ D E₁))*
        ((∑ x : degreeLT K m,axisTwoPairGated s Q E π a U E₀ E₁ x.val :ℝ):ℂ) := by
  unfold axisTwoPairJoint
  simp_rw [axisTwo_pair_gated_expand L γ D Q E U]
  rw [sum_comm]
  refine sum_congr rfl fun E₀ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun E₁ _ => ?_
  rw [Complex.ofReal_sum,mul_sum]

theorem axisTwo_pair_joint_envelope (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ)
    (D : K[X]) (Q E : Fin 2 → K[X]) (U : MonicDegK K k) (B : ℝ)
    (hB : ∀ E₀∈L D,∀ E₁∈L D,
      |∑ x : degreeLT K m,axisTwoPairGated s Q E π a U E₀ E₁ x.val| ≤ B) :
    ‖axisTwoPairJoint L γ D s Q E π a m U‖ ≤ (∑ E₀∈L D,‖γ D E₀‖)^2*B := by
  rw [axisTwo_pair_joint_identity,sq,sum_mul_sum,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun E₀ h₀ => ?_)
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun E₁ h₁ => ?_)
  rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hB E₀ h₀ E₁ h₁) (by positivity)

theorem axisTwo_pair_good_joint {Q E : Fin 2 → K[X]} {U : MonicDegK K k}
    (j₀ : Fin J) (hρ : Function.Injective ρ) (hs : s.Monic)
    (hQ : ∀ i, IsMonicOfDegree (Q i) t)
    (hp : IsMonicOfDegree π r) (hi : Irreducible π)
    (ha : r+2*m=a+1) (hk : r+a=2*k+1) (hk₀ : 1 ≤ k) (hH : 1 ≤ H)
    (hE : ∀ i, (E i).degree < ((2*s.natDegree+t+a:ℕ):WithBot ℕ))
    (sqf : ∀ i, Squarefree (Q i)) (pq : ∀ i, ¬π∣Q i)
    (pa : ∀ i, ¬π∣s^2*Q i*(compactAxisSection π a U).val+E i)
    (co : ∀ i, IsCoprime (s^2*Q i) (E i))
    (P : Fin 2 → Fin J → K[X])
    (hmark : ∀ i j, P i j∈monicIrredFinsetK K (ρ j) ∧
      P i j∣axisTwoPairC s Q E π U i ∧ ¬(P i j)^2∣axisTwoPairC s Q E π U i)
    (hiso : ¬P 0 j₀∣axisTwoPairC s Q E π U 1)
    (hunit : ¬P 0 j₀∣π*s*Q 0)
    (hfull : ∀ i,(sqfullPartK (axisTwoPairC s Q E π U i)).natDegree ≤ H)
    (hrow : s.natDegree+t+k+6*H+2 ≤ m+∑ j,ρ j)
    (hshort : ∀j,ρ j+6*H+2 ≤ m) (hbox : 2*ρ j₀+5*H+2 ≤ m) (ht : H < ρ j₀)
    (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ)
    (D : K[X]) (hL : ∀ T∈L D,T.Monic ∧ 2*T.natDegree ≤ H) :
    ‖axisTwoPairJoint L γ D s Q E π a m U‖ ≤ 
      (∑ T∈L D,‖γ D T‖)^2*((qK K:ℝ)^m*compactAxisGain (qK K) J H (ρ j₀)) := by
  apply axisTwo_pair_joint_envelope
  intro E₀ h₀ E₁ h₁
  let R := lcm E₀ E₁
  have m₀ := (hL E₀ h₀).1
  have m₁ := (hL E₁ h₁).1
  have rm : R.Monic := by
    unfold R
    rw [← _root_.normalize_lcm]
    exact monic_normalize (ne_zero_of_dvd_ne_zero (mul_ne_zero m₀.ne_zero m₁.ne_zero)
      (lcm_dvd_mul ..))
  have rd : R.natDegree ≤ H := by
    have v := natDegree_le_of_dvd (lcm_dvd_mul E₀ E₁) (mul_ne_zero m₀.ne_zero m₁.ne_zero)
    rw [m₀.natDegree_mul m₁] at v
    have d₀ := (hL E₀ h₀).2
    have d₁ := (hL E₁ h₁).2
    unfold R
    omega
  let C := axisTwoPairC s Q E π U
  have rf := compactLowFreeze_monic C rm
  have fit : (compactLowFreeze C R).natDegree ≤ m :=
    (compactLowFreeze_degree C rm rd hfull).trans (by omega)
  have mul : R∣compactLowFreeze C R := dvd_lcm_right ..
  exact axisTwo_pair_class_to_gated (J:=J) (H:=H) (ρ j₀) rf fit
    ((dvd_lcm_left ..).trans mul) ((dvd_lcm_right ..).trans mul)
    (axisTwo_pair_good_frozen j₀ hρ hs hQ hp hi ha hk hk₀ hH hE sqf pq pa co P hmark
      hiso hunit hfull rm rd hrow hshort hbox ht)

theorem axisTwo_pair_plain_joint {Q E : Fin 2 → K[X]} {U : MonicDegK K k}
    (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ) (D : K[X]) :
    ‖axisTwoPairJoint L γ D s Q E π a m U‖ ≤ 
      (∑ T∈L D,‖γ D T‖)^2*(qK K:ℝ)^m := by
  apply axisTwo_pair_joint_envelope
  intro E₀ _ E₁ _
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g:=fun _=> (1:ℝ)) (fun x _ => ?_)).trans_eq ?_
  · unfold axisTwoPairGated
    split
    · rw [Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _=> abs_nonneg _) (fun i _=> ?_ )
      exact_mod_cast abs_muK_le_one (axisTwoPairF s Q E π a U x.val i)
    · simp
  · rw [sum_const,nsmul_eq_mul,mul_one,card_univ,card_degreeLTK,Nat.cast_pow]

end
end SuperPolyChar2.Part64
#print axioms SuperPolyChar2.Part64.axisTwo_pair_good_joint
#print axioms SuperPolyChar2.Part64.axisTwo_pair_plain_joint
