
import SuperPolyChar2.Part64AxisTwoPairThin
import SuperPolyChar2.Part64AxisTwoTaggedGain

/-! Ordered two-row saving with actual frozen masks and both short tags. -/
namespace SuperPolyChar2.Part64
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a SuperPolyChar2.Part63
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {J r a k m t H v : ℕ} {ρ : Fin J → ℕ} {s π : K[X]}
attribute [local instance] fintypeMonicDegK
set_option maxHeartbeats 1000000

def axisTwoCross (frozen : Fin 2 → MonicDegK K k → ℂ)
    (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ) (D s : K[X])
    (Q E : Fin 2 → K[X]) (π : K[X]) (a m : ℕ) (U : MonicDegK K k) : ℝ :=
  (frozen 0 U * star (frozen 1 U) * axisTwoPairJoint L γ D s Q E π a m U).re

omit [CharP K 2] in
private theorem axisTwo_cross_sum_envelope
    (X : MonicDegK K k → ℝ) (B : Finset (MonicDegK K k))
    {A gain : ℝ} {R : ℕ} (hA : 0 ≤ A) (hg : 0 ≤ gain) (ha : k+m=a)
    (hbad : B.card ≤ R)
    (hplain : ∀ U,X U≠0 → |X U| ≤ A*(qK K:ℝ)^m)
    (hgood : ∀ U,X U≠0 → U∉B → |X U| ≤ A*((qK K:ℝ)^m*gain)) :
    |∑ U,X U| ≤ (qK K:ℝ)^a*(A*(gain+(R:ℝ)/(qK K:ℝ)^k)) := by
  let z := A*(qK K:ℝ)^m
  have hq : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have hz : 0 ≤ z := by unfold z;positivity
  calc
    _ ≤ ∑ U,|X U| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ U,(z*gain+if U∈B then z else 0) := by
      refine sum_le_sum fun U _ => ?_
      by_cases hx : X U=0
      · rw [hx,abs_zero]
        split <;> positivity
      by_cases hu : U∈B
      · rw [ite_eq_left hu]
        exact (hplain U hx).trans (le_add_of_nonneg_left (mul_nonneg hz hg))
      · rw [ite_eq_right hu,add_zero]
        simpa only [z,mul_assoc] using hgood U hx hu
    _ = (qK K:ℝ)^k*(z*gain)+(B.card:ℝ)*z := by
      rw [sum_add_distrib,←sum_filter]
      simp [card_monicDegK]
    _ ≤ (qK K:ℝ)^k*(z*gain)+(R:ℝ)*z :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hbad) hz)
    _ = _ := by rw [←ha,pow_add];unfold z;field_simp

private theorem axisTwo_pair_ray_envelope {f₀ f₁ Y : ℂ} {A W G g : ℝ} (hA : 0 ≤ A)
    (hg : 0 ≤ g) (h₀ : ‖f₀‖ ≤ W) (h₁ : ‖f₁‖ ≤ W) (hG : g ≤ G) (hY : ‖Y‖ ≤ g^2*A) :
    |(f₀*star f₁*Y).re| ≤ W^2*G^2*A := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,norm_star]
  have hW : 0 ≤ W := (norm_nonneg f₀).trans h₀
  have hG0 : 0 ≤ G := hg.trans hG
  calc
    _ ≤ W^2*(G^2*A) := by
      exact mul_le_mul
        (by rw [sq];exact mul_le_mul h₀ h₁ (norm_nonneg _) hW)
        (hY.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg hG 2) hA))
        (norm_nonneg _) (sq_nonneg _)
    _ = _ := by ring

theorem axisTwo_pair_uniform {Q E : Fin 2 → K[X]} {D Ht B₀ : K[X]}
    (j₀ : Fin J) (hinj : Function.Injective ρ)
    (hs : s.Monic) (hQ : ∀ i,IsMonicOfDegree (Q i) t) (hne : Q 0≠Q 1)
    (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (hE : ∀ i,(E i).degree < ((2*s.natDegree+t+a:ℕ):WithBot ℕ))
    (sqf : ∀ i, Squarefree (Q i)) (pq : ∀ i, IsCoprime (Q i) π)
    (qh : ∀ i, IsCoprime (Q i) Ht) (lift : ∀ i,D*E i=s^2*Q i*B₀+Ht)
    (co : ∀ i,IsCoprime (s^2*Q i) (E i))
    (hm : r+2*m=a+1) (hk : r+a=2*k+1)
    (hρ : ∀ i,6*H+2 ≤ ρ i ∧ 3*ρ i < m ∧ ρ i < r)
    (ht : (∑ i,ρ i)=2*s.natDegree+t+r+v)
    (hb : s.natDegree ≤ H/3) (hH : 1 ≤ H) (hv : 6*H+2 ≤ v)
    (L : K[X]→Finset K[X]) (γ : K[X]→K[X]→ℂ)
    (hL : ∀ T∈L D,T.Monic ∧ 2*T.natDegree ≤ H)
    (frozen : Fin 2 → MonicDegK K k → ℂ)
    (sup : ∀ i U, frozen i U≠0 →
      (¬π∣s^2*Q i*(compactAxisSection π a U).val+E i) ∧
        axisDivisorCount ρ (s^2*Q i) (axisTwoPairC s Q E π U i)≠0)
    {W G : ℝ}
    (hW : ∀ i U,‖frozen i U‖ ≤ W)
    (hG : (∑ T∈L D,‖γ D T‖) ≤ G) :
    |∑ U:MonicDegK K k,axisTwoCross frozen L γ D s Q E π a m U| ≤ 
      (qK K:ℝ)^a*(W^2*G^2*(compactAxisGain (qK K) J H (ρ j₀)+
        (compactAxisPairBadCount (qK K) k s.natDegree t (ρ j₀) H:ℝ)/(qK K:ℝ)^k)) := by
  let B := axisTwoPairBad ρ s Q E π k H j₀
  have hj := hρ j₀
  have bnd := axisTwo_pair_bad_card (ρ:=ρ) j₀ hs hQ hne hπ sqf pq qh lift hE hk
    (by omega : k+1=r+m) (fun j=>(hρ j).2.1) ht hb (by omega) (by omega)
    (by omega) (by omega)
  have hg : 0 ≤ ∑ T∈L D,‖γ D T‖ := sum_nonneg fun _ _=>norm_nonneg _
  have dwin : k+m=a := by omega
  have diss : ∀ i, ¬π∣Q i := fun i => hi.coprime_iff_not_dvd.mp (pq i).symm
  refine axisTwo_cross_sum_envelope (axisTwoCross frozen L γ D s Q E π a m) B (by positivity)
    (compact_axis_gain_nonneg (qK K) J H (ρ j₀)) dwin bnd ?_ ?_
  · intro U _
    exact axisTwo_pair_ray_envelope (by positivity) hg (hW 0 U) (hW 1 U) hG
      (axisTwo_pair_plain_joint (Q:=Q) (E:=E) (U:=U) (s:=s) (π:=π) (a:=a) (m:=m) L γ D)
  · intro U hn hu
    have nw (i : Fin 2) : frozen i U≠0 := by
      intro hz
      apply hn
      unfold axisTwoCross
      fin_cases i
      · rw [show frozen 0 U=0 from hz,zero_mul,zero_mul,Complex.zero_re]
      · rw [show frozen 1 U=0 from hz,star_zero,mul_zero,zero_mul,Complex.zero_re]
    have HC (i : Fin 2) : (axisTwoPairC s Q E π U i).Monic := by
      have hh : (E i).degree < ((2*s.natDegree+(Q i).natDegree+a:ℕ):WithBot ℕ) := by
        rw [(hQ i).natDegree_eq]
        exact hE i
      exact (compact_axis_conductor_degree hs (hQ i).monic hπ U hk hh).monic
    obtain ⟨P,mt,iso,un,full⟩ := axisTwo_pair_markers j₀ hπ hi (fun i => by
      have h := hρ i
      omega) HC (fun i=>(sup i U (nw i)).2) hu
    have Gd := axisTwo_pair_good_joint j₀ hinj hs hQ hπ hi hm hk (by omega) hH hE sqf diss
      (fun i=>(sup i U (nw i)).1) co P mt iso un full (by omega)
      (fun j=>by have h:=hρ j;omega) (by omega) (by omega) L γ D hL
    exact axisTwo_pair_ray_envelope (mul_nonneg (by positivity)
      (compact_axis_gain_nonneg (qK K) J H (ρ j₀))) hg (hW 0 U) (hW 1 U) hG Gd

end
end SuperPolyChar2.Part64
#print axioms SuperPolyChar2.Part64.axisTwo_pair_uniform
