import SuperPolyChar2.Part64AxisOneFrobenius
import SuperPolyChar2.Part63CompactAxisUniformPair
import SuperPolyChar2.Part64AxisOneMarkers
import SuperPolyChar2.Part63CompactAxisSquare

/-!
# The actual compact long-axis signed sum over all derivative fibres

Count exceptional rows on the full U-layer. The analytic estimate on
good rows is for the original two Möbius coefficients, including both
short divisor-tag sums. The only common envelopes left are pointwise
bounds on the frozen factors and the short tag lists.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Part32a Part63
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K] {k m a : ℕ}

private theorem compact_axis_cross_sum_bound
    (X : MonicDegK K k → ℝ) (B : Finset (MonicDegK K k))
    {A gain : ℝ} {R : ℕ} (hA : 0 ≤ A) (hg : 0 ≤ gain)
    (ha : k+m=a)
    (hbad : B.card ≤ R)
    (hplain : ∀ U, X U ≠ 0 → |X U| ≤ A*(qK K:ℝ)^m)
    (hgood : ∀ U, X U ≠ 0 → U ∉ B → |X U| ≤ A*((qK K:ℝ)^m*gain)) :
    |∑ U, X U| ≤ (qK K:ℝ)^a * (A * (gain+(R:ℝ)/(qK K:ℝ)^k)) := by
  let z := A*(qK K:ℝ)^m
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have hz : 0 ≤ z := by unfold z; positivity
  calc
    _ ≤ ∑ U, |X U| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ U, (z*gain + if U ∈ B then z else 0) := by
      refine sum_le_sum fun U _ => ?_
      by_cases hx : X U = 0
      · rw [hx,abs_zero]
        split <;> positivity
      by_cases hU : U ∈ B
      · rw [ite_eq_left hU]
        exact (hplain U hx).trans (le_add_of_nonneg_left (mul_nonneg hz hg))
      · rw [ite_eq_right hU,add_zero]
        simpa only [z,mul_assoc] using hgood U hx hU
    _ = (qK K:ℝ)^k*(z*gain)+(B.card:ℝ)*z := by
      rw [sum_add_distrib,←sum_filter]
      simp [card_monicDegK]
    _ ≤ (qK K:ℝ)^k*(z*gain)+(R:ℝ)*z := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hbad) hz)
    _ = _ := by
      rw [←ha,pow_add]
      unfold z
      field_simp

variable [CharP K 2] {π s h M : K[X]} {Q : Fin 2 → K[X]}
  {J l t r v H : ℕ} {ρ : Fin J → ℕ} {β : K[X] → ℂ} {tag : K[X] → K[X] → ℂ}

private theorem compact_axis_ray_envelope {A W G w₀ w₁ g : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hg : 0 ≤ g) (ha : 0 ≤ A)
    (h₀ : w₀ ≤ W) (h₁ : w₁ ≤ W) (hG : g ≤ G) :
    w₀*w₁*(g^2*A) ≤ W^2*G^2*A := by
  rw [←mul_assoc]
  have hh : w₀*w₁ ≤ W^2 := by
    rw [sq]
    exact mul_le_mul h₀ h₁ hw₁ (hw₀.trans h₀)
  exact mul_le_mul_of_nonneg_right (mul_le_mul hh (pow_le_pow_left₀ hg hG _)
    (sq_nonneg _) (sq_nonneg _)) ha

/-- One ordered unequal-Q pair, restoring every derivative fibre,
including all exceptional supported ones. W and G are pointwise
coefficient budgets, not assumptions on any signed sum. -/
theorem axisOne_uniform_pair (j₀ : Fin J) (hinj : Function.Injective ρ)
    (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t) (hne : Q 0 ≠ Q 1)
    (hM : IsMonicOfDegree M l) (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (hh : IsMonicOfDegree h (2*s.natDegree+t+l+a+1))
    (hm : r+2*m = a) (hk : r+a = 2*k)
    (hρ : ∀ i, 6*H+2 ≤ ρ i ∧ 3*ρ i < m ∧ ρ i < r)
    (ht : (∑ i, ρ i) = 2*s.natDegree+t+r+v)
    (hb : s.natDegree ≤ H/3) (hH : 1 ≤ H) (hv : 6*H+2 ≤ v)
    (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (hTag : ∀ F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F)
    (hL : ∀ E ∈ L M, E.Monic ∧ 2*E.natDegree ≤ H)
    {W G : ℝ}
    (hW : ∀ U : MonicDegK K k, axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0 →
      ∀ i, ‖axisOneFrozen ρ β s (Q i) h M π a U‖ ≤ W)
    (hG : (∑ E ∈ L M, ‖γ M E‖) ≤ G) :
    |∑ U : MonicDegK K k, axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U| ≤
      (qK K:ℝ)^a * (W^2*G^2 * (compactAxisGain (qK K) J H (ρ j₀) +
        (compactAxisPairBadCount (qK K) k s.natDegree t (ρ j₀) H : ℝ) / (qK K:ℝ)^k)) := by
  have hj := hρ j₀
  have hbad := axisOne_cross_bad_bound j₀ β tag hs hQ hne hM hπ hi hh hm hk
    (H:=H) (fun i => by have := hρ i; omega) ht hb (by omega) (by omega)
  have hg := compact_axis_gain_nonneg (qK K) J H (ρ j₀)
  have hγ : 0 ≤ ∑ E ∈ L M, ‖γ M E‖ := sum_nonneg fun _ _ => norm_nonneg _
  refine compact_axis_cross_sum_bound (m:=m) _ (axisOneCrossBad ρ β tag s Q h M π a m k H j₀)
    (by positivity) hg (by omega) hbad ?_ ?_
  · intro U hn
    exact (axisOne_plain_ray (ρ:=ρ) (β:=β) (s:=s) (h:=h) (π:=π) Q a m U L γ hTag).trans
      (compact_axis_ray_envelope (A:=(qK K:ℝ)^m) (norm_nonneg _) (norm_nonneg _) hγ
        (by positivity) (hW U hn 0) (hW U hn 1) hG)
  · intro U hn hgood
    obtain ⟨P,hmark,hiso,hunit,hfull⟩ := axisOne_good_row_markers j₀ hs hQ hM hπ hi
      hh hm hk (H:=H) (fun i => by have := hρ i; omega) hn hgood
    have hp := axisOne_good_ray j₀ hinj hM hs hQ hπ hi hm hk (by omega) hH hh hn
      P hmark hiso hunit hfull (by omega) (fun j => by have := hρ j; omega) (by omega)
      (by omega) L γ hTag hL
    exact hp.trans (compact_axis_ray_envelope (A:=(qK K:ℝ)^m * compactAxisGain (qK K) J H (ρ j₀))
      (norm_nonneg _) (norm_nonneg _) hγ (by positivity) (hW U hn 0) (hW U hn 1) hG)

/-- An elementary exponent conversion with the full 2J+1-bin root,
including the constant from the binary differences. -/
theorem axisOne_scheduled_pair {D d n : ℕ} (j₀ : Fin J) (hinj : Function.Injective ρ)
    (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t) (hne : Q 0 ≠ Q 1)
    (hM : IsMonicOfDegree M l) (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (hh : IsMonicOfDegree h (n+2)) (hn : 2 ≤ n) (hd : 2*s.natDegree+t=d)
    (hn' : d+l+a=n+1) (hb : s.natDegree ≤ (Nat.clog 2 n)^2)
    (hm : r+2*m=a) (hk : r+a=2*k)
    (hz : 16*n/J ≤ r)
    (hρ : ∀ i, d+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r)
    (ht : (∑ i, ρ i) = d+r+v)
    (hH : 1 ≤ H) (hv : 6*H+2 ≤ v) (hpoly : 8*n ≤ qK K^D)
    (hD : (2*D+1)*8^(2*J+1) ≤ H)
    (hbH : (Nat.clog 2 n)^2+2*D ≤ H/3)
    (hsch : ∀ r d u : ℕ, 16*n/J ≤ r → d+r+v < 2*(J*u) → 6*H+2 ≤ u ∧ 4*n ≤ qK K^u)
    (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (hTag : ∀ F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F)
    (hL : ∀ E ∈ L M, E.Monic ∧ 2*E.natDegree ≤ H)
    {W G : ℝ}
    (hW : ∀ U : MonicDegK K k, axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0 →
      ∀ i, ‖axisOneFrozen ρ β s (Q i) h M π a U‖ ≤ W)
    (hG : (∑ E ∈ L M, ‖γ M E‖) ≤ G) :
    |∑ U : MonicDegK K k, axisOneCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U| ≤
      (qK K:ℝ)^a * (W^2*G^2 * ((qK K:ℝ)^D)⁻¹) := by
  have ht' : (∑ i, ρ i) = 2*s.natDegree+t+r+v := by rw [hd]; exact ht
  have hρ' (i) := (hsch r d (ρ i) hz (hρ i).1).1
  have hfull (i) : 6*H+2 ≤ ρ i ∧ 3*ρ i < m ∧ ρ i < r := by
    have hy := hρ i
    exact ⟨hρ' i,hy.2.1,by omega⟩
  have hhh : IsMonicOfDegree h (2*s.natDegree+t+l+a+1) := by
    rwa [show 2*s.natDegree+t+l+a+1=n+2 by omega]
  have hx := axisOne_uniform_pair j₀ hinj hs hQ hne hM hπ hi hhh hm hk hfull ht'
    (by omega) hH hv L γ hTag hL hW hG
  have hj := hfull j₀
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  apply hx.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact compact_axis_pair_exponential hq hn (by omega) (by omega) (by omega) hD
    (by omega) (by omega) (by omega) hpoly

end
end SuperPolyChar2.Part64
