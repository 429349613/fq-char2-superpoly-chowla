import SuperPolyChar2.Part63CompactAxisFrobenius
import SuperPolyChar2.Part63CompactAxisMarkers
import SuperPolyChar2.Part63CompactAxisSquare

/-!
# The actual compact long-axis signed sum over all derivative fibres

Count exceptional rows on the full U-layer. The analytic estimate on
good rows is for the original two Möbius coefficients, including both
short divisor-tag sums. The only common envelopes left are pointwise
bounds on the frozen factors and the short tag lists.
-/
namespace SuperPolyChar2.Part63
open Polynomial Finset Char2Chowla.Part27a1 Part32a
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

/-- Exact two-squarefull + cross-collision cardinality budget. -/
def compactAxisPairBadCount (q k b t u H : ℕ) : ℕ :=
  2*((k+1)*q^(k+b-H/3)) + ((t+(b+t+k))/u)*q^(k-u)

/-- One ordered unequal-Q pair, restoring every derivative fibre,
including all exceptional supported ones. W and G are pointwise
coefficient budgets, not assumptions on any signed sum. -/
theorem compact_axis_uniform_pair (j₀ : Fin J) (hinj : Function.Injective ρ)
    (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t) (hne : Q 0 ≠ Q 1)
    (hM : IsMonicOfDegree M l) (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (hh : h.degree < ((2*s.natDegree+t+l+a:ℕ):WithBot ℕ))
    (hm : r+2*m = a+1) (hk : r+a = 2*k+1)
    (hρ : ∀ i, 6*H+2 ≤ ρ i ∧ 3*ρ i < m ∧ ρ i < r)
    (ht : (∑ i, ρ i) = 2*s.natDegree+t+r+v)
    (hb : s.natDegree ≤ H/3) (hH : 1 ≤ H) (hv : 6*H+2 ≤ v)
    (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (hTag : ∀ F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F)
    (hL : ∀ E ∈ L M, E.Monic ∧ 2*E.natDegree ≤ H)
    {W G : ℝ}
    (hW : ∀ U : MonicDegK K k, compactAxisCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0 →
      ∀ i, ‖compactAxisFrozen ρ β s (Q i) h M π a U‖ ≤ W)
    (hG : (∑ E ∈ L M, ‖γ M E‖) ≤ G) :
    |∑ U : MonicDegK K k, compactAxisCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U| ≤
      (qK K:ℝ)^a * (W^2*G^2 * (compactAxisGain (qK K) J H (ρ j₀) +
        (compactAxisPairBadCount (qK K) k s.natDegree t (ρ j₀) H : ℝ) / (qK K:ℝ)^k)) := by
  have hj := hρ j₀
  have hbad := compact_axis_cross_bad_bound j₀ β tag hs hQ hne hM hπ hi hh hm hk
    (H:=H) (fun i => by have := hρ i; omega) ht hb (by omega) (by omega)
  have hg := compact_axis_gain_nonneg (qK K) J H (ρ j₀)
  have hγ : 0 ≤ ∑ E ∈ L M, ‖γ M E‖ := sum_nonneg fun _ _ => norm_nonneg _
  refine compact_axis_cross_sum_bound (m:=m) _ (compactAxisCrossBad ρ β tag s Q h M π a m k H j₀)
    (by positivity) hg (by omega) hbad ?_ ?_
  · intro U hn
    exact (compact_axis_plain_ray (ρ:=ρ) (β:=β) (s:=s) (h:=h) (π:=π) Q a m U L γ hTag).trans
      (compact_axis_ray_envelope (A:=(qK K:ℝ)^m) (norm_nonneg _) (norm_nonneg _) hγ
        (by positivity) (hW U hn 0) (hW U hn 1) hG)
  · intro U hn hgood
    obtain ⟨P,hmark,hiso,hunit,hfull⟩ := compact_axis_good_row_markers j₀ hs hQ hM hπ hi
      hh hm hk (H:=H) (fun i => by have := hρ i; omega) hn hgood
    have hp := compact_axis_good_ray j₀ hinj hM hs hQ hπ hi hm hk (by omega) hH hh hn
      P hmark hiso hunit hfull (by omega) (fun j => by have := hρ j; omega) (by omega)
      (by omega) L γ hTag hL
    exact hp.trans (compact_axis_ray_envelope (A:=(qK K:ℝ)^m * compactAxisGain (qK K) J H (ρ j₀))
      (norm_nonneg _) (norm_nonneg _) hγ (by positivity) (hW U hn 0) (hW U hn 1) hG)

/-- An elementary exponent conversion with the full 2J+1-bin root,
including the constant from the binary differences. -/
theorem compact_axis_gain_power {q J H D u : ℕ} (hq : 2 ≤ q)
    (hH : (D+1)*8^(2*J+1) ≤ H) (hu : 2*H ≤ u) :
    compactAxisGain q J H u ≤ ((q:ℝ)^D)⁻¹ := by
  let L := 8^(2*J+1)
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hqp : (0:ℝ) < q := by linarith
  have hL : 0 < L := by unfold L; positivity
  have hLe : (2:ℝ)^(3*(2*J+1)) = (L:ℝ) := by
    rw [pow_mul]
    unfold L
    norm_num
  have hLq : (L:ℝ)+1 ≤ (q:ℝ)^L := by
    exact_mod_cast (show L+1 ≤ q^L from Nat.le_trans Nat.lt_two_pow_self
      (Nat.pow_le_pow_left hq _))
  have hLn : 0 ≤ (L:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hL)
  have hsq : (q:ℝ)^H ≤ Real.sqrt ((q:ℝ)^u) := by
    rw [Real.le_sqrt (by positivity) (by positivity),←pow_mul,mul_comm H 2]
    exact pow_le_pow_right₀ hq' hu
  unfold compactAxisGain
  rw [hLe]
  apply (Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity)
    (by positivity : (0:ℝ)<(L:ℝ))).mpr
  rw [Real.rpow_natCast,inv_pow,←pow_mul]
  calc
    _ ≤ 2/(q:ℝ)^H + ((L:ℝ)-1)*((q:ℝ)^H)⁻¹ :=
      add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq) le_rfl
    _ = ((L:ℝ)+1)/(q:ℝ)^H := by ring
    _ ≤ (q:ℝ)^L/(q:ℝ)^H := div_le_div_of_nonneg_right hLq (by positivity)
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity),←div_eq_inv_mul,le_div_iff₀ (by positivity),←pow_add]
      refine pow_le_pow_right₀ hq' ?_
      rw [add_mul,one_mul] at hH
      rw [add_comm]
      exact hH

/-- After summing the actual U layer, absorb both exceptional costs and
the multi-bin root into q^(-D). This makes no assertion about W or G. -/
theorem compact_axis_pair_exponential {q J H D u n k b t : ℕ}
    (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : k ≤ n) (hb : b ≤ n) (ht : t ≤ n)
    (hH : (2*D+1)*8^(2*J+1) ≤ H) (hu : 2*H ≤ u)
    (huk : u ≤ k) (hbH : b+2*D ≤ H/3) (hpoly : 8*n ≤ q^D) :
    compactAxisGain q J H u + (compactAxisPairBadCount q k b t u H:ℝ)/(q:ℝ)^k ≤
      ((q:ℝ)^D)⁻¹ := by
  have hp₀ : q^(k+b-H/3)*q^(2*D) ≤ q^k := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hp₁ : q^(k-u)*q^(2*D) ≤ q^k := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hbad : compactAxisPairBadCount q k b t u H*q^(2*D) ≤
      (2*(k+1)+(t+(b+t+k))) * q^k := by
    unfold compactAxisPairBadCount
    rw [add_mul,add_mul (2*(k+1)) (t+(b+t+k)),←mul_assoc 2 (k+1),
      mul_assoc (2*(k+1)),mul_assoc ((t+(b+t+k))/u)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hp₀)
      (Nat.mul_le_mul (Nat.div_le_self ..) hp₁)
  have hn' : q^k + compactAxisPairBadCount q k b t u H*q^(2*D) ≤ q^D*q^k := by
    refine (Nat.add_le_add_left hbad (q^k)).trans ?_
    rw [add_comm,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hh : (q:ℝ)^k+(compactAxisPairBadCount q k b t u H:ℝ)*(q:ℝ)^(2*D) ≤
      (q:ℝ)^D*(q:ℝ)^k := by exact_mod_cast hn'
  refine (add_le_add (compact_axis_gain_power hq hH hu) le_rfl).trans ?_
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [mul_comm 2 D,pow_mul] at hh ⊢
  field_simp
  linarith only [hh]

/-- A single choice before the axis schedule, uniform in all degrees,
all rows, the moving target, and even in q. For L=8^(2J+1) one can take
R=64 J² L. No factor of J, L or q is hidden inside a growth hypothesis. -/
theorem compact_axis_pair_params {J : ℕ} (hJ : 0 < J) :
    ∃ R : ℕ, 0 < R ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℕ, 2 ≤ q →
    ∃ v H D : ℕ, J*v ≤ n ∧ 1 ≤ H ∧ 6*H+2 ≤ v ∧ 1 ≤ D ∧ n ≤ R*D ∧ 8*n ≤ q^D ∧
      (2*D+1)*8^(2*J+1) ≤ H ∧ (Nat.clog 2 n)^2+2*D ≤ H/3 ∧
      ∀ r d u : ℕ, 16*n/J ≤ r → d+r+v < 2*(J*u) → 6*H+2 ≤ u ∧ 4*n ≤ q^u := by
  let L := 8^(2*J+1)
  let R₀ := 32*J^2*L
  have hL : 8 ≤ L := Nat.pow_le_pow_right (by decide : 0 < 8)
    (show 1 ≤ 2*J+1 by omega)
  have hR₀ : 0 < R₀ := by unfold R₀; positivity
  refine ⟨2*R₀,by positivity,2^(10+16*R₀),?_⟩
  intro n hn q hq
  let u := Nat.clog 2 n
  let D := n/R₀
  let H := (4*L)*D
  let v := (8*J)*H
  have hlog : 10+16*R₀ ≤ u :=
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.log_le_clog _ _)
  have hsq : 8*u^2 ≤ D := compact_axis_square_cut (J:=16*R₀) (by positivity) hn
    (b:=u^2) le_rfl (by rw [Nat.mul_div_mul_left n R₀ (by decide : 0 < 16)])
  have hu : 1 ≤ u := by omega
  have hu₂ : u ≤ u^2 := by simpa [sq] using (Nat.mul_le_mul_left u hu)
  have hD : 1 ≤ D := by omega
  have hH : 8*D ≤ H := Nat.mul_le_mul_right D (by omega)
  have hv : 8*H ≤ v := Nat.mul_le_mul_right H (by omega)
  have hJv : J*v ≤ n := by
    calc
      _ = R₀*D := by unfold v H R₀; ring
      _ ≤ n := Nat.mul_div_le n R₀
  have hR : n ≤ 2*R₀*D := by
    have hlt : n < R₀*(D+1) := Nat.lt_mul_div_succ n hR₀
    refine hlt.le.trans ((Nat.mul_le_mul_left R₀ (show D+1 ≤ 2*D by omega)).trans ?_)
    exact le_of_eq (by ring)
  have hpow : 8*n ≤ q^D := by
    have hp : n ≤ q^u :=
      (Nat.le_pow_clog (by decide : 1 < 2) n).trans (Nat.pow_le_pow_left hq _)
    have h8 : 8 ≤ q^3 := Nat.pow_le_pow_left hq 3
    refine (Nat.mul_le_mul h8 hp).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨v,H,D,hJv,by omega,by omega,hD,hR,hpow,?_,?_,?_⟩
  · change (2*D+1)*L ≤ 4*L*D
    exact (Nat.mul_le_mul_right L (show 2*D+1 ≤ 4*D by omega)).trans (by exact le_of_eq (by ring))
  · change u^2+2*D ≤ H/3
    omega
  · intro r d w hr hd
    have hvr : 16*v ≤ r := by
      apply le_trans _ hr
      rw [Nat.le_div_iff_mul_le hJ,mul_assoc,Nat.mul_comm v]
      exact Nat.mul_le_mul_left _ hJv
    have h₂ : 2*(J*(6*H+2)) ≤ 16*v := by
      apply le_trans (Nat.mul_le_mul_left 2
        (Nat.mul_le_mul_left J (show 6*H+2 ≤ 8*H by omega)))
      change 2*(J*(8*H)) ≤ 16*(8*J*H)
      have he : 2*(J*(8*H)) = 2*(8*J*H) := by ring
      rw [he]
      exact Nat.mul_le_mul_right _ (by decide)
    have hw : 6*H+2 < w := Nat.lt_of_mul_lt_mul_left
      (Nat.lt_of_mul_lt_mul_left (show 2*(J*(6*H+2)) < 2*(J*w) by omega))
    exact ⟨hw.le,(show 4*n ≤ 8*n by omega).trans
      (hpow.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩

/-- Form used by the actual outer Cauchy sum. The schedule from
compact_axis_pair_params and the selected axis window are the only
size inputs. -/
theorem compact_axis_scheduled_pair {D d n : ℕ} (j₀ : Fin J) (hinj : Function.Injective ρ)
    (hs : s.Monic) (hQ : ∀ i, IsMonicOfDegree (Q i) t) (hne : Q 0 ≠ Q 1)
    (hM : IsMonicOfDegree M l) (hπ : IsMonicOfDegree π r) (hi : Irreducible π)
    (hh : h.degree < (n:WithBot ℕ)) (hn : 2 ≤ n) (hd : 2*s.natDegree+t=d)
    (hn' : d+l+a=n) (hb : s.natDegree ≤ (Nat.clog 2 n)^2)
    (hm : r+2*m=a+1) (hk : r+a=2*k+1)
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
    (hW : ∀ U : MonicDegK K k, compactAxisCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U ≠ 0 →
      ∀ i, ‖compactAxisFrozen ρ β s (Q i) h M π a U‖ ≤ W)
    (hG : (∑ E ∈ L M, ‖γ M E‖) ≤ G) :
    |∑ U : MonicDegK K k, compactAxisCrossRay ρ β tag s (Q 0) (Q 1) h M π a m U| ≤
      (qK K:ℝ)^a * (W^2*G^2 * ((qK K:ℝ)^D)⁻¹) := by
  have ht' : (∑ i, ρ i) = 2*s.natDegree+t+r+v := by rw [hd]; exact ht
  have hρ' (i) := (hsch r d (ρ i) hz (hρ i).1).1
  have hfull (i) : 6*H+2 ≤ ρ i ∧ 3*ρ i < m ∧ ρ i < r := by
    have hy := hρ i
    exact ⟨hρ' i,hy.2.1,by omega⟩
  have hhh : h.degree < ((2*s.natDegree+t+l+a:ℕ):WithBot ℕ) := by
    rw [hd,hn']
    exact hh
  have hx := compact_axis_uniform_pair j₀ hinj hs hQ hne hM hπ hi hhh hm hk hfull ht'
    (by omega) hH hv L γ hTag hL hW hG
  have hj := hfull j₀
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  apply hx.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact compact_axis_pair_exponential hq hn (by omega) (by omega) (by omega) hD
    (by omega) (by omega) (by omega) hpoly

end
end SuperPolyChar2.Part63
#print axioms SuperPolyChar2.Part63.compact_axis_cross_sum_bound
#print axioms SuperPolyChar2.Part63.compact_axis_ray_envelope
#print axioms SuperPolyChar2.Part63.compact_axis_uniform_pair
#print axioms SuperPolyChar2.Part63.compact_axis_gain_power
#print axioms SuperPolyChar2.Part63.compact_axis_pair_exponential
#print axioms SuperPolyChar2.Part63.compact_axis_pair_params
#print axioms SuperPolyChar2.Part63.compact_axis_scheduled_pair
