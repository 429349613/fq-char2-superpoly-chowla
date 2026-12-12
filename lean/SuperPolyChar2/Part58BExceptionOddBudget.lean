import SuperPolyChar2.Part58BExceptionSmallRows
import SuperPolyChar2.Part58BExceptionCommonScreens

/-! # The leading odd-coordinate bits and the zero first Wronskian -/
namespace SuperPolyChar2.Part58BExceptions
open Polynomial Finset Filter Part58 Part58BExceptionWronskian Part58BExceptionSmallRows
open Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 600000

private abbrev F := ZMod 2
private abbrev Quad := R × R × R × R

private def weak (m : ℕ) (a : R) : Prop :=
  W 1 a ∈ degreeLT F (m/2 - m/40000)

private def badParameter (H b d : R) (m : ℕ) : Finset R :=
  (layer F true m).filter (fun u => weak m u ∨ W d (base H b d+d*u)=0)

private theorem bad_parameter_bound {H b d : R} (dm : d.Monic) (m : ℕ) :
    (badParameter H b d m).card ≤ 2*2^(m - m/40000) := by
  unfold badParameter
  rw [filter_or]
  have w := odd_low_card (K:=F) (m:=m) (t:=m/2-m/40000)
  have z := zero_wronskian_card (K:=F) (m:=m) (a₀:=base H b d) dm.ne_zero
  have L : m/40000 ≤ m/2 := Nat.div_le_div_left (by decide : (2:ℕ) ≤ 40000) (by decide : (0:ℕ)<2)
  have A : m/2-m/40000+(m-m/2)=m-m/40000 := by omega
  simp only [qK,F,ZMod.card,A] at w
  simp only [qK,F,ZMod.card] at z
  change ((layer F true m).filter (weak m)).card ≤ 2^(m-m/40000) at w
  calc
    _ ≤ ((layer F true m).filter (weak m)).card +
        ((layer F true m).filter (fun u => W d (base H b d+d*u)=0)).card :=
      card_union_le _ _
    _ ≤ 2^(m-m/40000)+2^(m-m/40000) := Nat.add_le_add w
      (z.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    _ = _ := by omega

def oddRows (H : R) (n i j : ℕ) : Finset Quad :=
  if 1000*(i+j) ≤ 969*n then
    ((layer F true (n-i)) ×ˢ (layer F true i) ×ˢ (layer F true (n-j)) ×ˢ
      (layer F true j)).filter fun (a,b,c,d) =>
        a*b+H=c*d ∧ IsCoprime b d ∧ (weak (n-i-j) (a /ₘ d) ∨ W d a=0)
  else ∅

theorem odd_rows_card (H : R) {n i j : ℕ} (room : 1000*(i+j) ≤ 969*n) :
    (oddRows H n i j).card ≤ 2*2^(n-(n-i-j)/40000) := by
  let m := n-i-j
  let C := (layer F true i).sigma (fun b => (layer F true j).sigma (fun d => badParameter H b d m))
  let decode : ((b : R) × ((_d : R) × R)) → Quad := fun ⟨b,d,u⟩ =>
    let a := base H b d + d*u
    (a,b,(a*b+H) /ₘ d,d)
  have inc : oddRows H n i j ⊆ C.image decode := by
    rintro ⟨a,b,c,d⟩ ht
    rw [oddRows,ite_eq_left room] at ht
    obtain ⟨hm,he,co,hs⟩ := mem_filter.mp ht
    simp only [mem_product] at hm
    have hma : a ∈ layer F true (j+m) := by
      rw [show j+m=n-i by dsimp [m]; omega]
      exact hm.1
    obtain ⟨_,hu,ha,hc⟩ := canonical_parameter hma hm.2.2.2 co he
    refine mem_image.mpr ⟨⟨b,d,a /ₘ d⟩,mem_sigma.mpr ⟨hm.2.1,
      mem_sigma.mpr ⟨hm.2.2.2,mem_filter.mpr ⟨hu,?_⟩⟩⟩,?_⟩
    · simpa only [ha] using hs
    · simp only [decode,ha,hc]
  calc
    _ ≤ C.card := (card_le_card inc).trans card_image_le
    _ = ∑ b ∈ layer F true i, ∑ d ∈ layer F true j, (badParameter H b d m).card := by
      simp only [C,card_sigma]
    _ ≤ ∑ _b ∈ layer F true i, ∑ _d ∈ layer F true j, (2*2^(m-m/40000)) := by
      apply sum_le_sum; intro b _
      exact sum_le_sum (fun d hd => bad_parameter_bound (mem_top.mp hd).1 m)
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,card_layer,F,qK,ZMod.card,Nat.cast_id]
      calc
        _ = 2 * (2^i*2^j*2^(m-m/40000)) := by ring
        _ = _ := by
          rw [←pow_add,←pow_add]
          congr 2
          dsimp [m]
          omega

theorem weighted_odd_rows (H : R) :
    Tendsto (fun n : ℕ => blockMass (fun N i j => ((oddRows H N i j).card : ℝ)) n / (2:ℝ)^n)
      atTop (𝓝 0) := by
  let ρ := (2:ℝ)^(-31/40000000:ℝ)
  have r0 : 0 ≤ ρ := by unfold ρ; positivity
  have r1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  apply weighted_exception_budget (C:=4) r0 r1 0 (fun n i j => Nat.cast_nonneg _)
  filter_upwards with n i _ j _
  simp only [pow_zero,mul_one]
  by_cases hr : 1000*(i+j) ≤ 969*n
  · have B := odd_rows_card H hr
    let m := n-i-j
    have f1 : (31:ℝ)*n/40000000 - 1 ≤ ((m/40000:ℕ):ℝ) := by
      have e : 31*n ≤ 40000000*(m/40000)+40000000 := by dsimp [m]; omega
      have e' : (31:ℝ)*n ≤ 40000000*((m/40000:ℕ):ℝ)+40000000 := by exact_mod_cast e
      linarith
    have f2 : (m/40000:ℕ)≤n := by dsimp [m]; omega
    calc
      _ ≤ 2*(2:ℝ)^(n-(m/40000:ℕ))/(2:ℝ)^n :=
        div_le_div_of_nonneg_right (by exact_mod_cast B) (by positivity)
      _ = 2*(2:ℝ)^(-((m/40000:ℕ):ℝ)) := by
        rw [mul_div_assoc,←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_sub (by norm_num)]
        rw [Nat.cast_sub f2,sub_sub_cancel_left]
      _ ≤ 2*(2:ℝ)^(1-31*(n:ℝ)/40000000) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by norm_num)
      _ = _ := by
        rw [show (1:ℝ)-31*(n:ℝ)/40000000=1+(-31/40000000)*(n:ℝ) by ring,
          Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one,←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
        ring
  · simp [oddRows,hr,r0]

end
end SuperPolyChar2.Part58BExceptions
#print axioms SuperPolyChar2.Part58BExceptions.weighted_odd_rows
