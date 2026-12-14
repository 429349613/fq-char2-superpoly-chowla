import SuperPolyChar2.Part64AxisOneUniformPair
import SuperPolyChar2.Part63CompactAxisOuter
import SuperPolyChar2.Part63CompactAxisCross
import SuperPolyChar2.Part63CompactAxisAbsorb

/-!
# Restore all true ordered distinct Q pairs in orientation one
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B Char2Chowla.Part27a3A Char2Chowla.Part27b2A
open Part32a Part34 Part36b1b Part63
open scoped Classical
noncomputable section
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {s Q h M π : K[X]} {d l a J k r m n v H D C z : ℕ} {ρ : Fin J → ℕ}
private theorem compact_axis_pair_sum_le {ι : Type*} [DecidableEq ι] (R : Finset ι)
    (f : ι → ι → ℝ) {N B V : ℝ} (hN : 0 < N) (hR : (R.card:ℝ) = N)
    (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hf : ∀ i ∈ R, ∀ j ∈ R.erase i, f i j ≤ B) :
    (∑ i ∈ R, ∑ j ∈ R.erase i, f i j / (V*N)) ≤ N/V*B := by
  have hu : (∑ i ∈ R, ∑ j ∈ R.erase i, f i j) ≤ N * (N * B) := by
    have hlt (i) (hi : i ∈ R) : (∑ j ∈ R.erase i, f i j) ≤ N*B := by
      refine (sum_le_sum (hf i hi)).trans ?_
      rw [sum_const,nsmul_eq_mul,← hR]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset i R))) hB
    refine (sum_le_sum hlt).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,hR]
  simp_rw [← sum_div]
  refine (div_le_div_of_nonneg_right hu (mul_nonneg hV hN.le)).trans_eq ?_
  rw [mul_comm V, mul_div_mul_left _ _ hN.ne',div_mul_eq_mul_div]

/-- Outer estimate for the signed sum over ordered unequal pairs. The
bound is one-sided in the pair mass; no positive definiteness required. -/
theorem axisOne_outer_bound (ρ : Fin J → ℕ) (S : Finset ℕ) (d l a r k m : ℕ)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ) (h : K[X])
    (ht : ∀ b ∈ S, 2*b+l ≤ d) (hr : 0 < r) {B : ℝ} (hB : 0 ≤ B)
    (hpair : ∀ b ∈ S, ∀ (s : MonicDegK K b) (M : MonicDegK K l)
      (u : degreeLT K l), ∀ π ∈ monicIrredFinsetK K r,
      ∀ Q₀ ∈ compactQClass M u (d-2*b), ∀ Q₁ ∈ (compactQClass M u (d-2*b)).erase Q₀,
        (∑ U : MonicDegK K k,
          axisOneCrossRay ρ β tag s.val Q₀.val Q₁.val h M.val π a m U)
          ≤ (qK K:ℝ)^a * B) :
    axisOneOffDiagonal ρ S d l a r k m β tag h ≤ 2 * B := by
  have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (compact_axis_block_mass K S d l a r ht hr).2 hB)
  rw [axisOneOffDiagonal,compactAxisBlocks,sum_sigma,sum_mul]
  refine sum_le_sum fun b hb => ?_
  rw [sum_product,sum_mul]
  refine sum_le_sum fun s _ => ?_
  rw [sum_product,sum_mul]
  refine sum_le_sum fun M _ => ?_
  rw [sum_product]
  simp only [sum_product]
  have hb' := ht b hb
  have hQ (u : degreeLT K l) : ((compactQClass M u (d-2*b)).card:ℝ) =
        (qK K:ℝ)^(d-2*b-l) := by
    rw [compact_Q_class_card M u (by omega),Nat.cast_pow]
  rw [sum_const,card_univ,card_monicDegK,nsmul_eq_mul,Nat.cast_pow]
  simp only [mul_sum,sum_mul]
  refine sum_le_sum fun u _ => sum_le_sum fun π hπ => ?_
  let R := compactQClass M u (d-2*b)
  let f := fun Q₀ Q₁ : MonicDegK K (d-2*b) =>
    ∑ U : MonicDegK K k, axisOneCrossRay ρ β tag s.val Q₀.val Q₁.val h M.val π a m U
  refine (compact_axis_pair_sum_le R f (pow_pos hq _) (hQ u)
    (mul_nonneg (pow_nonneg hq.le a) hB)
    (show 0 ≤ (qK K:ℝ)^(d+l+a) * (Iq K r:ℝ) by positivity) (hpair b hb s M u π hπ)).trans_eq ?_
  unfold compactBlockWeight
  ring

/-- Every frozen coefficient is bounded uniformly even off support.
The principal reciprocal is only used after the density lower bound. -/
theorem axisOne_frozen_norm_le (β : K[X] → ℂ) (U : MonicDegK K k)
    (hs : s.Monic) (hQ : Q.Monic) (hM : IsMonicOfDegree M l)
    (hπ : IsMonicOfDegree π r) (hh : IsMonicOfDegree h (n+2))
    (hk : r+a = 2*k) (hr : r+2≤a) (hn : 4 ≤ n)
    (he : (s^2*Q).natDegree+l+a = n+1)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ n ∧ 4*n ≤ qK K^ρ i) :
    ‖axisOneFrozen ρ β s Q h M π a U‖ ≤ ‖β (s^2*Q)‖*(n:ℝ)^(3*J) := by
  have hd := ((hs.pow 2).mul hQ).ne_zero
  have hp := compact_axis_density_lower hd hn ρ (fun i =>
    ⟨(hρ i).1,(hρ i).2.1,(Nat.mul_le_mul_left _ (by omega : (s^2*Q).natDegree ≤ n)).trans
      (hρ i).2.2⟩)
  let p := compactWitnessDensity ρ (s^2*Q)
  have hp' : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have hpp : 1/p ≤ (n:ℝ)^(2*J) :=
    (div_le_iff₀ hp').mpr (by rw [mul_comm]; exact hp)
  unfold axisOneFrozen
  dsimp only
  split
  · rename_i hgate
    have hde : (s^2*Q).natDegree=2*s.natDegree+Q.natDegree := by
      rw [(hs.pow 2).natDegree_mul hQ,natDegree_pow]
    have hhe : IsMonicOfDegree h (2*s.natDegree+Q.natDegree+l+a+1) := by
      rwa [← hde,he]
    have he' := (axisOne_rebased_lift hs hQ hM hgate.2.1 hhe).2
    rw [hde] at he
    have hC := compact_axis_conductor_degree (a:=a+1) hs hQ hπ U (by omega) he'
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp',
      div_eq_mul_one_div,show 3*J=J+2*J by omega,pow_add,← mul_assoc]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hpp (by positivity)
      (by positivity)
    split
    · rw [norm_zero]; positivity
    · exact compact_axis_divisor_mass hC (fun i => (hρ i).1)
        (fun _ => (Nat.div_le_self _ _).trans (by omega)) _
  · rw [norm_zero]; positivity


theorem axisOne_signed_cross_bound (j₀ : Fin J) (hinj : Function.Injective ρ)
    (hh : IsMonicOfDegree h (n+2)) (hn : 4 ≤ n) (hn' : d+l+a=n+1)
    (hm : r+2*m=a) (hk : r+a=2*k) (hz : 16*n/J ≤ r)
    (hρ : ∀ i, 0 < ρ i ∧ d+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r)
    (ht : (∑ i, ρ i) = d+r+v)
    (hH : 1 ≤ H) (hv : 6*H+2 ≤ v) (hpoly : 8*n ≤ qK K^D)
    (hD : (2*D+1)*8^(2*J+1) ≤ H)
    (hbH : (Nat.clog 2 n)^2+2*D ≤ H/3)
    (hsch : ∀ r d u : ℕ, 16*n/J ≤ r → d+r+v < 2*(J*u) → 6*H+2 ≤ u ∧ 4*n ≤ qK K^u)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (hTag : ∀ M F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F)
    (hL : ∀ M, ∀ E ∈ L M, E.Monic ∧ E.natDegree ≤ z)
    (hβ : ∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C)
    (hγ : ∀ M, ∀ E ∈ L M,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C)
    {R t : ℝ} (hR : 0 < R) (ht' : (qK K:ℝ)^(z+1) ≤ t)
    (hτ : ∀ f : K[X], f.Monic → f.natDegree ≤ n → compactDivisorMass f ≤ R)
    (hshort : 2*z ≤ H) :
    let S := (range ((Nat.clog 2 n)^2+1)).filter fun b => 2*b+l ≤ d
    let W := R^C*(n:ℝ)^(3*J)
    let G := t*R^(2*C)
    compactAxisSignedCross ρ S d l a r β tag h ≤
      2*(W^2*G^2*((qK K:ℝ)^D)⁻¹) := by
  intro S W G
  have h0 := hρ j₀
  have hr : 0 < r := by omega
  have hrr : r+2≤a := by omega
  have hsize : z ≤ n := by
    have h' := (hsch r d _ hz h0.2.1).1
    omega
  have hρ' (i) : 0 < ρ i ∧ ρ i ≤ n ∧ 4*n ≤ qK K^ρ i := by
    have hi := hρ i
    exact ⟨hi.1,by omega,(hsch r d _ hz hi.2.1).2⟩
  rw [compactAxisSignedCross,axisOne_cross_identity ρ S d l β tag h hm hk]
  refine axisOne_outer_bound ρ S d l a r k m β tag h
    (fun b hb => (mem_filter.mp hb).2) hr (by positivity) ?_
  intro b hb s M u π hπ Q₀ _ Q₁ hQ
  have hb' := (mem_filter.mp hb).2
  have hbs : s.val.natDegree ≤ (Nat.clog 2 n)^2 := by
    rw [s.property.2]
    exact Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hb).1)
  have hd : 2*s.val.natDegree+(d-2*b) = d := by rw [s.property.2]; omega
  let Q : Fin 2 → K[X] := ![Q₀.val,Q₁.val]
  have hQm (i : Fin 2) : IsMonicOfDegree (Q i) (d-2*b) := by
    fin_cases i
    · exact ⟨Q₀.property.2,Q₀.property.1⟩
    · exact ⟨Q₁.property.2,Q₁.property.1⟩
  have hne : Q 0 ≠ Q 1 := fun he => (mem_erase.mp hQ).1 (Subtype.ext he.symm)
  have hM : IsMonicOfDegree M.val l := ⟨M.property.2,M.property.1⟩
  obtain ⟨hpm,hpd,hpi⟩ := mem_monicIrredFinsetK.mp hπ
  have hpm' : IsMonicOfDegree π r := ⟨hpd,hpm⟩
  have hG : (∑ E ∈ L M.val, ‖γ M.val E‖) ≤ G := by
    have hE (E) (hE : E ∈ L M.val) : compactDivisorMass E ≤ R :=
      hτ E (hL _ E hE).1 ((hL _ E hE).2.trans hsize)
    refine (compact_axis_short_tag_norm _ γ
      (hτ M.val M.property.1 (by rw [M.property.2]; omega)) hE (hγ M.val)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hcard := compact_axis_label_card (L M.val) (fun E hE => (hL _ E hE).2)
    exact (show ((L M.val).card:ℝ) ≤ (qK K:ℝ)^(z+1) by exact_mod_cast hcard).trans ht'
  have hW (U : MonicDegK K k) (i) :
      ‖axisOneFrozen ρ β s.val (Q i) h M.val π a U‖ ≤ W := by
    have hDg : (s.val^2*Q i).natDegree = d := by
      rw [(s.property.1.pow 2).natDegree_mul (hQm i).monic,natDegree_pow,(hQm i).natDegree_eq,hd]
    have hDm := (s.property.1.pow 2).mul (hQm i).monic
    refine (axisOne_frozen_norm_le β U s.property.1 (hQm i).monic hM hpm' hh
      hk hrr hn (by rwa [hDg]) hρ').trans ?_
    exact mul_le_mul_of_nonneg_right ((hβ ⟨_,hDm,hDg⟩).trans
      (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (hτ _ hDm (by omega)) _)) (by positivity)
  exact (le_abs_self _).trans (axisOne_scheduled_pair j₀ hinj s.property.1 hQm hne
    hM hpm' hpi hh (by omega) hd hn' hbs hm hk hz (fun i => (hρ i).2) ht
    hH hv hpoly hD hbH hsch L γ (hTag M.val) (fun E he =>
      ⟨(hL _ E he).1,(Nat.mul_le_mul_left _ (hL _ E he).2).trans hshort⟩)
    (fun U _ => hW U) hG)


end
end SuperPolyChar2.Part64
