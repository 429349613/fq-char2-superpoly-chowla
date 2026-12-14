import Mathlib.Tactic.ClearExcept
import SuperPolyChar2.Part63LowDiagonalEnd
import SuperPolyChar2.Part63LowDiagonalRateProof
import SuperPolyChar2.Part63LowDiagonalPowerScalar
import SuperPolyChar2.Part63CompactBrunLimit
import SuperPolyChar2.Part63CompactAxisSquareTail

/-! Uniform small-diagonal asymptotics, with r shifted by at most one
to enforce the physical parity. Only the exponentially decreasing
terms absorb the number of divisors of the moving h. -/
namespace SuperPolyChar2.Part63
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 650000 in
/-- Every true small-diagonal cell is O(n^-B), uniformly in all moving
nonzero shifts of degree below n, with no unproved arithmetic input. -/
theorem compactLow_cell_power (B : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], h ≠ 0 → h.degree < (n:WithBot ℕ) → ∀ i j : ℕ,
      100*i ≤ 11*n → 100*j ≤ 11*n →
      |moveCofactorCell n h i j / (qK K:ℝ)^n| * (n:ℝ)^B ≤ 1 := by
  let q : ℝ := qK K
  let P := 9+(B+2)*2
  have hq : 1<q := (by norm_num : (1:ℝ)<2).trans_le (qK_cast_ge_two (K:=K))
  have hq0 : 0<q := zero_lt_one.trans hq
  obtain ⟨Cq,hCq,hExact⟩ := compactLow_cell_explicit (K:=K)
  obtain ⟨C,hC,hShort⟩ := compactLow_short_rate_exp (K:=K)
  have hGateE := compactLow_eventually_poly_exp hq (by norm_num : (0:ℝ)<1/4000)
    (show 0 ≤ Cq*64 by positivity) B 4
  have hShortE := compactLow_eventually_poly_exp hq (by norm_num : (0:ℝ)<1/2048000) hC B 5
  have hClog := (compactBrun_clog_div 2).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/24000))
  filter_upwards [eventually_ge_atTop (20000:ℕ),eventually_ge_atTop (2^(2*P+1):ℕ),
    compactBrun_clog_atTop.eventually (eventually_ge_atTop 1),hClog,hGateE,hShortE]
    with n hn hHuge hCl ht hGateE hShortE
  intro h hh hd i j hi hj
  let a := n-i-j
  let b := (Nat.clog 2 n)^2
  let r := if (a+b)%2=1 then b else b+1
  let N : ℝ := (n:ℝ)+1
  have hN1 : 1 ≤ N := by unfold N; linarith [show (0:ℝ)≤n by positivity]
  have hnb : 24000*b ≤ n := by
    clear * - n b ht hn
    have ht' := (div_lt_iff₀ (by positivity : (0:ℝ)<n)).mp ht
    have hReal : 24000*(Nat.clog 2 n:ℝ)^2 ≤ (n:ℝ) := by linarith
    unfold b
    exact_mod_cast hReal
  have hrParity : (n-i-j+r)%2=1 := by
    unfold r a
    clear * - n i j b
    split_ifs <;> omega
  have hrb : b ≤ r ∧ r ≤ b+1 := by unfold r; clear * - a b; split_ifs <;> omega
  have hbPos : 0 < b := pow_pos (by exact hCl : 0 < Nat.clog 2 n) 2
  have hr : 0 < r := hbPos.trans_le hrb.1
  have hrn : 500*r ≤ n := by clear * - hrb hnb hn; omega
  have hr' : r ≤ n := by clear * - hrn; omega
  have hPnat : (n+1)^P ≤ qK K^b := compact_axis_clog_square_absorb (two_le_qK (K:=K)) hHuge
  have hob : 8*n ≤ qK K^r := by
    have hN2 : (n+1)^2 ≤ (n+1)^P := Nat.pow_le_pow_right (by positivity) (by unfold P; clear * - B; omega)
    have hN8 : 8*n ≤ (n+1)^2 := by
      have ht : 8 ≤ n+1 := by clear * - hn; omega
      exact (Nat.mul_le_mul_left 8 (Nat.le_succ n)).trans
        (by simpa only [pow_two] using Nat.mul_le_mul_right (n+1) ht)
    exact hN8.trans (hN2.trans (hPnat.trans (Nat.pow_le_pow_right Fintype.card_pos hrb.1)))
  have hQr : N^P ≤ q^r := by
    have ht : (n+1)^P ≤ qK K^r := hPnat.trans (Nat.pow_le_pow_right Fintype.card_pos hrb.1)
    unfold N q
    exact_mod_cast ht
  have hQb : N^(B+2) ≤ q^(b+1) := by
    have hb' : N^P ≤ q^b := by unfold N q; exact_mod_cast hPnat
    exact (pow_le_pow_right₀ hN1 (by unfold P; clear * - B; omega)).trans
      (hb'.trans (pow_le_pow_right₀ hq.le (Nat.le_succ b)))
  have hn₁ : 31 ≤ n := (by decide : 31≤20000).trans hn
  have hii : i ≤ n := by clear * - hi; omega
  have hjj : j ≤ n := by clear * - hj; omega
  have hAxis := compactLow_axis_regular_power hq0 hn₁ hr' hQr
  have hSquare := compactLow_square_regular_power hq0 hn₁ hii hjj hQb
  have hd' : h.natDegree ≤ n := ((natDegree_lt_iff_degree_lt hh).2 hd).le
  have hGE : (Cq*(64*N^4)*q^(-(1/4000:ℝ)*(n:ℝ)))*(n:ℝ)^B ≤ 1/4 := by
    simpa only [mul_assoc] using hGateE
  have hSE := (mul_le_mul_of_nonneg_right (hShort hn hh hd') (by positivity : (0:ℝ) ≤ (n:ℝ)^B)).trans hShortE
  have hbN : 12000*b ≤ n := by clear * - hnb; omega
  have hErr := hExact (r:=r) (b:=b) hn hi hj hr hrn hbN hrParity hob hh hd
  rw [abs_div,abs_of_pos (pow_pos hq0 _)]
  refine (mul_le_mul_of_nonneg_right hErr (by positivity)).trans ?_
  unfold compactLowError
  change (√(65536*N^8*((r:ℝ)+1)/q^r)+_+_+_+_)*(n:ℝ)^B ≤ 1
  simp only [add_mul] at hSquare ⊢
  linarith only [hAxis,hGE,hSE,hSquare]

end
end SuperPolyChar2.Part63
