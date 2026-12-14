import Mathlib.Tactic.ClearExcept
import SuperPolyChar2.Part63LowDiagonalEnd
import SuperPolyChar2.Part63LowDiagonalRateProof
import SuperPolyChar2.Part63LowDiagonalPowerScalar
import SuperPolyChar2.Part63CompactBrunLimit
import SuperPolyChar2.Part63CompactAxisSquareTail

/-! Uniform numerical budget of the unequal-degree low diagonal.

Keep the fixed witness degrees already used in the finite proof:
`ρ₀ = ⌊.12n⌋`, `ρ₁ = ⌊.13n⌋`. Only the shorter monic degree
`a=n-1-i-j` and the one-coefficient freeze on the even row change.
The logarithmic square cutoff for outer factors is distinct from
the linear thick-tail parameter `u=⌊⌊n/1000⌋/3⌋`.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part63
open scoped Classical Topology BigOperators
noncomputable section

/-- The actual outer square cutoff, in degrees. -/
def goldbachLowSquareCut (n : ℕ) : ℕ := (Nat.clog 2 n)^2

/-- The adjacent parity correction is relative to the SHORT monic degree. -/
def goldbachLowAxisDegree (n i j : ℕ) : ℕ :=
  let b := goldbachLowSquareCut n
  if (n-1-i-j+b)%2=1 then b else b+1

theorem goldbach_low_axis_parity (n i j : ℕ) :
    (n-1-i-j+goldbachLowAxisDegree n i j)%2=1 ∧
      goldbachLowSquareCut n ≤ goldbachLowAxisDegree n i j ∧
      goldbachLowAxisDegree n i j ≤ goldbachLowSquareCut n+1 := by
  unfold goldbachLowAxisDegree
  dsimp only
  split_ifs <;> omega

set_option maxHeartbeats 700000 in
/-- All exact integer room constraints for the fixed two witness degrees. -/
theorem goldbach_low_geometry {n i j r : ℕ} (hn : 20000≤n) (hi : 100*i≤11*n)
    (hj : 100*j≤11*n) (hr : 7≤r) (hrn : 500*r≤n)
    (hParity : (n-1-i-j+r)%2=1) :
    let a := n-1-i-j
    let k := (a+r)/2
    let m := (a+1-r)/2
    let H := n/1000
    let u := H/3
    let ρ₀ := 12*n/100
    let ρ₁ := 13*n/100
    a+i+j=n-1 ∧ n/1000≤a ∧ 1≤k ∧ 1≤H ∧ r≤a ∧
      r+2*m=a+1 ∧ r+a=2*k+1 ∧
      i+r+6*H+3≤ρ₁ ∧ j+r+6*H+3≤ρ₀ ∧
      2*ρ₀+5*H+3 ≤ m ∧ ρ₁+6*H+3 ≤ m ∧ ρ₀+ρ₁ ≤ m ∧
      ρ₀<ρ₁ ∧ ρ₁≤n ∧ n/3≤k ∧ 7≤ρ₀ ∧ n/10≤ρ₀ ∧
      3*u≤k ∧ 3*u≤H ∧ i+2*u≤k ∧ j+2*u≤k ∧
      n/5000≤u-n/12000 := by
  dsimp only
  repeat' apply And.intro
  all_goals omega


/-- The integer slack left after the single even-row top coefficient
is frozen, and the independent S104 squared-factor CRT margin. -/
theorem goldbach_low_geometry_spare {n i j r : ℕ} (hn : 20000≤n)
    (hi : 100*i≤11*n) (hj : 100*j≤11*n) (hr : 7≤r) (hrn : 500*r≤n)
    (hParity : (n-1-i-j+r)%2=1) :
    let a := n-1-i-j
    let k := (a+r)/2
    let m := (a+1-r)/2
    let H := n/1000
    let ρ₀ := 12*n/100
    k≤n ∧ n/3 ≤ m ∧ 2*ρ₀+5*H+4 ≤ m ∧ 39*n/100≤k ∧
      (k+i)/2+14*n/100≤k ∧ (k+j)/2+14*n/100≤k := by
  dsimp only
  repeat' apply And.intro
  all_goals omega


variable {K : Type*} [Field K]

/-- S104/P3: a squared factor of the actual even conductor is below
the needed CRT reach *before* imposing the later witness condition.
The conductor is not required to be monic. -/
theorem goldbach_low_even_square_margin {n k d : ℕ} {F P : K[X]}
    (hF : F≠0) (hd : F.natDegree≤k+d) (hP : P.Monic) (hdiv : P^2∣F)
    (hRoom : (k+d)/2+14*n/100≤k) :
    P.natDegree+14*n/100≤k := by
  have hp := natDegree_le_of_dvd hdiv hF
  rw [hP.natDegree_pow] at hp
  omega

variable [Fintype K] [CharP K 2]

omit [CharP K 2] in
/-- The actual full-degree target cost in the fixed-axis cardinal check.
The outer axis excludes DMH, whereas an inner witness excludes only DM. -/
theorem goldbach_low_total_axis_degree {D M H : K[X]} {n i j r : ℕ}
    (hi : D.natDegree=i) (hj : M.natDegree=j) (hH : H.natDegree=n)
    (hij : i+j≤n) (hr : 16*n≤qK K^r) :
    8*(D*M*H).natDegree ≤ qK K^r := by
  have hD := natDegree_mul_le (p:=D) (q:=M)
  have h := natDegree_mul_le (p:=D*M) (q:=H)
  rw [hi,hj] at hD
  rw [hH] at h
  omega

set_option maxHeartbeats 600000 in
/-- Eventually all the actual parity-corrected witnesses meet the size
budget, uniformly in both outer cells. The square cutoff alone absorbs
every prescribed polynomial in n, before any target is quantified. -/
theorem goldbach_low_parameters_eventually (P : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      20000≤n ∧ 12000*goldbachLowSquareCut n≤n ∧
      (n+1)^P≤qK K^(goldbachLowSquareCut n) ∧
      ∀ i j : ℕ,
        let r := goldbachLowAxisDegree n i j
        7≤r ∧ 500*r≤n ∧ (n-1-i-j+r)%2=1 ∧
          16*n≤qK K^r ∧ (n+1)^P≤qK K^r := by
  let P₀ := max 2 P
  have hClog := (compactBrun_clog_div 2).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/24000))
  filter_upwards [eventually_ge_atTop (20000:ℕ),eventually_ge_atTop (2^(2*P₀+1):ℕ),
    compactBrun_clog_atTop.eventually (eventually_ge_atTop (3:ℕ)),hClog]
    with n hn hHuge hCl ht
  let b := goldbachLowSquareCut n
  have hnb : 24000*b≤n := by
    clear * - n b ht hn
    have ht' := (div_lt_iff₀ (by positivity : (0:ℝ)<n)).mp ht
    have hReal : 24000*(Nat.clog 2 n:ℝ)^2≤(n:ℝ) := by linarith
    unfold b goldbachLowSquareCut
    exact_mod_cast hReal
  have hb : 9≤b := by
    unfold b goldbachLowSquareCut
    exact Nat.pow_le_pow_left hCl 2
  have hp : (n+1)^P₀≤qK K^b :=
    compact_axis_clog_square_absorb (two_le_qK (K:=K)) hHuge
  have hP : (n+1)^P≤qK K^b :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)).trans hp
  have hl : 16*n≤(n+1)^P₀ := by
    have hs : 16≤n+1 := by omega
    have hnn : 16*n≤(n+1)^2 := (Nat.mul_le_mul_left 16 (Nat.le_succ n)).trans
      (by simpa only [pow_two] using Nat.mul_le_mul_right (n+1) hs)
    exact hnn.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  refine ⟨hn, (by omega : 12000*b≤n), hP, ?_⟩
  intro i j r
  obtain ⟨hp₀,hrb,hrb'⟩ := goldbach_low_axis_parity n i j
  have hbr : b≤r := hrb
  have hbr' : r≤b+1 := hrb'
  have hm : qK K^b≤qK K^r := Nat.pow_le_pow_right Fintype.card_pos hbr
  refine ⟨?_,?_,hp₀,hl.trans (hp.trans hm),hP.trans hm⟩
  · clear * - hb hbr
    omega
  · clear * - hn hnb hbr'
    omega

set_option maxHeartbeats 650000 in
/-- Absorb the exact numerical finite-bound envelope for the full-degree
target. Only linear exponential terms see the divisor weight of H; neither
the parity-corrected axis nor the outer square loss is multiplied by it. -/
theorem goldbach_low_error_power (Cq : ℝ) (hCq : 0≤Cq) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ H : K[X], H≠0 → H.natDegree≤n → ∀ i j : ℕ,
        100*i≤11*n → 100*j≤11*n →
        (compactLowError n (goldbachLowAxisDegree n i j) Cq H +
          ((i+1:ℕ):ℝ)/(qK K:ℝ)^(goldbachLowSquareCut n+1) +
          ((j+1:ℕ):ℝ)/(qK K:ℝ)^(goldbachLowSquareCut n+1))*(n:ℝ)^B ≤ 1 := by
  let q : ℝ := qK K
  let P := 9+(B+2)*2
  have hq : 1<q := (by norm_num : (1:ℝ)<2).trans_le (qK_cast_ge_two (K:=K))
  have hq0 : 0<q := zero_lt_one.trans hq
  obtain ⟨C,hC,hShort⟩ := compactLow_short_rate_exp (K:=K)
  have hGateE := compactLow_eventually_poly_exp hq (by norm_num : (0:ℝ)<1/4000)
    (show 0 ≤ Cq*64 by positivity) B 4
  have hShortE := compactLow_eventually_poly_exp hq (by norm_num : (0:ℝ)<1/2048000) hC B 5
  filter_upwards [goldbach_low_parameters_eventually (K:=K) P, hGateE,hShortE]
    with n hparams hGateE hShortE
  obtain ⟨hn,_,hbPow,hAxis⟩ := hparams
  intro H hH hd i j hi hj
  let b := goldbachLowSquareCut n
  let r := goldbachLowAxisDegree n i j
  let N : ℝ := (n:ℝ)+1
  have hN1 : 1≤N := by unfold N; linarith [show (0:ℝ)≤n by positivity]
  obtain ⟨_,hrn,_,_,hrPow⟩ := hAxis i j
  have hrle : r≤n := by
    change 500*r≤n at hrn
    clear * - hrn
    omega
  have hQr : N^P≤q^r := by unfold N q; exact_mod_cast hrPow
  have hQb : N^(B+2) ≤ q^(b+1) := by
    have hb' : N^P≤q^b := by unfold N q; exact_mod_cast hbPow
    exact (pow_le_pow_right₀ hN1 (by unfold P; clear * - B; omega)).trans
      (hb'.trans (pow_le_pow_right₀ hq.le (Nat.le_succ b)))
  have hn₁ : 31≤n := (by decide : 31≤20000).trans hn
  have hii : i≤n := by clear * - hi; omega
  have hjj : j≤n := by clear * - hj; omega
  have hAX := compactLow_axis_regular_power hq0 hn₁ hrle hQr
  have hSquare := compactLow_square_regular_power hq0 hn₁ hii hjj hQb
  have hGE : (Cq*(64*N^4)*q^(-(1/4000:ℝ)*(n:ℝ)))*(n:ℝ)^B≤1/4 := by
    simpa only [mul_assoc] using hGateE
  have hSE := (mul_le_mul_of_nonneg_right (hShort hn hH hd)
      (by positivity : (0:ℝ)≤(n:ℝ)^B)).trans hShortE
  unfold compactLowError
  change (√(65536*N^8*((r:ℝ)+1)/q^r)+_+_+_+_)*(n:ℝ)^B≤1
  simp only [add_mul] at hSquare ⊢
  linarith only [hAX,hGE,hSE,hSquare]

/-- The n⁻⁵ specialization used when summing over at most n² low cells. -/
theorem goldbach_low_error_n5 (Cq : ℝ) (hCq : 0≤Cq) :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H≠0 → H.natDegree≤n → ∀ i j : ℕ,
      100*i≤11*n → 100*j≤11*n →
      compactLowError n (goldbachLowAxisDegree n i j) Cq H +
        ((i+1:ℕ):ℝ)/(qK K:ℝ)^(goldbachLowSquareCut n+1) +
        ((j+1:ℕ):ℝ)/(qK K:ℝ)^(goldbachLowSquareCut n+1) ≤ 1/(n:ℝ)^5 := by
  filter_upwards [goldbach_low_error_power (K:=K) Cq hCq 5, eventually_ge_atTop (1:ℕ)]
    with n he hn
  intro H hh hd i j hi hj
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  exact (le_div_iff₀ (pow_pos hp _)).mpr (he H hh hd i j hi hj)

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.goldbach_low_axis_parity
#print axioms SuperPolyChar2.Part64.goldbach_low_geometry
#print axioms SuperPolyChar2.Part64.goldbach_low_even_square_margin
#print axioms SuperPolyChar2.Part64.goldbach_low_total_axis_degree
#print axioms SuperPolyChar2.Part64.goldbach_low_parameters_eventually
#print axioms SuperPolyChar2.Part64.goldbach_low_error_power
#print axioms SuperPolyChar2.Part64.goldbach_low_error_n5

#print axioms SuperPolyChar2.Part64.goldbach_low_geometry_spare
