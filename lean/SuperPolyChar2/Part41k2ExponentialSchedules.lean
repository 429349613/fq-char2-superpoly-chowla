import SuperPolyChar2.Part41kExponentialAbsorption
import SuperPolyChar2.Part41g3AxisLift
import SuperPolyChar2.Part41mExplicitRates
import SuperPolyChar2.Part41iLinearSchedule
import SuperPolyChar2.Part41jExponentialTransfers

/-! # Uniform Walsh estimates on an integral degree schedule -/

namespace SuperPolyChar2.Part41k

open Polynomial Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b1A Char2Chowla.Part27b2A
open Char2Chowla.Part27b2D Char2Chowla.Part30a
open SuperPolyChar2.Part32d SuperPolyChar2.Part39a SuperPolyChar2.Part39c SuperPolyChar2.Part41b
open SuperPolyChar2.Part41h SuperPolyChar2.Part41i SuperPolyChar2.Part41j
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def bins (k : ℕ) := if k=1 then 1 else k+1

/-- Integer budget and rate inequalities used by both the general and explicit schedules. -/
structure Schedule (K : Type*) [Field K] [Fintype K] (k n r T H d m J : ℕ) (u : ℝ) : Prop where
  odd : n+r=2*d+1
  split : d+m=n
  radius_pos : 1 ≤ r
  radius_short : r<T
  radius_degree : r ≤ d
  squarefull_short : H<T
  conductor : k*T ≤ d
  crt : k*T ≤ m
  target : 2*T+(2+2*k*H) ≤ m
  rank : d-T+J+(2+2*k*H) ≤ m
  rank_target : J≤T
  axes : 2*k.choose 2+2 ≤ Iq K r
  marks : 2*k ≤ Iq K T
  variance_rate : 2*u*(n:ℝ) ≤ r
  squarefull_rate : 2*u*(n:ℝ) ≤ H
  cubic_rate : 2*u*(n:ℝ)*((8^(bins k):ℕ):ℝ) ≤ T
  rank_rate : u*(n:ℝ)*((8^(bins k):ℕ):ℝ) ≤ J

/-- The certified integral geometry yields a polynomial times the interior rate. -/
theorem finite_schedule_bound {k n r T H d m J : ℕ} {u : ℝ} (G : Schedule K k n r T H d m J u)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hu : 0<u) :
    WalshEstimate K k n ((4^k*((2+(2:ℝ)^(3*bins k))+15*k+2))*(n:ℝ)^(2*k+1)*(qK K:ℝ)^(-u*n)) := by
  intro h hinj hh γ
  have hq : 1 < (qK K:ℝ) := by exact_mod_cast two_le_qK (K:=K)
  let C := 2+(2:ℝ)^(3*bins k)
  have hC : 0<C := by dsimp [C]; positivity
  have haxes : k.choose 2+2 ≤ Iq K r := (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by decide : 0<2)) 2).trans G.axes
  have haxes' : 2*k.choose 2 ≤ Iq K r := (Nat.le_add_right _ _).trans G.axes
  have hdn : d≤n := G.split ▸ (Nat.le_add_right d m)
  have hTn : T≤n := (Nat.le_mul_of_pos_left _ hk).trans (G.conductor.trans hdn)
  have hT : 1<T := G.radius_pos.trans_lt G.radius_short
  have he := Part41g3.walsh_le_of_params (k:=k) (n:=n) (r:=r) (d:=d) (m:=m) (T:=T) (H:=H) (J:=J)
    h (⟨0,hk⟩ : Fin k) hinj hh γ haxes G.marks G.odd G.split G.radius_degree hT G.squarefull_short
    G.radius_short G.rank_target G.crt G.conductor G.target G.rank
  have hr : Part41g3.markedRate K k T J ≤ C*(qK K:ℝ)^(-u*n) := by
    simpa only [Part41g3.markedRate,one_div,bins,C] using Part41m.local_rate hq (bins k) n T J G.cubic_rate G.rank_rate
  have hε : 0 ≤ Part41g3.markedRate K k T J := by
    have hnon : 0 ≤ (2:ℝ)^(3*bins k)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    change 0 ≤ (2/Real.sqrt ((qK K:ℝ)^T)+((2:ℝ)^(3*bins k)-1)*((qK K:ℝ)^J)⁻¹)^_
    apply Real.rpow_nonneg; positivity
  have hone : 1≤((8^(bins k):ℕ):ℝ) := by exact_mod_cast (Nat.one_le_pow (bins k) 8 (by decide))
  have hT' : u*n ≤ T := (le_mul_of_one_le_right (mul_nonneg hu.le (Nat.cast_nonneg _)) hone).trans
    (G.rank_rate.trans (by exact_mod_cast G.rank_target))
  have hdiag := axis_errors_polynomial (C:=C) (ε:=Part41g3.markedRate K k T J) (u:=u)
    (k:=k) (n:=n) (r:=r) (T:=T) (d:=d) (H:=H) (h:=h) hinj hn G.radius_pos hT.le
    (G.radius_degree.trans hdn) hTn hdn G.marks haxes' hC.le hε hu.le hr G.variance_rate G.squarefull_rate hT'
  exact he.trans hdiag

theorem walsh_zero_eq_corr {k : ℕ} (h : Fin k → K[X]) (n : ℕ) :
    fullSpaceWalshCorrK K h n 0 = fullSpaceCorrK K h n := by
  simp [fullSpaceWalshCorrK,fullSpacePhaseCorrK,fullSpaceCorrK,Char2Chowla.Part1.signZ2]

/-- An interior exponent for the integral schedule valid at every order. -/
noncomputable def interior (k : ℕ) : ℝ := 1/(2*((2000*(k+1)^2:ℕ):ℝ)*((8^(bins k):ℕ):ℝ))

theorem interior_pos (k : ℕ) : 0 < interior k := by unfold interior; positivity

theorem general_schedule (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Schedule K k n (radius k n) (marker k n) (unitWidth k n)
      ((n+radius k n)/2) (n-(n+radius k n)/2) (unitWidth k n) (interior k) := by
  let A := 1000*(k+1)^2
  let L := 2000*(k+1)^2
  let V := 8^(bins k)
  let G := 4*(k.choose 2+k+2)
  have hA : 0<A := by dsimp [A]; positivity
  have hL : 0<(L:ℝ) := by dsimp [L]; positivity
  have hV : 1≤(V:ℝ) := by dsimp [V]; exact_mod_cast (Nat.one_le_pow (bins k) 8 (by decide))
  have hV0 : 0<(V:ℝ) := zero_lt_one.trans_le hV
  have hG : 1 ≤ G := by dsimp [G];omega
  filter_upwards [eventually_ge_atTop (G*A)] with n hn
  let w := unitWidth k n
  let r := radius k n
  let T := marker k n
  let d := (n+r)/2
  let m := n-d
  let R := 2+2*k*w
  have hgw : G≤w := (Nat.le_div_iff_mul_le hA).mpr hn
  have hw : 1≤w := hG.trans hgw
  have hnA : A≤n := (Nat.le_mul_of_pos_left A hG).trans hn
  obtain ⟨hodd,hsplit,_,hrT,hwT,hkd,hkm,hbox,hmarg,_,hrd⟩ := linear_budget k n R hw (by rfl)
  change n+r=2*d+1 at hodd
  change d+m=n at hsplit
  change 2*T ≤ m-R at hbox
  change d-T+w ≤ m-R at hmarg
  have hrw : w≤r := by dsimp [w,r,radius];omega
  have hTw : w≤T := hwT.le
  have hR : R ≤ m := by omega
  have hax := Iq_le_from_degree (K:=K) (2*k.choose 2+2) r
    (by dsimp [G] at hgw;omega) (by dsimp [G] at hgw;omega)
  have hmk := Iq_le_from_degree (K:=K) (2*k) T
    (by dsimp [G] at hgw;omega) (by dsimp [G] at hgw;omega)
  have hnL : (n:ℝ) ≤ (L:ℝ)*(w:ℝ) := by exact_mod_cast width_linear k n hnA
  have hu : 0 ≤ interior k*(n:ℝ) := mul_nonneg (interior_pos k).le (Nat.cast_nonneg _)
  have hc : 2*interior k*(n:ℝ)*(V:ℝ) ≤ w := by
    change 2*(1/(2*(L:ℝ)*(V:ℝ)))*(n:ℝ)*(V:ℝ) ≤ (w:ℝ)
    field_simp
    exact hnL
  have hw₂ : 2*interior k*(n:ℝ) ≤ w :=
    (le_mul_of_one_le_right (by linarith only [hu]) hV).trans hc
  have hw₁ : interior k*(n:ℝ)*(V:ℝ) ≤ w := by nlinarith only [hc,mul_nonneg hu hV0.le]
  exact ⟨hodd,hsplit,hw.trans hrw,hrT,hrd,hwT,hkd,hkm,by change 2*T+R ≤ m;omega,
    by change d-T+w+R ≤ m;omega,hTw,hax,hmk,hw₂.trans (by exact_mod_cast hrw),hw₂,
    hc.trans (by exact_mod_cast hTw),hw₁⟩

end SuperPolyChar2.Part41k
