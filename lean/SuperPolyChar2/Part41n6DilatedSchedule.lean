import SuperPolyChar2.Part41n5DilatedFullSpace
import SuperPolyChar2.Part41k2ExponentialSchedules

/-! # Linear schedules and exponential absorption for unequal square slopes -/

namespace SuperPolyChar2.Part41n6

open Finset Filter Polynomial Char2Chowla.Part27a1
open SuperPolyChar2.Part41i SuperPolyChar2.Part41k SuperPolyChar2.Part41n
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def oddDegree (k n : ℕ) := (n+radius k n)/2
def freeDegree (k n : ℕ) := n-oddDegree k n
def tupleDegree (k n : ℕ) (i : Fin k) := marker k n+i.1

noncomputable def rate (k : ℕ) : ℝ :=
  1/(2*((2000*(k+1)^2:ℕ):ℝ)*((8^(k+1):ℕ):ℝ))

theorem rate_pos (k : ℕ) : 0 < rate k := by unfold rate; positivity

structure Geometry (K : Type*) [Field K] [Fintype K]
    (k n r d m B H J : ℕ) (i₀ : Fin k) (t : Fin k → ℕ) : Prop where
  parity : n+r=2*d+1
  split : d+m=n
  degree_pos : 0<d
  input_pos : 0<n
  radius_pos : 1 ≤ r
  radius_degree : r ≤ d
  slope : B ≤ J
  cutoff : J<r
  injective : Function.Injective t
  twice_radius : ∀ i,2*r<t i
  marker_pos : ∀ i,1<t i
  squarefull : ∀ i,H+2*B<t i
  marker_degree : ∀ i,t i ≤ n
  crt : (∑ i,t i) ≤ m
  axes : 2*k.choose 2+2 ≤ Iq K r
  target : 2*t i₀+(2+2*k*(H+2*B)) ≤ m
  remainder : ∀ i,d+B+J+(2+2*k*(H+2*B)) ≤ m+t i
  remaining : (∑ i ∈ univ.erase i₀,t i)+J+(2+2*k*(H+2*B)) ≤ m

theorem dilated_schedule_eventually (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ B ≤ unitWidth k n, ∀ i₀ : Fin k,
    Geometry K k n (radius k n) (oddDegree k n) (freeDegree k n) B
      (unitWidth k n) (unitWidth k n) i₀ (tupleDegree k n) := by
  let A := 1000*(k+1)^2
  let G := 4*(k.choose 2+k+2)
  have hA : 0<A := by dsimp [A];positivity
  filter_upwards [eventually_ge_atTop (G*A)] with n hn
  intro B hB i₀
  let w := unitWidth k n
  let r := radius k n
  let d := oddDegree k n
  let m := freeDegree k n
  let T := marker k n
  let t := tupleDegree k n
  let Z := 2+2*k*(w+2*B)
  have hgw : G ≤ w := (Nat.le_div_iff_mul_le hA).mpr hn
  have hkw : k ≤ w := by dsimp [G] at hgw;omega
  have hw : 1 ≤ w := by dsimp [G] at hgw;omega
  have he : 1000*(k+1)^2*w ≤ n := Nat.mul_div_le _ _
  obtain ⟨hpar,hsplit,_,_,_,_,_,_,_,_,hrd⟩ := linear_budget k n 0 hw (by omega)
  change n+r=2*d+1 at hpar
  change d+m=n at hsplit
  change r ≤ d at hrd
  have hr : 2*w ≤ r ∧ r ≤ 2*w+1 := by dsimp [r,radius,w];omega
  have hT : T=10*(k+1)*w := rfl
  have hZ : Z ≤ 2+6*k*w := by
    have hb : B ≤ w := hB
    have h := Nat.mul_le_mul_left (2*k) (show w+2*B ≤ 3*w by omega)
    dsimp [Z];nlinarith only [h]
  have hbig : 2*(k*(T+w)+2*(T+w)+Z+w+r+1) ≤ n := by
    rw [hT]
    nlinarith only [he,hZ,hr.2,hw,Nat.zero_le (k*w),Nat.zero_le (k^2*w)]
  have hmargin : r+B+w+Z ≤ T := by
    change B ≤ w at hB
    rw [hT]
    nlinarith only [hr.2,hB,hZ,hw,Nat.zero_le (k*w)]
  have hsum : (∑ i : Fin k,t i) ≤ k*(T+w) := by
    calc
      _ ≤ ∑ _i : Fin k,(T+w) := Finset.sum_le_sum fun (i : Fin k) _ => (show t i ≤ T+w from Nat.add_le_add_left (i.isLt.le.trans hkw) T)
      _ = _ := by simp
  have heq (i : Fin k) : t i = T+i.1 := rfl
  have hti (i : Fin k) : t i ≤ T+w := by rw [heq];omega
  have he₀ : (∑ i ∈ univ.erase i₀, t i) ≤ ∑ i,t i :=
    Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  have hax := Iq_le_from_degree (K:=K) (2*k.choose 2+2) r
    (by dsimp [G] at hgw;omega) (by dsimp [G] at hgw;omega)
  change Geometry K k n r d m B w w i₀ t
  refine ⟨hpar,hsplit,by omega,by omega,by omega,hrd,hB,by omega,?_,?_,?_,?_,?_,?_,hax,?_,?_,?_⟩
  · intro i j hij
    apply Fin.ext
    simpa only [heq,Nat.add_left_cancel_iff] using hij
  · intro i
    rw [heq,hT]
    nlinarith only [hr.2,hw,Nat.zero_le (k*w),Nat.zero_le i.1]
  · intro i;rw [heq,hT];nlinarith only [hw,Nat.zero_le (k*w),Nat.zero_le i.1]
  · intro i;rw [heq,hT];change B ≤ w at hB;nlinarith only [hB,hw,Nat.zero_le (k*w),Nat.zero_le i.1]
  · intro i
    have hh := hti i
    omega
  · omega
  · change 2*t i₀+Z ≤ m
    have hh := hti i₀
    omega
  · intro i
    change d+B+w+Z ≤ m+t i
    rw [heq]
    omega
  · change (∑ i ∈ univ.erase i₀,t i)+w+Z ≤ m
    omega

omit [CharP K 2] in
theorem Geometry.toDilatedSchedule {k n r d m B H J : ℕ} {i₀ : Fin k} {t : Fin k → ℕ}
    (g : Geometry K k n r d m B H J i₀ t) : DilatedSchedule k n r d m B H J i₀ t :=
  ⟨g.parity,g.split,g.degree_pos,g.radius_degree,g.slope,g.cutoff,g.injective,g.twice_radius,
    g.marker_pos,g.squarefull,g.marker_degree,g.crt,g.target,g.remainder,g.remaining⟩

noncomputable def finiteError (K : Type*) [Field K] [Fintype K]
    (k n r d B H J T : ℕ) : ℝ :=
  ((d+B:ℕ):ℝ)^k*(2*(n:ℝ))^k *
    (dilatedRate K k T J +
      (k:ℝ)*(12*(qK K:ℝ)^(-(H:ℝ)/2)+12*(B:ℝ)*(qK K:ℝ)^(-((d-B:ℕ):ℝ)/2)+((qK K:ℝ)^J)⁻¹) +
      (k:ℝ)^2*((r+n+4*B:ℕ):ℝ)*((qK K:ℝ)^J)⁻¹ +
      1/Real.sqrt ((Iq K r-k.choose 2:ℕ):ℝ))

private theorem inv_axis_sqrt {k r : ℕ} (hr : 1 ≤ r) (ha : 2*k.choose 2+2 ≤ Iq K r) :
    1/Real.sqrt ((Iq K r-k.choose 2:ℕ):ℝ) ≤ (2*r)/Real.sqrt ((qK K:ℝ)^r) := by
  let N := Iq K r-k.choose 2
  have hc : Iq K r ≤ 2*N := by dsimp [N];omega
  have hq : (qK K:ℝ)^r ≤ 4*(r:ℝ)*(N:ℝ) := by
    exact_mod_cast (calc qK K^r ≤ 2*(r*Iq K r) := Iq_lower_bound hr
      _ ≤ 2*(r*(2*N)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left r hc)
      _ = _ := by ring)
  have hN : 0<(N:ℝ) := by exact_mod_cast (show 0<N by dsimp [N];omega)
  have hq₀ : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  change 1/Real.sqrt (N:ℝ) ≤ _
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hN) (Real.sqrt_pos.mpr (pow_pos hq₀ r)), one_mul]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow, Real.sq_sqrt hN.le]
  nlinarith only [hq, mul_le_mul_of_nonneg_right (show 4*(r:ℝ) ≤ (2*(r:ℝ))^2 by
    nlinarith only [hr',mul_nonneg (sub_nonneg.mpr hr') (Nat.cast_nonneg (α:=ℝ) r)]) hN.le]

private theorem error_polynomial {k n r d B w T : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hrn : r ≤ n) (hdn : d ≤ n) (hBn : B ≤ n) (hw : w ≤ r) (hDB : w ≤ d-B) (hT : w ≤ T)
    (hax : 2*k.choose 2+2 ≤ Iq K r)
    (hs : 2*rate k*(n:ℝ)*((8^(k+1):ℕ):ℝ) ≤ w) :
    finiteError K k n r d B w w T ≤
      (4^k*((2+(2:ℝ)^(3*(k+1)))+25*k+6*k^2+2)) *(n:ℝ)^(2*k+1)*(qK K:ℝ)^(-rate k*n) := by
  let q := (qK K:ℝ)
  let W := q^(-rate k*n)
  let C := 2+(2:ℝ)^(3*(k+1))
  have hq : 1<q := by dsimp [q];exact_mod_cast two_le_qK (K:=K)
  have hq' : 0<q := zero_lt_one.trans hq
  have hW : 0 ≤ W := (Real.rpow_pos_of_pos hq' _).le
  have hV : 1 ≤ ((8^(k+1):ℕ):ℝ) := by exact_mod_cast Nat.one_le_pow (k+1) 8 (by decide)
  have hρ : 0 ≤ rate k*(n:ℝ) := mul_nonneg (rate_pos k).le (Nat.cast_nonneg _)
  have hs' : 2*rate k*(n:ℝ) ≤ w :=
    (le_mul_of_one_le_right (by linarith only [hρ] : 0 ≤ 2*rate k*(n:ℝ)) hV).trans hs
  have hsT : 2*rate k*(n:ℝ)*((8^(k+1):ℕ):ℝ) ≤ T := hs.trans (by exact_mod_cast hT)
  have hsJ : rate k*(n:ℝ)*((8^(k+1):ℕ):ℝ) ≤ w := by
    nlinarith only [hs,mul_nonneg hρ (zero_le_one.trans hV)]
  have hloc : dilatedRate K k T w ≤ C*W := by
    simpa only [dilatedRate,C,W,q,one_div] using
      SuperPolyChar2.Part41m.local_rate hq (k+1) n T w hsT hsJ
  have hw' : q^(-(w:ℝ)/2) ≤ W :=
    Real.rpow_le_rpow_of_exponent_le hq.le (by linarith only [hs'])
  have hd' : q^(-((d-B:ℕ):ℝ)/2) ≤ W :=
    Real.rpow_le_rpow_of_exponent_le hq.le (by linarith only [hs',show (w:ℝ) ≤ ((d-B:ℕ):ℝ) by exact_mod_cast hDB])
  have hJ : (q^w)⁻¹ ≤ W := by
    rw [←one_div,inv_nat_pow q hq']
    exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith only [hs',hρ])
  have hr' : 1 / Real.sqrt (q^r) ≤ W := by
    rw [inv_sqrt_nat_pow q hq']
    exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith only [hs',show (w:ℝ) ≤ r by exact_mod_cast hw])
  have hdiag : 1 / Real.sqrt ((Iq K r-k.choose 2:ℕ):ℝ) ≤ 2*n*W := by
    refine (inv_axis_sqrt hr hax).trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul (by exact_mod_cast Nat.mul_le_mul_left 2 hrn) hr' (by positivity) (by positivity)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hB' : (B:ℝ) ≤ n := by exact_mod_cast hBn
  have htr : ((r+n+4*B:ℕ):ℝ) ≤ 6*n := by exact_mod_cast (by omega : r+n+4*B ≤ 6*n)
  have hdB : ((d+B:ℕ):ℝ) ≤ 2*n := by exact_mod_cast (by omega : d+B ≤ 2*n)
  have hsq : 12*q^(-(w:ℝ)/2)+12*(B:ℝ)*q^(-((d-B:ℕ):ℝ)/2)+(q^w)⁻¹ ≤ 25*n*W := by
    have h₁ := mul_le_mul (by nlinarith only [hn'] : (12:ℝ) ≤ 12*n) hw' (by positivity) (by positivity)
    have h₂ := mul_le_mul (by linarith only [hB'] : 12*(B:ℝ) ≤ 12*n) hd' (by positivity) (by positivity)
    nlinarith only [h₁,h₂,hJ,mul_le_mul_of_nonneg_right hn' hW]
  have hcoll : (k:ℝ)^2*((r+n+4*B:ℕ):ℝ)*(q^w)⁻¹ ≤ (k:ℝ)^2*(6*n)*W :=
    mul_le_mul (mul_le_mul_of_nonneg_left htr (sq_nonneg _)) hJ (by positivity) (by positivity)
  have hinner : dilatedRate K k T w +
      (k:ℝ)*(12*q^(-(w:ℝ)/2)+12*(B:ℝ)*q^(-((d-B:ℕ):ℝ)/2)+(q^w)⁻¹) +
      (k:ℝ)^2*((r+n+4*B:ℕ):ℝ)*(q^w)⁻¹ + 1/Real.sqrt ((Iq K r-k.choose 2:ℕ):ℝ) ≤
      (C+25*k+6*k^2+2)*n*W := by
    have hC : 0 ≤ C := by dsimp [C];positivity
    nlinarith only [hloc,mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α:=ℝ) k),hcoll,hdiag,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn' hC) hW]
  have hp : ((d+B:ℕ):ℝ)^k*(2*(n:ℝ))^k ≤ (2*(n:ℝ))^k*(2*(n:ℝ))^k :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdB _) (by positivity)
  unfold finiteError
  refine (mul_le_mul_of_nonneg_left hinner (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right hp (show 0 ≤ (C+25*k+6*k^2+2)*n*W by dsimp [C];positivity)).trans_eq ?_
  change ((2*(n:ℝ))^k*(2*(n:ℝ))^k)*((C+25*k+6*k^2+2)*n*W) = (4^k*(C+25*k+6*k^2+2))*(n:ℝ)^(2*k+1)*W
  rw [mul_pow,pow_succ (n:ℝ) (2*k),Nat.mul_comm 2 k,pow_mul]
  rw [show (4:ℝ)^k=(2:ℝ)^k*2^k by rw [←mul_pow]; norm_num]
  ring

theorem finite_error_eventually (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ B ≤ unitWidth k n, ∀ i₀ : Fin k,
      finiteError K k n (radius k n) (oddDegree k n) B (unitWidth k n) (unitWidth k n)
        (tupleDegree k n i₀) ≤ (qK K:ℝ)^(-(rate k/2)*(n:ℝ)) := by
  let C := 4^k*((2+(2:ℝ)^(3*(k+1)))+25*k+6*k^2+2)
  have hC : 0<C := by dsimp [C]; positivity
  have hq : 1<(qK K:ℝ) := by exact_mod_cast two_le_qK (K:=K)
  have hr := rate_pos k
  have hAbs := absorb_q_polynomial hq (show rate k/2 < rate k by linarith) hC (2*k+1)
  filter_upwards [hAbs,dilated_schedule_eventually (K:=K) k,eventually_ge_atTop (1000*(k+1)^2)] with n hn hg hlarge
  intro B hB i₀
  have G := hg B hB i₀
  have hdn : oddDegree k n ≤ n := by have := G.split;omega
  have hwr : 2*unitWidth k n ≤ radius k n := by unfold radius; omega
  have hdb : unitWidth k n ≤ oddDegree k n-B := by have := G.radius_degree; omega
  have ht : unitWidth k n ≤ tupleDegree k n i₀ := by have := G.twice_radius i₀;omega
  have hh := width_linear k n hlarge
  have hrate : 2*rate k*(n:ℝ)*((8^(k+1):ℕ):ℝ) ≤ unitWidth k n := by
    unfold rate
    have hh' : (n:ℝ) ≤ ((2000*(k+1)^2:ℕ):ℝ)*(unitWidth k n:ℝ) := by exact_mod_cast hh
    field_simp
    exact hh'
  exact (error_polynomial G.input_pos G.radius_pos (G.radius_degree.trans hdn) hdn (by omega)
    (by omega) hdb ht G.axes hrate).trans hn

attribute [local instance] fintypeDegreeLTK

/-- A uniform true-exponential bound for the actual Möbius product with distinct
rational intercepts and monic square slopes of sufficiently small linear degree. -/
theorem dilated_rows_exponential_walsh (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ c z : Fin k → K[X], ∀ γ : K[X] →+ ZMod 2, (∀ i,(c i).Monic) →
      (∀ i,(c i).natDegree ≤ unitWidth k n) →
      (∀ i,(z i).natDegree < n+2*(c i).natDegree) →
      (∀ i j,i≠j → Part37f.rowCore c z i j≠0) →
      |Part39a.wAvg (dilWalsh c z n γ)| ≤ (qK K:ℝ)^(-(rate k/2)*(n:ℝ)) := by
  filter_upwards [dilated_schedule_eventually (K:=K) k,finite_error_eventually (K:=K) k] with n hg he
  intro c z γ hc hB hz hcore
  let i₀ : Fin k := ⟨0,hk⟩
  have G := hg (unitWidth k n) le_rfl i₀
  have ha := G.axes
  exact (dilated_full_finite_walsh G.toDilatedSchedule c z γ hc hB hz hcore (by omega)).trans
    (he (unitWidth k n) le_rfl i₀)


theorem dilated_rows_exponential (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ c z : Fin k → K[X], (∀ i,(c i).Monic) →
      (∀ i,(c i).natDegree ≤ unitWidth k n) →
      (∀ i,(z i).natDegree < n+2*(c i).natDegree) →
      (∀ i j,i≠j → Part37f.rowCore c z i j≠0) →
      |Part39a.wAvg (Part34.dilCorrIntegrandK c z n)| ≤ (qK K:ℝ)^(-(rate k/2)*(n:ℝ)) := by
  filter_upwards [dilated_rows_exponential_walsh (K:=K) k hk] with n H c z hc hb hz hcore
  simpa only [dilWalsh_zero] using H c z 0 hc hb hz hcore

end SuperPolyChar2.Part41n6
