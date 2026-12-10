import SuperPolyChar2.Part41hAxisErrors

/-! # Integer schedules for the four explicit exponential rates -/
namespace SuperPolyChar2.Part41m
open Filter Finset Polynomial
open Char2Chowla.Part27a1
open scoped Topology

/-- Saving numerators in units of one billionth, indexed by correlation orders one to four. -/
def requested (i : Fin 4) : ℕ := ![12500000,97700,8720,848] i
def interior (i : Fin 4) : ℕ := ![12550000,100000,8800,855] i
def bins (i : Fin 4) : ℕ := ![1,3,4,5] i

structure Parameters where
  r : ℕ
  T : ℕ
  H : ℕ
  J : ℕ
  d : ℕ
  m : ℕ

/-- All widths use one common integer block. The radius parity makes `n+r` odd. -/
def parameters (i : Fin 4) (n : ℕ) : Parameters :=
  let w := n/1000000
  let r := (![37000,22222,15384,11764] i)*w+(n+1)%2
  let d := (n+r)/2
  ⟨r,(![205000,111110,76923,58823] i)*w,(![27000,6172,2849,1633] i)*w,
    (![102000,54000,37000,28500] i)*w,d,n-d⟩

/-- A single certificate includes the actual floor and parity, all class and
CRT widths, both square-root losses, and the repeated Cauchy--Schwarz exponent. -/
structure Certificate (i : Fin 4) (n : ℕ) (p : Parameters) : Prop where
  odd : n+p.r=2*p.d+1
  split : p.d+p.m=n
  radius_pos : 16≤p.r
  radius_small : p.r<p.T
  radius_degree : p.r≤p.d
  squarefull_small : p.H<p.T
  conductor : ((i:ℕ)+1)*p.T ≤ p.d
  crt : ((i:ℕ)+1)*p.T ≤ p.m
  target : 2*p.T+(2+2*((i:ℕ)+1)*p.H) ≤ p.m
  rank : p.d-p.T+p.J+(2+2*((i:ℕ)+1)*p.H) ≤ p.m
  rank_target : p.J ≤ p.T
  degree_le : p.d≤n
  marker_le : p.T≤n
  variance_rate : 2*interior i*n ≤ 1000000000*p.r
  squarefull_rate : 2*interior i*n ≤ 1000000000*p.H
  cubic_rate : 2*interior i*8^(bins i)*n ≤ 1000000000*p.T
  rank_rate : interior i*8^(bins i)*n ≤ 1000000000*p.J

set_option maxHeartbeats 1600000 in
theorem parameters_certificate (i : Fin 4) {n : ℕ} (hn : 1000000000000 ≤ n) :
    Certificate i n (parameters i n) := by
  have hw := Nat.mod_add_div n 1000000
  have hrem := Nat.mod_lt n (by decide : 0<1000000)
  have hpar := Nat.mod_lt (n+1) (by decide : 0<2)
  fin_cases i <;> constructor <;>
    norm_num [parameters,interior,bins] <;> omega

theorem requested_lt_interior (i : Fin 4) : requested i < interior i := by
  fin_cases i <;> decide

noncomputable def rate (i : Fin 4) : ℝ := (requested i:ℝ)/1000000000
noncomputable def innerRate (i : Fin 4) : ℝ := (interior i:ℝ)/1000000000

theorem rate_pos (i : Fin 4) : 0 < rate i := by
  have h : 0 < requested i := by fin_cases i <;> decide
  dsimp [rate]; positivity

theorem rate_lt_innerRate (i : Fin 4) : rate i < innerRate i := by
  apply div_lt_div_of_pos_right _ (by norm_num)
  exact_mod_cast requested_lt_interior i

theorem bins_eq (i : Fin 4) :
    bins i = (if (i:ℕ)+1=1 then 1 else ((i:ℕ)+1)+1) := by
  fin_cases i <;> decide

theorem Certificate.real_rates {i : Fin 4} {n : ℕ} {p : Parameters}
    (h : Certificate i n p) :
    2*innerRate i*(n:ℝ) ≤ p.r ∧ 2*innerRate i*(n:ℝ) ≤ p.H ∧
    2*innerRate i*(n:ℝ)*((8^(bins i):ℕ):ℝ) ≤ p.T ∧
    innerRate i*(n:ℝ)*((8^(bins i):ℕ):ℝ) ≤ p.J := by
  have hr : ((2*interior i*n:ℕ):ℝ) ≤ ((1000000000*p.r:ℕ):ℝ) :=
    Nat.cast_le.mpr h.variance_rate
  have hH : ((2*interior i*n:ℕ):ℝ) ≤ ((1000000000*p.H:ℕ):ℝ) :=
    Nat.cast_le.mpr h.squarefull_rate
  have hT : ((2*interior i*8^(bins i)*n:ℕ):ℝ) ≤ ((1000000000*p.T:ℕ):ℝ) :=
    Nat.cast_le.mpr h.cubic_rate
  have hJ : ((interior i*8^(bins i)*n:ℕ):ℝ) ≤ ((1000000000*p.J:ℕ):ℝ) :=
    Nat.cast_le.mpr h.rank_rate
  dsimp only [innerRate]
  push_cast at hr hH hT hJ ⊢
  exact ⟨by linarith only [hr],by linarith only [hH],by linarith only [hT],by linarith only [hJ]⟩

/-- Every schedule has enough distinct irreducibles for both the axis and marker moments. -/
theorem thirty_two_le_Iq (K : Type*) [Field K] [Fintype K] [CharP K 2] {r : ℕ}
    (hr : 16≤r) : 32 ≤ Iq K r := by
  have hg (s : ℕ) : 64*(s+16) ≤ 2^(s+16) := by
    induction s with
    | zero => decide
    | succ s ih =>
      rw [show s+1+16=(s+16)+1 by omega,pow_succ]
      omega
  have hb := hg (r-16)
  rw [Nat.sub_add_cancel hr] at hb
  have hR := hb.trans ((Nat.pow_le_pow_left (two_le_qK (K:=K)) r).trans
    (Iq_lower_bound (K:=K) (by omega : 1≤r)))
  by_contra! hl
  have ht := Nat.mul_le_mul_left (2*r) (show Iq K r ≤ 31 by omega)
  nlinarith only [hR,ht,hr]

/-- Extracting the full Cauchy--Schwarz root preserves any saving below
both the cubic and bin-rank margins, with a fixed bin-dependent constant. -/
theorem local_rate {q u : ℝ} (hq : 1 < q) (t n T J : ℕ)
    (hT : 2*u*(n:ℝ)*((8^t:ℕ):ℝ) ≤ T) (hJ : u*(n:ℝ)*((8^t:ℕ):ℝ) ≤ J) :
    (2/Real.sqrt (q^T)+((2:ℝ)^(3*t)-1)*(q^J)⁻¹)^(1/((8^t:ℕ):ℝ)) ≤
      (2+2^(3*t))*q^(-u*(n:ℝ)) := by
  let N := ((8^t:ℕ):ℝ)
  let C := 2+(2:ℝ)^(3*t)
  let E := q^(-u*(n:ℝ)*N)
  have hq0 : 0<q := one_pos.trans hq
  have hN : (1:ℝ)≤N := by dsimp only [N]; exact_mod_cast (Nat.one_le_pow t 8 (by decide))
  have hnpos : 0<N := zero_lt_one.trans_le hN
  have hC : 1≤C := by dsimp [C]; linarith [pow_nonneg (by norm_num : (0:ℝ)≤2) (3*t)]
  have hE : 0<E := Real.rpow_pos_of_pos hq0 _
  have hs : 1/Real.sqrt (q^T) ≤ E := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast q T,← Real.rpow_mul hq0.le,one_div,
      ← Real.rpow_neg hq0.le]
    exact Real.rpow_le_rpow_of_exponent_le hq.le (by dsimp [N]; linarith only [hT])
  have hj : (q^J)⁻¹ ≤ E := by
    rw [← Real.rpow_natCast q J,← Real.rpow_neg hq0.le]
    exact Real.rpow_le_rpow_of_exponent_le hq.le (by dsimp [N]; linarith only [hJ])
  have hcoef : 0≤(2:ℝ)^(3*t)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hraw : 2/Real.sqrt (q^T)+((2:ℝ)^(3*t)-1)*(q^J)⁻¹ ≤ C*E := by
    have h₁ := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤2)
    have h₂ := mul_le_mul_of_nonneg_left hj hcoef
    dsimp only [C]
    linarith [show 2/Real.sqrt (q^T) = 2*(1/Real.sqrt (q^T)) by ring]
  have hnon : 0≤2/Real.sqrt (q^T)+((2:ℝ)^(3*t)-1)*(q^J)⁻¹ :=
    add_nonneg (by positivity) (mul_nonneg hcoef (by positivity))
  apply (Real.rpow_le_rpow hnon hraw (one_div_nonneg.mpr hnpos.le)).trans
  rw [Real.mul_rpow (zero_le_one.trans hC) hE.le]
  have heq : E^(1/N)=q^(-u*(n:ℝ)) := by
    rw [show E=q^(-u*(n:ℝ)*N) from rfl,← Real.rpow_mul hq0.le]
    congr 1
    field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hC
    ((div_le_one hnpos).mpr hN)) (by positivity)

end SuperPolyChar2.Part41m
