import SuperPolyChar2.Part41k3MovingExponential

/-! # Best linear rates of the one- and two-point integer schedules -/
namespace SuperPolyChar2.Part44a
open Filter Polynomial Char2Chowla.Part27a1 Part41j Part41k
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

def divisor (k : ℕ) := 8*8^(bins k)+8*k+2

omit [CharP K 2] in
/-- The target-surjectivity, variance and squarefull constraints give a
dual certificate for the exponent of the existing schedule. -/
theorem schedule_upper {k n r T H d m J : ℕ} {u : ℝ}
    (G : Schedule K k n r T H d m J u) :
    (divisor k:ℝ)*u*n+3≤n := by
  have geo : 4*T+4*k*H+r+3≤n := by
    nlinarith only [G.odd,G.split,G.target]
  have hgeo : 4*(T:ℝ)+4*(k:ℝ)*H+r+3≤n := by exact_mod_cast geo
  have hH := mul_le_mul_of_nonneg_left G.squarefull_rate (show 0≤4*(k:ℝ) by positivity)
  dsimp only [divisor]
  push_cast
  have hT := G.cubic_rate
  push_cast at hT
  nlinarith only [hgeo,hH,G.variance_rate,hT]

private def unit (k n : ℕ) := (n-16)/divisor k

private def params (k n : ℕ) : Part41m.Parameters :=
  let w := unit k n
  let r := 2*w+(n+1)%2
  let d := (n+r)/2
  ⟨r,2*8^(bins k)*w,2*w,8^(bins k)*w,d,n-d⟩

private theorem discrete {n k : ℕ} (hk : k=1 ∨ k=2) (hn : 200000≤n) :
    let p := params k n
    let w := unit k n
    n+p.r=2*p.d+1 ∧ p.d+p.m=n ∧ 16≤p.r ∧ p.r<p.T ∧ p.r≤p.d ∧ p.H<p.T ∧
    k*p.T≤p.d ∧ k*p.T≤p.m ∧ 2*p.T+(2+2*k*p.H)≤p.m ∧
    p.d-p.T+p.J+(2+2*k*p.H)≤p.m ∧ p.J≤p.T ∧ 1≤w ∧ n≤divisor k*w+2*divisor k := by
  rcases hk with rfl | rfl <;> norm_num [params,unit,divisor,bins] <;> omega

private theorem integral_schedule {k n : ℕ} (hk : k=1 ∨ k=2) (hn : 200000≤n) :
    let p := params k n
    Schedule K k n p.r p.T p.H p.d p.m p.J ((unit k n:ℝ)/n) := by
  let p := params k n
  let w := unit k n
  have hn' : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
  have rate : (w:ℝ)/n*n=w := div_mul_cancel₀ _ hn'
  have h₂ : 2*((w:ℝ)/n)*n=2*w := by rw [mul_assoc,rate]
  obtain ⟨ho,hs,hr,hm,hd,hH,hc,hcrt,ht,hj,hjt,hw,_⟩ := discrete hk hn
  have haxes : 2*k.choose 2+2 ≤ 32 := by rcases hk with rfl|rfl <;> decide
  have hmarks : 2*k ≤ 32 := by omega
  refine ⟨ho,hs,by omega,hm,hd,hH,hc,hcrt,ht,hj,hjt,
    haxes.trans (Part41m.thirty_two_le_Iq K hr),hmarks.trans (Part41m.thirty_two_le_Iq K (by omega)),
    ?_,?_,?_,?_⟩
  · change 2*((w:ℝ)/n)*n ≤ ((2*w+(n+1)%2:ℕ):ℝ)
    rw [h₂];push_cast;exact le_add_of_nonneg_right (by positivity)
  · change 2*((w:ℝ)/n)*n ≤ ((2*w:ℕ):ℝ)
    rw [h₂,Nat.cast_mul,Nat.cast_ofNat]
  · change 2*((w:ℝ)/n)*n*((8^(bins k):ℕ):ℝ) ≤ ((2*8^(bins k)*w:ℕ):ℝ)
    rw [h₂];push_cast; exact le_of_eq (by ring)
  · change ((w:ℝ)/n)*n*((8^(bins k):ℕ):ℝ) ≤ ((8^(bins k)*w:ℕ):ℝ)
    rw [rate];push_cast; exact le_of_eq (by ring)

/-- At the limiting slope the polynomial prefactor is explicit. -/
theorem walsh_at_schedule_limit {k : ℕ} (hk : k=1 ∨ k=2) {n : ℕ} (hn : 200000≤n) :
    WalshEstimate K k n
      ((4^k*((2+(2:ℝ)^(3*bins k))+15*k+2)*(qK K:ℝ)^2)*(n:ℝ)^(2*k+1)*
       (qK K:ℝ)^(-(1/(divisor k:ℝ))*n)) := by
  let q := (qK K:ℝ)
  let w := unit k n
  let D := divisor k
  let C := 4^k*((2+(2:ℝ)^(3*bins k))+15*k+2)
  have hp := discrete hk hn
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hw,hbound⟩ := hp
  have hw' : 0<(w:ℝ) := by exact_mod_cast (by omega : 0<unit k n)
  have hn' : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hq : 1≤q := by dsimp only [q];exact_mod_cast (show 1≤qK K from Fintype.card_pos)
  have hD : 0<(D:ℝ) := by dsimp only [D,divisor];positivity
  have hb : (n:ℝ)≤D*(w:ℝ)+2*D := by exact_mod_cast hbound
  have hsmall : (n:ℝ)/(D:ℝ) ≤ w+2 := (div_le_iff₀ hD).mpr (by linarith only [hb])
  have hweight : q^(-((w:ℝ)/n)*n) ≤ q^2*q^(-(1/(D:ℝ))*n) := by
    rw [←Real.rpow_natCast q 2,←Real.rpow_add (by linarith : 0<q)]
    apply Real.rpow_le_rpow_of_exponent_le hq
    rw [neg_mul,div_mul_cancel₀ _ hn'.ne',neg_mul,one_div_mul_eq_div]
    norm_num
    linarith only [hsmall]
  have G := integral_schedule (K:=K) hk hn
  have H := finite_schedule_bound G (by omega : 1≤n) (by omega : 1≤k) (div_pos hw' hn')
  intro h hi hd χ
  apply (H h hi hd χ).trans
  change C*(n:ℝ)^(2*k+1)*_ ≤ C*q^2*(n:ℝ)^(2*k+1)*_
  have hC : 0≤C*(n:ℝ)^(2*k+1) := by dsimp only [C];positivity
  exact (mul_le_mul_of_nonneg_left hweight hC).trans_eq (by ring)

/-- Every strict interior exponent absorbs the polynomial prefactor. -/
theorem walsh_below_schedule_limit {k : ℕ} (hk : k=1 ∨ k=2) {δ : ℝ} (hδ : δ<1/(divisor k:ℝ)) :
    ∀ᶠ n : ℕ in atTop, WalshEstimate K k n ((qK K:ℝ)^(-δ*n)) := by
  have hq : 1<(qK K:ℝ) := by exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  have hC : 0<4^k*((2+(2:ℝ)^(3*bins k))+15*k+2)*(qK K:ℝ)^2 := by positivity
  filter_upwards [absorb_q_polynomial hq hδ hC (2*k+1),eventually_ge_atTop 200000]
    with n hpoly hn h hi hd χ
  exact (walsh_at_schedule_limit (K:=K) hk hn h hi hd χ).trans hpoly

theorem one_point_walsh {δ : ℝ} (hδ : δ<1/74) :
    ∀ᶠ n : ℕ in atTop, WalshEstimate K 1 n ((qK K:ℝ)^(-δ*n)) :=
  walsh_below_schedule_limit (Or.inl rfl) (by norm_num [divisor,bins]; exact hδ)

theorem two_point_walsh {δ : ℝ} (hδ : δ<1/4114) :
    ∀ᶠ n : ℕ in atTop, WalshEstimate K 2 n ((qK K:ℝ)^(-δ*n)) :=
  walsh_below_schedule_limit (Or.inr rfl) (by norm_num [divisor,bins]; exact hδ)

end SuperPolyChar2.Part44a
