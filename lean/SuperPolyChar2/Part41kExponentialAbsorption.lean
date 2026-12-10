import SuperPolyChar2.Part41bDistinctWitnessMoments

/-! # Power-saving normalization of the distinct-witness mean and variance -/

namespace SuperPolyChar2.Part41k

open Polynomial Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part32c SuperPolyChar2.Part41b
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Any strict loss in the exponent absorbs a fixed polynomial prefactor. -/
theorem absorb_q_polynomial {q a δ C : ℝ} (hq : 1<q) (ha : δ<a) (Cpos : 0<C) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^p*q^(-a*(n:ℝ)) ≤ q^(-δ*(n:ℝ)) := by
  have hlog := Real.log_pos hq
  have H := (isLittleO_pow_exp_pos_mul_atTop p (mul_pos (sub_pos.mpr ha) hlog)).bound
    (one_div_pos.mpr Cpos)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually H] with n hn
  change ‖(n:ℝ)^p‖ ≤ 1/C*‖Real.exp ((a-δ)*Real.log q*n)‖ at hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le] at hn
  have h₁ : C*(n:ℝ)^p ≤ Real.exp ((a-δ)*Real.log q*n) := by
    have h := mul_le_mul_of_nonneg_left hn Cpos.le
    rwa [← mul_assoc,mul_one_div_cancel Cpos.ne',one_mul] at h
  rw [Real.rpow_def_of_pos (by linarith only [hq]), Real.rpow_def_of_pos (by linarith only [hq])]
  apply (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans_eq
  rw [←Real.exp_add]
  congr 1
  ring

theorem inv_witnessMean_le {k T : ℕ} (hT : 1≤T) (hk : 2*k ≤ Iq K T) :
    0 < distinctWitnessMean K k T ∧ 1/(distinctWitnessMean K k T) ≤ (4*(T:ℝ))^k := by
  have h := distinctPrimeTuples_density_lb (K:=K) hT hk
  rw [distinctPrimeTuples_card] at h
  have hq : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have hr : (qK K:ℝ)^(k*T) ≤ (4*(T:ℝ))^k*((Iq K T).descFactorial k:ℝ) := by exact_mod_cast h
  have hd : 0<(Iq K T).descFactorial k := Nat.descFactorial_pos.mpr (by omega)
  have hd' : 0<((Iq K T).descFactorial k:ℝ) := by exact_mod_cast hd
  unfold distinctWitnessMean
  refine ⟨by positivity,?_⟩
  rw [one_div_div,div_le_iff₀ hd']
  exact hr

theorem axes_lower {k r : ℕ} {h : Fin k → K[X]} (hinj : Function.Injective h) (hr : 1≤r)
    (hI : 2*k.choose 2 ≤ Iq K r) :
    (qK K:ℝ)^r ≤ 4*(r:ℝ)*((shiftAxes r h).card:ℝ) := by
  have ha := shiftAxes_card (r:=r) hinj
  have hh : Iq K r ≤ 2*(shiftAxes r h).card := by omega
  exact_mod_cast (calc qK K^r ≤ 2*(r*Iq K r) := Iq_lower_bound hr
    _ ≤ 2*(r*(2*(shiftAxes r h).card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)
    _ = _ := by ring)

/-- Finite estimate with the diagonal variance expressed in terms of q and r.
All inverse witness-density factors are bounded by (4T)^k. -/
theorem normalize_transfer {k r T d : ℕ} {h : Fin k → K[X]} (hinj : Function.Injective h)
    (hr : 1≤r) (hT : 1≤T) (hmarks : 2*k≤Iq K T) (haxes : 2*k.choose 2≤Iq K r)
    {E : ℝ} (hE : 0≤E) :
    E/distinctWitnessMean K k T + Real.sqrt ((((d/T:ℕ):ℝ)^k)^2 /
        (((shiftAxes r h).card:ℝ)*(distinctWitnessMean K k T)^2)) ≤
      (4*(T:ℝ))^k * (E + ((d/T:ℕ):ℝ)^k * (2*(r:ℝ))/Real.sqrt ((qK K:ℝ)^r)) := by
  let u := distinctWitnessMean K k T
  let b := ((d/T:ℕ):ℝ)^k
  let N := ((shiftAxes r h).card:ℝ)
  let Q := (qK K:ℝ)^r
  have hq : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
  have hQ : 0<Q := pow_pos hq _
  have hb : 0≤b := by dsimp [b]; positivity
  obtain ⟨hu,hui⟩ := inv_witnessMean_le (K:=K) hT hmarks
  change 0<u at hu
  change 1/u ≤ _ at hui
  have hr' : 1≤(r:ℝ) := by exact_mod_cast hr
  have ha : Q ≤ 4*(r:ℝ)*N := axes_lower hinj hr haxes
  have hN : 0<N := by
    by_contra! hz
    linarith only [ha,hQ,mul_nonpos_of_nonneg_of_nonpos (show 0≤4*(r:ℝ) by positivity) hz]
  have hs : Real.sqrt Q ≤ 2*(r:ℝ)*Real.sqrt N := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (show 0≤4*(r:ℝ) by positivity)) hN.le
    nlinarith only [Real.sq_sqrt hN.le,ha,h,show (2*(r:ℝ)*Real.sqrt N)^2=4*(r:ℝ)^2*N by
      rw [mul_pow,Real.sq_sqrt hN.le];ring]
  have hsinv : 1/Real.sqrt N ≤ 2*(r:ℝ)/Real.sqrt Q :=
    (div_le_div_iff₀ (Real.sqrt_pos.mpr hN) (Real.sqrt_pos.mpr hQ)).mpr (by simpa only [one_mul] using hs)
  change E/u + Real.sqrt (b^2/(N*u^2)) ≤ _
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hb,Real.sqrt_mul hN.le,Real.sqrt_sq hu.le]
  calc E/u+b/(Real.sqrt N*u) = (1/u)*(E+b*(1/Real.sqrt N)) := by ring
    _ ≤ (4*(T:ℝ))^k * (E+b*(2*(r:ℝ)/Real.sqrt Q)) := mul_le_mul hui
      (add_le_add_right (mul_le_mul_of_nonneg_left hsinv hb) E) (by positivity) (by positivity)
    _ = _ := by dsimp only [Q,b]; ring

theorem inv_nat_pow (q : ℝ) (hq : 0<q) (r : ℕ) : 1/q^r=q^(-(r:ℝ)) := by
  rw [Real.rpow_neg hq.le,Real.rpow_natCast,one_div]

theorem inv_sqrt_nat_pow (q : ℝ) (hq : 0<q) (r : ℕ) : 1/Real.sqrt (q^r)=q^(-(r:ℝ)/2) := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul hq.le,one_div,←Real.rpow_neg hq.le]
  congr 1; ring

/-- A pointwise polynomial majorant for the complete mean-square and squarefull
error. The input local rate and both auxiliary linear degrees retain their
full exponent until the final absorption. -/
theorem axis_errors_polynomial {k n r T d H : ℕ} {h : Fin k → K[X]}
    (hinj : Function.Injective h) (hn : 1≤n) (hr : 1≤r) (hT : 1≤T)
    (hrn : r≤n) (hTn : T≤n) (hdn : d≤n)
    (hmarks : 2*k≤Iq K T) (haxes : 2*k.choose 2≤Iq K r)
    {C u ε : ℝ} (hC : 0≤C) (hε : 0≤ε) (hu : 0≤u)
    (hlocal : ε ≤ C*(qK K:ℝ)^(-u*n))
    (har : 2*u*n ≤ r) (haH : 2*u*n ≤ H) (haT : u*n ≤ T) :
    (((d/T:ℕ):ℝ)^k * (ε+k*(12*(qK K:ℝ)^(-(H:ℝ)/2)+1/(qK K:ℝ)^r)+
        (((k-1)*((r+n)/T):ℕ):ℝ)/(qK K:ℝ)^T))/distinctWitnessMean K k T +
      Real.sqrt ((((d/T:ℕ):ℝ)^k)^2 /
        (((shiftAxes r h).card:ℝ)*(distinctWitnessMean K k T)^2)) ≤
      (4^k*(C+15*k+2))*(n:ℝ)^(2*k+1)*(qK K:ℝ)^(-u*n) := by
  let q : ℝ := qK K
  let W : ℝ := q^(-u*(n:ℝ))
  let w : ℝ := ((d/T:ℕ):ℝ)^k
  have hq : 1≤q := by dsimp only [q]; exact_mod_cast (show 1≤qK K from Fintype.card_pos)
  have hqp : 0<q := zero_lt_one.trans_le hq
  have hW : 0≤W := Real.rpow_nonneg hqp.le _
  have hw0 : 0≤w := by dsimp [w]; positivity
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have h₁ : q^(-(H:ℝ)/2) ≤ W := Real.rpow_le_rpow_of_exponent_le hq (by linarith only [haH])
  have hur := mul_nonneg hu (Nat.cast_nonneg n : 0≤(n:ℝ))
  have h₂ : 1/q^r ≤ W := by
    rw [inv_nat_pow q hqp]; exact Real.rpow_le_rpow_of_exponent_le hq (by linarith only [har,hur])
  have h₃ : 1/q^T ≤ W := by
    rw [inv_nat_pow q hqp]; exact Real.rpow_le_rpow_of_exponent_le hq (by linarith only [haT])
  have h₄ : 1/Real.sqrt (q^r) ≤ W := by
    rw [inv_sqrt_nat_pow q hqp]; exact Real.rpow_le_rpow_of_exponent_le hq (by linarith only [har])
  have hshared : (((k-1)*((r+n)/T):ℕ):ℝ) ≤ 2*(k:ℝ)*n := by
    exact_mod_cast (calc (k-1)*((r+n)/T) ≤ k*(r+n) := Nat.mul_le_mul (Nat.sub_le ..) (Nat.div_le_self ..)
      _ ≤ k*(n+n) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hrn n)
      _ = _ := by ring)
  have herr : ε+k*(12*q^(-(H:ℝ)/2)+1/q^r)+(((k-1)*((r+n)/T):ℕ):ℝ)/q^T ≤
      (C+13*(k:ℝ)+2*(k:ℝ)*n)*W := by
    rw [div_eq_mul_one_div (((k-1)*((r+n)/T):ℕ):ℝ)]
    have hdiag := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤12)) h₂)
      (Nat.cast_nonneg (α:=ℝ) k)
    have hshare := mul_le_mul hshared h₃ (by positivity) (by positivity)
    change ε ≤ C*W at hlocal
    linarith only [hdiag,hshare,hlocal]
  have hw : w ≤ (n:ℝ)^k := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.div_le_self d T).trans hdn) _
  have hnT : (4*(T:ℝ))^k ≤ 4^k*(n:ℝ)^k := by
    rw [←mul_pow]; apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hTn) (by norm_num)
  have he0 : 0≤ε+k*(12*q^(-(H:ℝ)/2)+1/q^r)+(((k-1)*((r+n)/T):ℕ):ℝ)/q^T := by positivity
  have he := normalize_transfer (d:=d) hinj hr hT hmarks haxes (mul_nonneg hw0 he0)
  apply he.trans
  change (4*(T:ℝ))^k * (w*_+w*(2*(r:ℝ))/Real.sqrt (q^r)) ≤ _
  rw [div_eq_mul_one_div (w*(2*(r:ℝ)))]
  have hrd : 2*(r:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hrn
  have hdiag := mul_le_mul (mul_le_mul hw hrd (by positivity) (by positivity)) h₄ (by positivity) (by positivity)
  apply (mul_le_mul hnT (add_le_add (mul_le_mul hw herr he0 (by positivity)) hdiag) (by positivity) (by positivity)).trans
  have hcn := mul_le_mul_of_nonneg_left hn' (show 0≤C+13*(k:ℝ) by positivity)
  have hlin : C+13*(k:ℝ)+2*(k:ℝ)*n+2*n ≤ (C+15*(k:ℝ)+2)*n := by linarith only [hcn]
  calc _ = 4^k*((n:ℝ)^k)^2 *((C+13*(k:ℝ)+2*(k:ℝ)*n+2*n)*W) := by ring
    _ ≤ 4^k*((n:ℝ)^k)^2 *(((C+15*(k:ℝ)+2)*n)*W) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlin hW) (by positivity)
    _ = _ := by rw [pow_succ (n:ℝ) (2*k),Nat.mul_comm 2 k,pow_mul];dsimp only [W,q];ring

/-- Elementary supply of arbitrarily many axes or markers at every large degree. -/
theorem Iq_le_from_degree (M r : ℕ) (hr : 4≤r) (hM : 2*M≤r) : M ≤ Iq K r := by
  have hpow : ∀ s : ℕ, 4 ≤ s → s^2 ≤ 2^s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ s hs ih =>
      rw [pow_succ 2 s]
      have hx : 3*s ≤ s*s := Nat.mul_le_mul_right s (by omega)
      nlinarith only [ih,hx,hs]
  have hq : 2≤qK K := two_le_qK
  have hu := ((hpow r hr).trans (Nat.pow_le_pow_left hq r)).trans (Iq_lower_bound (K:=K) (show 1≤r by omega))
  have hdiv : r ≤ 2*Iq K r := Nat.le_of_mul_le_mul_left (a:=r) (by nlinarith only [hu]) (by omega)
  omega

end SuperPolyChar2.Part41k
