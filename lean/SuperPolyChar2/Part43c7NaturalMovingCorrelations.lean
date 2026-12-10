import SuperPolyChar2.Part43c6MovingBlocks

/-! # Moving Möbius and Liouville averages on the natural almost-prime layers -/

namespace SuperPolyChar2.Part43c

open Polynomial Finset Filter
open Char2Chowla.Part27a1 SuperPolyChar2.Part40f
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Field K] [CharP K 2] in
private theorem divisor_pos (s : ℕ) : 0 < windowDivisor K s := by
  unfold windowDivisor
  positivity

omit [Field K] [CharP K 2] in
private theorem fit_window (n s : ℕ) : s*(n/windowDivisor K s) ≤ n := by
  have he : s ≤ windowDivisor K s := (Nat.le_succ s).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  exact (Nat.mul_le_mul_right _ he).trans (Nat.mul_div_le n _)

private theorem scaled_missing_eventually (s : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      (n:ℝ)*((missing K (s+1) n (windowLow n) (n/windowDivisor K (s+1))).card:ℝ) ≤
        C*(qK K:ℝ)^n*(Real.log (Real.log n))^s := by
  let M := windowDivisor K (s+1)
  let T : ℝ := Real.log 12 + 2 + M
  have hM : 0<M := divisor_pos _
  have hMr : 0<(M:ℝ) := by exact_mod_cast hM
  have h12 := Real.log_nonneg (by norm_num : (1:ℝ)≤12)
  have hT : 0<T := by dsimp only [T]; linarith only [h12,hMr]
  refine ⟨(M:ℝ)*T^s,by positivity,?_⟩
  have hU := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))).eventually_ge_atTop 1
  filter_upwards [windowLow_eventually (s+1),windowLow_eventually M,hU,eventually_ge_atTop 4]
    with n hs hm hu hn
  let lo := windowLow n
  let hi := n/M
  let U := Real.log (Real.log n)
  change 1 ≤ U at hu
  change (n:ℝ)*((missing K (s+1) n lo hi).card:ℝ) ≤ _
  have hlo : 1 ≤ lo := windowLow_pos n
  have hlo' : 1 ≤ (lo:ℝ) := by exact_mod_cast hlo
  have hwin : lo ≤ hi := (Nat.le_div_iff_mul_le hM).mpr (by simpa only [Nat.mul_comm] using hm.le)
  have hgeom : n+1 ≤ (hi+1)*M := by
    have ha := Nat.mod_lt n hM
    have hb := Nat.mod_add_div n M
    dsimp only [hi]
    rw [Nat.add_mul,one_mul,Nat.mul_comm (n/M) M]
    omega
  have hgeom' : (n:ℝ)+1 ≤ ((hi:ℝ)+1)*(M:ℝ) := by exact_mod_cast hgeom
  have hhi : 0<(hi:ℝ)+1 := by positivity
  have hfrac : ((n:ℝ)+1)/(hi+1:ℝ) ≤ M := (div_le_iff₀ hhi).mpr (by linarith only [hgeom'])
  have hlog : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hlow := Real.log_le_log (by linarith only [hlo'] : 0<(lo:ℝ)) (windowLow_log hn)
  rw [Real.log_mul (by norm_num) hlog.ne'] at hlow
  have hbase : Real.log lo+1+((n:ℝ)+1)/(hi+1:ℝ) ≤ T*U := by
    have hmult := mul_nonneg (show 0≤Real.log 12+1+(M:ℝ) by linarith only [h12,hMr]) (sub_nonneg.mpr hu)
    change Real.log lo ≤ Real.log 12+U at hlow
    dsimp only [T]
    nlinarith only [hmult,hlow,hfrac]
  have hbase0 : 0≤Real.log lo+1+((n:ℝ)+1)/(hi+1:ℝ) := by
    have := Real.log_nonneg hlo'
    positivity
  have hpow := pow_le_pow_left₀ hbase0 hbase s
  rw [mul_pow] at hpow
  have hraw := missing_upper_finite (K:=K) hs hlo hwin
  let m := ((missing K (s+1) n lo hi).card:ℝ)
  have hgeom'' : (n:ℝ) ≤ (M:ℝ)*(hi+1:ℝ) := by linarith only [hgeom']
  calc (n:ℝ)*m ≤ ((M:ℝ)*(hi+1:ℝ))*m := mul_le_mul_of_nonneg_right hgeom'' (by dsimp [m]; positivity)
    _ = (M:ℝ)*((hi+1:ℝ)*m) := by ring
    _ ≤ (M:ℝ)*((qK K:ℝ)^n*(T^s*U^s)) := mul_le_mul_of_nonneg_left
      (hraw.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) hMr.le
    _ = _ := by ring

private theorem scaled_marked_sum_eventually (s : ℕ) (f : K[X]→ℤ) (hf : FullRealShiftTypeII f) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      let lo := windowLow n
      let hi := n/windowDivisor K s
      ∀ h : K[X], h≠0 → h.natDegree≤n+1 →
      (n:ℝ)*|∑ j ∈ Icc 1 s, ∑ B ∈ Icc lo hi,
        markedBlock (primeRange K (Icc lo hi)) s n B j (fun F => (f (F+h):ℝ))| ≤
        ((C:ℝ)*(qK K:ℝ)^n) := by
  obtain ⟨C,hC,H⟩ := marked_blocks_eventually s f hf
  refine ⟨(s+1:ℝ)*C,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop 1] with n hn hn1 lo hi h hh hd
  have hnpos : 0<(n:ℝ) := by exact_mod_cast hn1
  let b j B := markedBlock (primeRange K (Icc lo hi)) s n B j (fun F => (f (F+h):ℝ))
  let t := C*(qK K:ℝ)^n/(n:ℝ)^2
  have ht : 0≤t := by dsimp [t]; positivity
  have hcard : ((Icc lo hi).card:ℝ) ≤ n := by
    have hi' : hi≤n := Nat.div_le_self ..
    have lo' : 1≤lo := windowLow_pos n
    exact_mod_cast (show (Icc lo hi).card ≤ n by rw [Nat.card_Icc]; omega)
  have hb (j : ℕ) (hj : j ∈ Icc 1 s) : |∑ B ∈ Icc lo hi,b j B| ≤ (n:ℝ)*t := calc
    _ ≤ ∑ B ∈ Icc lo hi,|b j B| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _B ∈ Icc lo hi,t := sum_le_sum (fun B hB => hn j hj B hB h hh hd)
    _ ≤ _ := by simpa only [sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hcard ht
  have hbb : |∑ j ∈ Icc 1 s, ∑ B ∈ Icc lo hi,b j B| ≤ (s:ℝ)*((n:ℝ)*t) := calc
    _ ≤ ∑ j ∈ Icc 1 s, |∑ B ∈ Icc lo hi,b j B| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _j ∈ Icc 1 s, (n:ℝ)*t := sum_le_sum hb
    _ = _ := by simp [Nat.card_Icc]
  calc _ ≤ (n:ℝ)*((s:ℝ)*((n:ℝ)*t)) := mul_le_mul_of_nonneg_left hbb hnpos.le
    _ = (s:ℝ)*(C*(qK K:ℝ)^n) := by dsimp only [t]; field_simp
    _ ≤ _ := by nlinarith only [mul_nonneg hC.le (show 0≤(qK K:ℝ)^n by positivity)]

/-- Natural counting measure with multiplicity in Ω and each polynomial
counted once. The implied constant and threshold are uniform over all
nonzero shifts of degree at most n+1. -/
theorem natural_layer_moving (s : ℕ) (f : K[X]→ℤ) (hbounded : ∀ z, |f z|≤1)
    (hf : FullRealShiftTypeII f) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h≠0 → h.natDegree≤n+1 →
      |(∑ F ∈ layer K n (s+1), (f (F+h):ℝ))/((layer K n (s+1)).card:ℝ)| ≤
        C*(Real.log (Real.log n)/Real.log n)^s := by
  obtain ⟨M,hM,HM⟩ := scaled_missing_eventually (K:=K) s
  obtain ⟨B,hB,HB⟩ := scaled_marked_sum_eventually (s+1) f hf
  let D := (2*(s+1).factorial:ℝ)*2^s
  have hD : 0<D := by dsimp only [D]; positivity
  refine ⟨(M+B)*D,by positivity,?_⟩
  have hU := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))).eventually_ge_atTop 1
  filter_upwards [HM,HB,layer_lower_eventually (K:=K) s,hU,eventually_ge_atTop 4] with n hm hb hd hu hn h hh hdeg
  let lo := windowLow n
  let hi := n/windowDivisor K (s+1)
  let g (F : K[X]) := (f (F+h):ℝ)
  let S := layer K n (s+1)
  let X := (S.card:ℝ)
  let Q := (qK K:ℝ)^n
  let L := Real.log (n:ℝ)
  let U := Real.log L
  change 1≤U at hu
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hQ : 0<Q := by dsimp only [Q]; exact pow_pos qK_cast_pos _
  have hUs : 1≤U^s := one_le_pow₀ hu
  have htmp : |∑ F ∈ missing K (s+1) n lo hi,g F| ≤ ((missing K (s+1) n lo hi).card:ℝ) := calc
    _ ≤ ∑ F ∈ missing K (s+1) n lo hi,|g F| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _F ∈ missing K (s+1) n lo hi,(1:ℝ) := sum_le_sum (fun F _ => by
      dsimp only [g]; exact_mod_cast hbounded (F+h))
    _ = _ := by simp
  have hraw : (n:ℝ)*|∑ F ∈ S,g F| ≤ (M+B)*Q*U^s := by
    change (n:ℝ)*|∑ F ∈ layer K n (s+1),g F| ≤ _
    rw [layer_sum_decomposition (s+1) n lo hi (fit_window n (s+1))]
    have hb' := hb h hh hdeg
    have hm' := (mul_le_mul_of_nonneg_left htmp hn'.le).trans hm
    have hstep := mul_le_mul_of_nonneg_left (abs_add_le
      (∑ F ∈ missing K (s+1) n lo hi,g F) (∑ j ∈ Icc 1 (s+1), ∑ d ∈ Icc lo hi,
        markedBlock (primeRange K (Icc lo hi)) (s+1) n d j g)) hn'.le
    apply hstep.trans
    dsimp only [g,lo,hi,Q,L,U] at *
    rw [mul_add]
    linarith only [hm',hb',mul_le_mul_of_nonneg_left hUs (mul_nonneg hB.le hQ.le)]
  change Q*L^s ≤ D*(n:ℝ)*X at hd
  have hX : 0<X := by
    by_contra! hx
    have hb' := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hD.le hn'.le) hx
    linarith only [hd,hb',mul_pos hQ (pow_pos hL s)]
  change |(∑ F ∈ S,g F)/X| ≤ (M+B)*D*(U/L)^s
  rw [abs_div,abs_of_pos hX,div_le_iff₀ hX]
  apply (le_of_mul_le_mul_left (a:=(n:ℝ)) _ hn')
  apply hraw.trans
  have hqdiv := (le_div_iff₀ (pow_pos hL s)).mpr hd
  calc (M+B)*Q*U^s ≤ (M+B)*(D*(n:ℝ)*X/L^s)*U^s :=
         mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqdiv (by positivity)) (by positivity)
    _ = _ := by rw [div_pow]; ring

theorem natural_mobius_almost_primes (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h≠0 → h.natDegree≤n+1 →
      |(∑ F ∈ layer K n r, (muK (F+h):ℝ))/((layer K n r).card:ℝ)| ≤
        C*(Real.log (Real.log n)/Real.log n)^(r-1) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
  simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel] using
    natural_layer_moving (K:=K) s muK abs_muK_le_one full_mobius_typeII_real

theorem natural_liouville_almost_primes (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h≠0 → h.natDegree≤n+1 →
      |(∑ F ∈ layer K n r, (lambdaK (F+h):ℝ))/((layer K n r).card:ℝ)| ≤
        C*(Real.log (Real.log n)/Real.log n)^(r-1) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
  have habs (F : K[X]) : |lambdaK F|≤1 := by unfold lambdaK; split_ifs <;> simp
  simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel] using
    natural_layer_moving (K:=K) s lambdaK habs full_liouville_typeII_real

end SuperPolyChar2.Part43c
