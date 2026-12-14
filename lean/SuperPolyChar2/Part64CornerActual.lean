import SuperPolyChar2.Part64CornerGeometry

/-!
# The true gated corner for unequal degrees

The proof uses the formal reciprocal-energy estimate at scale n with
the actual count on MonicDegK K (n-1). The moving gate may have a
degree-n divisor: that event is empty on the physical box. Its Euler
mass is still included in the ideal tail.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Asymptotics
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S94Ch3
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK
set_option maxHeartbeats 1100000

private theorem hb_budget {q : ℝ} (hq : 1<q) :
    ∀ᶠ n : ℕ in atTop, 4*(n:ℝ)^2*q^(-(1/100:ℝ)*n) ≤ q^(-(1/200:ℝ)*n) := by
  have q₀ : 0<q := by linarith
  have b₀ : 0<(1/200:ℝ)*Real.log q := mul_pos (by norm_num) (Real.log_pos hq)
  have H := (isLittleO_pow_exp_pos_mul_atTop 2 b₀).bound (show (0:ℝ)<1/4 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually H] with n hn
  change ‖(n:ℝ)^2‖ ≤ (1/4:ℝ)*‖Real.exp ((1/200:ℝ)*Real.log q*n)‖ at hn
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (Real.exp_pos _).le] at hn
  rw [Real.rpow_def_of_pos q₀,Real.rpow_def_of_pos q₀]
  refine (mul_le_mul_of_nonneg_right
    (show 4*(n:ℝ)^2 ≤ Real.exp ((1/200:ℝ)*Real.log q*n) by linarith) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- Exact reciprocal row on every positive-width short tag. The
normalization still averages, not sums, the nonzero Fourier modes. -/
theorem unequal_corner_tag_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ i j : ℕ, 499*n ≤ 1000*i → 1000*i ≤ 501*n →
        499*n ≤ 1000*j → 1000*j ≤ 501*n →
        ∀ C ∈ compactLowShortTags H (n/2500), n-1 < i+j+C.natDegree →
          |tagDeviation (n-1) H i j C| ≤ (qK K:ℝ)^(-(1/200:ℝ)*n) := by
  let q : ℝ := qK K
  have q1 : 1<q := by linarith [qK_cast_ge_two (K:=K)]
  have q0 : 0<q := by linarith
  filter_upwards [corner_signed_rows_uniform K, hb_budget q1,
    eventually_ge_atTop 20000] with n Rows Abs hn
  intro H hH dh i j li ui lj uj C hc cross
  obtain ⟨hm,t⟩ := mem_filter.mp hc
  obtain ⟨cm,cd⟩ := (mem_monicDivisorsK hH.ne_zero).mp (mem_filter.mp hm).1
  have P := unequal_corner_chamber (show 5000≤n by omega) li ui lj uj t cross
  dsimp only at P
  let Q := ((i:ℝ)+1)^2 * q^(i+j-305*(n/10000))
  have R (η : K[X]) (ne : η≠0) (ed : η.natDegree < j-(n-1-i-C.natDegree)) :
      (∑ E∈cornerModuli H j,
        |if em : E.Monic then cornerMobiusRow H em (AdjoinRoot.mk E (η*(H/ₘ C))) i else 0|)≤Q :=
    Rows hH.ne_zero dh.le cm cd ne (by omega) (by omega) li ui lj uj
  have cr : n-1 < i+C.natDegree+j := by omega
  rw [corner_tag_of_count P.1 cr, abs_div, abs_of_pos (pow_pos q0 _)]
  apply (div_le_div_of_nonneg_right (corner_countDiff_abs_le cm cd P.1 cr (by positivity) R)
    (pow_nonneg q0.le (n-1))).trans
  have powB : q^(i+j-305*(n/10000))/q^(n-1) ≤ q^(-(1/100:ℝ)*n) := by
    rw [←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_sub q0]
    apply Real.rpow_le_rpow_of_exponent_le q1.le
    have N : 100*(i+j-305*(n/10000))+n ≤ 100*(n-1) := by omega
    have Nr : (100:ℝ)*((i+j-305*(n/10000):ℕ):ℝ)+n ≤ 100*((n-1:ℕ):ℝ) := by exact_mod_cast N
    linarith only [Nr]
  have ip : ((i:ℝ)+1)^2≤4*(n:ℝ)^2 := by
    have I : (i:ℝ)≤n := by exact_mod_cast (show i≤n by omega)
    have N : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    calc
      _ ≤ (2*(n:ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith only [I,N]) 2
      _ = _ := by ring
  dsimp only [Q]
  rw [mul_div_assoc]
  exact (mul_le_mul ip powB (by positivity) (by positivity)).trans Abs

/-- Uniform difference between the actual and Euler rows after
truncating the genuine gate (at scale n, not n-1). -/
theorem unequal_gate_tail (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∃ C : ℝ, 0<C ∧ ∀ {n i j : ℕ} {H : K[X]}, 2 ≤ n → H.Monic → H.natDegree=n →
      |errorCell (n-1) H i j-shortTagError (n-1) H i j (n/2500)| ≤
        C*(qK K:ℝ)^(-(77/200000:ℝ)*n) := by
  let η : ℝ := 1/200000
  have hη : 0<η := by unfold η; norm_num
  obtain ⟨C,c0,HC⟩ := tauK_le_const_mul_rpow (K:=K) hη
  let q : ℝ := qK K
  have q0 : 0<q := qK_cast_pos (K:=K)
  have q1 : 1≤q := by linarith [qK_cast_ge_two (K:=K)]
  refine ⟨(C^2+1)*C*q,by positivity,?_⟩
  intro n i j h hn hm hd
  let p := q^(η*(n:ℝ))
  have p0 : 0<p := Real.rpow_pos_of_pos q0 _
  have p1 : 1≤p := Real.one_le_rpow q1 (by positivity)
  have W (F : MonicDegK K (n-1)) : |legalRows h i j F.val|≤(C*p)^2 := by
    obtain ⟨gm,gd⟩ := monic_add_full hm hd (show F.val.natDegree<n by rw [F.prop.2]; omega)
    have f1 := HC F.val F.prop.1
    have f2 := HC (F.val+h) gm
    rw [gd] at f2
    have e : η*(F.val.natDegree:ℝ) ≤ η*n := by
      apply mul_le_mul_of_nonneg_left _ hη.le
      exact_mod_cast (show F.val.natDegree≤n by rw [F.prop.2]; omega)
    have h1 : ((monicDivisorsK F.val).card:ℝ) ≤ C*p :=
      f1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q1 e) c0.le)
    apply (legalRows_tau h i j F.prop.1.ne_zero gm.ne_zero).trans
    rw [pow_two]
    exact mul_le_mul h1 f2 (Nat.cast_nonneg _) (by positivity)
  have Hh : ((monicDivisorsK h).card:ℝ)≤C*p := by simpa only [hd] using HC h hm
  have bound : (C*p)^2+1≤(C^2+1)*p^2 := by
    rw [mul_pow,add_mul,one_mul]
    exact add_le_add (le_refl _) (one_le_pow₀ p1)
  have pc : p^3=q^(3*η*n:ℝ) := by
    unfold p
    rw [←Real.rpow_mul_natCast q0.le]
    norm_num
    congr 1
    ring
  have nr : (n:ℝ)<2500*((n/2500:ℕ)+1:ℝ) := by exact_mod_cast
    (show n<2500*(n/2500+1) by omega)
  have el : 3*η*n-(n/2500:ℕ)≤1-(77/200000:ℝ)*n := by
    dsimp [η]
    linarith only [nr]
  change _ ≤ (C^2+1)*C*q*q^(-(77/200000:ℝ)*n)
  calc
    _ ≤ ((C*p)^2+1)*((monicDivisorsK h).card:ℝ)/q^(n/2500) :=
      actual_error_minus_short_tags (by omega) hm.ne_zero (by positivity) W
    _ ≤ ((C^2+1)*p^2)*(C*p)/q^(n/2500) :=
      div_le_div_of_nonneg_right (mul_le_mul bound Hh (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = (C^2+1)*C*(p^3/q^(n/2500)) := by ring
    _ = (C^2+1)*C*q^(3*η*n-(n/2500:ℕ):ℝ) := by
      rw [pc,Real.rpow_sub q0,Real.rpow_natCast]
    _ ≤ (C^2+1)*C*q^(1-(77/200000:ℝ)*n) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q1 el) (by positivity)
    _ = _ := by rw [sub_eq_add_neg,Real.rpow_add q0,Real.rpow_one,←neg_mul,←mul_assoc]

/-- Uniform pure-or-corner cell bound, after the true gate and its
truncated ideal have both been put back. No target admissibility needed
until this estimate is divided by the singular series. -/
theorem unequal_cell_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ H : K[X], H.Monic → H.natDegree=n →
      ∀ i j : ℕ, (i+j+n/2500 ≤ n-1 ∨
        (499*n ≤ 1000*i ∧ 1000*i ≤ 501*n ∧ 499*n ≤ 1000*j ∧ 1000*j ≤ 501*n)) →
      |errorCell (n-1) H i j| ≤ C*(qK K:ℝ)^(-(7/20000:ℝ)*n) := by
  obtain ⟨A,a₀,T⟩ := unequal_gate_tail K
  obtain ⟨B,b₀,D⟩ := tauK_le_const_mul_rpow (K:=K) (ε:=1/200000) (by norm_num)
  let q : ℝ := qK K
  have q₀ : 0<q := qK_cast_pos (K:=K)
  have q₁ : 1≤q := by linarith [qK_cast_ge_two (K:=K)]
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [unequal_corner_tag_uniform K, eventually_ge_atTop 2] with n N HN
  intro H hm hd i j how
  let P := errorCell (n-1) H i j
  let U := shortTagError (n-1) H i j (n/2500)
  let Z := q^(-(7/20000:ℝ)*n)
  have Z0 : 0≤Z := by unfold Z; positivity
  have t : |P-U| ≤ A*Z :=
    (T HN hm hd).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le q₁ (by nlinarith only [Nat.cast_nonneg (α:=ℝ) n])) a₀.le)
  have part : |U| ≤ ((monicDivisorsK H).card:ℝ)*q^(-(1/200:ℝ)*n) := by
    apply shortTagError_le hm.ne_zero (by positivity)
    intro C hc hc'
    rcases how with pure | ⟨i1,i2,j1,j2⟩
    · have d := (mem_filter.mp hc).2
      omega
    · exact N H hm hd i j i1 i2 j1 j2 C hc hc'
  have part' : |U| ≤ B*Z := calc
    _ ≤ (B*q^((1/200000:ℝ)*n))*q^(-(1/200:ℝ)*n) :=
      part.trans (mul_le_mul_of_nonneg_right (by simpa only [hd] using D H hm) (by positivity))
    _ = B * q^((1/200000:ℝ)*n+(-(1/200:ℝ)*n)) := by rw [Real.rpow_add q₀]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q₁
      (by nlinarith only [Nat.cast_nonneg (α:=ℝ) n])) b₀.le
  change |P|≤(A+B)*Z
  rw [show P=(P-U)+U by ring,add_mul]
  exact (abs_add_le _ _).trans (add_le_add t part')

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.unequal_corner_tag_uniform
#print axioms SuperPolyChar2.Part64.unequal_gate_tail
#print axioms SuperPolyChar2.Part64.unequal_cell_uniform
