import SuperPolyChar2.Part49a2SieveSeparation
import SuperPolyChar2.Part49bTypeIIWindow
import SuperPolyChar2.Part49c3FastSchedule
import SuperPolyChar2.Part47hSinglePrime

/-! # Transfer to the prime mean with the two signed Type I sums retained -/

namespace SuperPolyChar2.Part49b

open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part45ah Part46b Part46f Part46h Part46i Part47e Part47f Part49a
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
private theorem square_tail {n : ℕ} (hn : 1≤n) :
    squareTail K (Part49c.cutoff (qK K) n) ≤ 2*(qK K:ℝ)/(n:ℝ)^2 := by
  let Q : ℝ := qK K
  let s := Part49c.cutoff (qK K) n
  have hQ : 2≤Q := by dsimp [Q,qK]; exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  have qp : 0<Q := by linarith
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have hL := Real.log_pos (show 1<Q by linarith)
  have non := Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn)
  have fl := Nat.lt_floor_add_one (20*Real.log (n:ℝ)/Real.log Q)
  change 20*Real.log (n:ℝ)/Real.log Q < (s:ℝ)+1 at fl
  have pw : (n:ℝ)^2≤Q*Q^s := by
    rw [←Real.rpow_natCast (x:=Q),←Real.rpow_natCast (x:=(n:ℝ)),Real.rpow_def_of_pos np,
      Real.rpow_def_of_pos qp,←Real.exp_log qp,←Real.exp_add]
    apply Real.exp_le_exp.mpr;rw [Real.log_exp];push_cast
    nlinarith only [(div_lt_iff₀ hL).mp fl,non]
  have half : Q⁻¹≤1/2 := by rw [inv_eq_one_div];exact one_div_le_one_div_of_le (by norm_num) hQ
  change (Q⁻¹)^s / (1-Q⁻¹) ≤ 2*Q/(n:ℝ)^2
  rw [inv_pow,div_le_div_iff₀ (by linarith) (by positivity)]
  have sm : (Q^s)⁻¹*(n:ℝ)^2≤Q := by
    rw [mul_comm,←div_eq_mul_inv]; exact (div_le_iff₀ (pow_pos qp s)).mpr pw
  nlinarith only [sm,mul_le_mul_of_nonneg_left half qp.le]

private theorem prime_band {f : K[X]→ℤ} (gap : Part45ah.GapThird f) :
    ∀ᶠ n : ℕ in atTop, ∀ (h : K[X]) (s z : ℕ), h≠0 → h.natDegree<n →
      0 < s → logCut K n ≤ s → z ≤ roughCut n →
      ∀ α : ℕ→K[X]→ℝ, (∀ d∈Ico s z, ∀ a∈monics K (n-d), |α d a|≤(n:ℝ)+1) →
      |∑ d∈Ico s z, realPrimeLayer f h n d (α d)|/(Iq K n:ℝ) ≤ 16*((qK K:ℝ)+1)/(n:ℝ)^6 := by
  classical
  filter_upwards [logarithmic_typeII_family (ι:=ℕ) gap] with n E
  intro h s z hh dh hs slo zhi α ha
  have zn : z≤n := zhi.trans (by unfold roughCut;omega)
  have card : (Ico s z).card≤(n+1)^2 := by rw [Nat.card_Ico];nlinarith [Nat.sub_le z s]
  have B := E (Ico s z) id card (fun i hi => by
    obtain ⟨lo,up⟩ := mem_Ico.mp hi; dsimp;omega)
    h (Or.inl ⟨hh,dh⟩) α (fun _ b => if Irreducible b then 1 else 0) ha
    (fun _ _ b _ => by split <;> norm_num)
  simp only [id_eq,prime_mask] at B
  exact (div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)).trans B

private theorem separated {A B D E F R : ℝ} (H : |A-(B-D-E+F)|≤R) :
    |A|≤|B|+|D|+|E|+|F|+R := by
  have h := abs_le.mp H
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self B,neg_le_abs B,le_abs_self D,neg_le_abs D,
    le_abs_self E,neg_le_abs E,le_abs_self F,neg_le_abs F]

/-- The normalized signed averages over degree-n irreducibles are controlled by
the two actual truncated modulus sums, with an unconditional error at the fast rate. -/
theorem prime_mean_transfer {f : K[X]→ℤ} (gap : Part45ah.GapThird f) (hf : ∀ a, |f a|≤1)
    {h : K[X]} (hh : h≠0) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      |Part47h.primeMean f h n| ≤
        roughTypeIMass K f h n (Part49c.cutoff (qK K) n) (Part49c.depth n) (roughCut n)
          (Part49c.topMark (qK K) h.natDegree n)/(Iq K n:ℝ) + C*Part49c.fastRate n := by
  classical
  let Q : ℝ := qK K
  have hq : 2≤qK K := Fintype.one_lt_card
  have hQ : 2≤Q := by dsimp [Q]; exact_mod_cast hq
  have logQ : 0<Real.log Q := Real.log_pos (by linarith)
  obtain ⟨C,hC,G⟩ := Part49c.fast_geometry hq h.natDegree
  refine ⟨18*C + 1600 + 60*Q,by positivity,?_⟩
  filter_upwards [G,Part49c.parameter_bounds hq,cutoff_geometry (C:=0) le_rfl,
    prime_band gap,sqrt_gap_remainders (K:=K),Part49c.fast_factorial (K:=K)
      (c:=20/Real.log Q) (by positivity),eventually_ge_atTop (h.natDegree+1)] with n room pars geo band tri fac hn
  let s := Part49c.cutoff (qK K) n
  let z := roughCut n
  let y := Part49c.topMark (qK K) h.natDegree n
  let I : ℝ := Iq K n
  have nn : 1≤n := by omega
  have np : 0<(n:ℝ) := by exact_mod_cast nn
  have one : (1:ℝ)≤n := by exact_mod_cast nn
  have loc : Q^n≤2*((n:ℝ)*I) := by dsimp [Q,I]; exact_mod_cast Iq_lower_bound (K:=K) nn
  have ip : 0<I := by
    by_contra! bad
    nlinarith only [loc,pow_pos (show 0<Q by linarith) n,mul_nonpos_of_nonneg_of_nonpos np.le bad]
  obtain ⟨sz,_,zy,y2,y3,_,_,strip,inv⟩ := room
  have zp : 1≤z := geo.1
  have h4 : n<4*z := geo.2.2.2.2.1
  have yn : y≤n := by omega
  have width := Part47h.marked_width_le zp yn h4
  have small := fac s pars.1 (by dsimp only [s,Q]; rw [div_mul_eq_mul_div]; exact pars.2.2.2.2.1)
  have weight := Part46i.total_rough_typeI_approx (z₀:=s) (k:=Part49c.depth n) f hf h zp yn
  have mix := separated (fractional_sieve (n:=n) (z₀:=s) (z:=z) (y:=y) f hf h sz zp (by omega))
  have U := band h s z hh (by omega) pars.1 le_rfl le_rfl (fun d a => cofactorWeight d a)
    (fun d _ a _ => by rw [abs_of_nonneg (cofactorWeight_mem_unit d a).1];linarith [(cofactorWeight_mem_unit d a).2])
  have V := band h s z hh (by omega) pars.1 le_rfl le_rfl (markedCofactorWeight z y)
    (fun d _ a ha => by
      have hd := (Part46h1.mem_monic_layer.mp ha).2
      linarith [marked_cofactor_bounded (n:=n) (by omega : a.natDegree≤n) z y d])
  have prime := Part47d.prime_remainder_bound f hf h zp zy geo.2.2.2.1 h4 y2 y3
  have sq := square_tail (K:=K) nn
  have cap : (1+((Icc z y).card:ℝ)/z)*Q^n ≤ 10*((n:ℝ)*I) := by
    nlinarith only [mul_le_mul_of_nonneg_right width (pow_nonneg (show 0≤Q by linarith) n),loc]
  have coefficient : 0≤(1+((Icc z y).card:ℝ)/z)*Q^n := mul_nonneg (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (pow_nonneg (show 0≤Q by linarith) _)
  have cost {x : ℝ} (hx : x≤1/(n:ℝ)^2) :
      (1+((Icc z y).card:ℝ)/z)*Q^n*x ≤ 10*I*(n:ℝ)⁻¹ := by
    have a := mul_le_mul_of_nonneg_left hx coefficient
    have b := mul_le_mul_of_nonneg_right cap (show 0≤1/(n:ℝ)^2 by positivity)
    apply a.trans (b.trans_eq _)
    field_simp
  have n2 := pow_le_pow_right₀ one (by decide : 2≤5)
  have n6 := pow_le_pow_right₀ one (by decide : 1≤6)
  rw [pow_one] at n6
  have fcost := cost (small.trans (by simpa only [one_div] using (inv_le_inv₀ (pow_pos np _) (pow_pos np _)).2 n2))
  have scost : (1+((Icc z y).card:ℝ)/z)*Q^n*squareTail K s ≤ 20*Q*I*(n:ℝ)⁻¹ := by
    have a := mul_le_mul_of_nonneg_left sq coefficient
    have b := mul_le_mul_of_nonneg_right cap (show 0≤2*Q/(n:ℝ)^2 by positivity)
    apply a.trans (b.trans_eq _)
    field_simp; ring
  have B : 16*(Q+1)/(n:ℝ)^6≤16*(Q+1)*(n:ℝ)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (pow_pos np _) np).2 n6) (by positivity)
  have U' := (div_le_iff₀ ip).mp (U.trans B)
  have V' := (div_le_iff₀ ip).mp (V.trans B)
  have sieve : |(sieveSum f h n z y:ℝ)| / I ≤
      roughTypeIMass K f h n s (Part49c.depth n) z y / I +
      (42+52*Q)*(n:ℝ)⁻¹ := by
    rw [div_add' _ _ _ ip.ne']
    rw [div_le_div_iff_of_pos_right ip]
    dsimp only [s,z,y,I,Q] at *; nlinarith only [mix,weight,fcost,scost,U',V']
  change |((∑ P ∈ monicIrredFinsetK K n,f (P+h):ℤ):ℝ)/I| ≤ _
  rw [abs_div,abs_of_pos ip]
  have T := tri.2
  have sp := mul_le_mul_of_nonneg_left strip (by norm_num : (0:ℝ)≤18)
  rw [←mul_div_assoc] at sp
  have costR := mul_le_mul_of_nonneg_left inv (show 0≤(42+52*Q)+1536 by positivity)
  have rnon : 0≤Part49c.fastRate n := (inv_nonneg.mpr np.le).trans inv
  have surplus := mul_nonneg (show 0≤22+8*Q by positivity) rnon
  dsimp only [s,z,y,I,Q] at *
  rw [div_eq_mul_inv (1536:ℝ)] at T
  linarith only [prime,sieve,T,sp,costR,surplus]

set_option maxHeartbeats 1000000 in
/-- Uniform choice of the transfer constant for the two arithmetic functions. -/
theorem mobius_liouville_transfer {h : K[X]} (hh : h≠0) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
      |Part47h.primeMean f h n| ≤
        roughTypeIMass K f h n (Part49c.cutoff (qK K) n) (Part49c.depth n) (roughCut n)
          (Part49c.topMark (qK K) h.natDegree n)/(Iq K n:ℝ) + C*Part49c.fastRate n := by
  obtain ⟨A,hA,mu⟩ := prime_mean_transfer field_mobius_gap abs_muK_le_one hh
  obtain ⟨B,hB,lam⟩ := prime_mean_transfer field_liouville_gap (fun a => Part34.abs_lamK_le_one a) hh
  obtain ⟨_,_,geo⟩ := Part49c.fast_geometry (q:=qK K) Fintype.one_lt_card h.natDegree
  refine ⟨max A B,hA.trans_le (le_max_left ..),?_⟩
  filter_upwards [mu,lam,geo] with n m l g
  have rate : 0≤Part49c.fastRate n := (inv_nonneg.mpr (Nat.cast_nonneg n)).trans g.2.2.2.2.2.2.2.2
  rintro f (rfl|rfl)
  · have pay := mul_le_mul_of_nonneg_right (le_max_left A B) rate
    linarith only [m,pay]
  · have pay := mul_le_mul_of_nonneg_right (le_max_right A B) rate
    linarith only [l,pay]

end SuperPolyChar2.Part49b
