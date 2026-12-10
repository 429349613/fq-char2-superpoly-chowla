import SuperPolyChar2.Part44v3FieldRetention
import SuperPolyChar2.Part44q5WideAbsorption

/-! # Retained and complete signed moments in the all-field quarter band -/
namespace SuperPolyChar2.Part44v
open Polynomial Finset Filter Char2Chowla.Part27a1
open Part32a Part37k Part39a
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance allSlopes (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n
set_option maxHeartbeats 650000 in
theorem signedWide_of_retained {f : K[X]→ℤ} (hf : ∀ z, |f z|≤1)
    (S : ℕ) (hS : 40000≤S) (H : RetainedWide f S) : SignedWide f S := by
  classical
  obtain ⟨C,u,hC,hu,P,H⟩ := H
  let e := Real.log (9/8)/(4*((2*S:ℕ):ℝ))
  let a := min (min u (e/Real.log (qK K))) (min (1/(2*(S:ℝ))) (1/20))
  have hS' : 0<(S:ℝ) := by exact_mod_cast (by omega : 0<S)
  have he : 0<e := div_pos (Real.log_pos (by norm_num)) (by positivity)
  have qgt : 1<(qK K:ℝ) := by exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  have hlog := Real.log_pos qgt
  have ha : 0<a := lt_min (lt_min hu (div_pos he hlog)) (lt_min (by positivity) (by norm_num))
  have hau : a≤u := (min_le_left ..).trans (min_le_left ..)
  have hae : a≤e/Real.log (qK K) := (min_le_left ..).trans (min_le_right ..)
  have has : a≤1/(2*(S:ℝ)) := (min_le_right ..).trans (min_le_left ..)
  have hab : a≤1/20 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨C+176,a,by linarith,ha,max P 2,?_⟩
  filter_upwards [H,Part42d.linear_exceptional_slope (K:=K) (2*S) (by omega),eventually_ge_atTop (8*S)]
    with n hloc hexc hbig A B hB hlo hhi hband hw h hh p r t
  obtain ⟨hr,hmod,hlin,hsmall,hgap⟩ := Part42f.radius_spec p hS (by omega : 2*S≤n) hband
  change n≤2*S*r at hlin
  change r%2=p%2 at hmod
  change 20000*r≤n at hsmall
  have hmul : (2*S)*4 ≤ (2*S)*r := by rw [show (2*S)*4=8*S by ring]; exact hbig.trans hlin
  have hr4 : 4≤r := Nat.le_of_mul_le_mul_left hmul (by omega)
  have hp := field_height_parity (r:=r) hh hmod
  let W := (qK K:ℝ)^(-a*n)
  have hW : 0≤W := Real.rpow_nonneg (by linarith only [qgt] : 0≤(qK K:ℝ)) _
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast (by omega : 1≤n)
  let Z := (n:ℝ)^(max P 2)
  have hZ : 1≤Z := one_le_pow₀ hn1
  have hZ2 : (n:ℝ)^2≤Z := pow_le_pow_right₀ hn1 (Nat.le_max_right ..)
  have hZP : (n:ℝ)^P≤Z := pow_le_pow_right₀ hn1 (Nat.le_max_left ..)
  have hmain := markedGram_retained (A:=A) (B:=B) (J:=n/(2*S)) f hf h hp.1
    (show 0<t by dsimp [t];omega) (show A≤4*t by dsimp [t];omega)
    (show B≤t by dsimp [t];omega) (show r≤t by dsimp [t];omega) hr4 hp.2.2
    (by positivity : 0≤C*(n:ℝ)^P*(qK K:ℝ)^(-u*n)) (hloc A B hB hlo hhi hband hw h hh)
  have main : C*(n:ℝ)^P*(qK K:ℝ)^(-u*n)≤C*Z*W :=
    mul_le_mul (mul_le_mul_of_nonneg_left hZP hC.le)
      (Real.rpow_le_rpow_of_exponent_le qgt.le
        (mul_le_mul_of_nonneg_right (neg_le_neg hau) (Nat.cast_nonneg n))) (by positivity) (by dsimp [Z];positivity)
  have hdec {v : ℕ} (hv : a*(n:ℝ)≤v) : 1/(qK K:ℝ)^v ≤ W := by
    rw [Part41k.inv_nat_pow (qK K:ℝ) (zero_lt_one.trans qgt)]
    exact Real.rpow_le_rpow_of_exponent_le qgt.le (by linarith only [hv])
  have hlinR : (n:ℝ)≤(2*(S:ℝ))*(r:ℝ) := by exact_mod_cast hlin
  have hcutr : a*(n:ℝ)≤r := by
    nlinarith only [mul_le_mul_of_nonneg_left hlinR ha.le,
      mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp has) (Nat.cast_nonneg (α:=ℝ) r)]
  have hcutb : a*(n:ℝ)≤B := by
    have hbw : (n:ℝ)≤20*(B:ℝ) := by exact_mod_cast hw
    linarith only [mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg (α:=ℝ) n),hbw]
  have inv := (Part44q.inverse_Iq (K:=K) (by omega : 1≤r)).2
  rw [← Part41k.inv_nat_pow (qK K:ℝ) (zero_lt_one.trans qgt)] at inv
  have hinv : 1/(Iq K r:ℝ) ≤ 2*(n:ℝ)*W := inv.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : r≤n)) (by norm_num))
    (hdec hcutr) (by positivity) (by positivity))
  have hcnt : (((B+B)/r+1:ℕ):ℝ)≤3*(n:ℝ) := by
    exact_mod_cast (show (B+B)/r+1≤3*n by have := Nat.div_le_self (B+B) r;omega)
  have haxis : 16*(((B+B)/r+1:ℕ):ℝ)/(Iq K r:ℝ) ≤ 96*Z*W := by
    rw [div_eq_mul_one_div]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hcnt (by norm_num : 0≤(16:ℝ))) hinv
      (by positivity) (by positivity)).trans
    nlinarith only [mul_le_mul_of_nonneg_right hZ2 hW]
  have hdiag : 16/(qK K:ℝ)^B≤16*Z*W := by
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left (hdec hcutb) (by norm_num : 0≤(16:ℝ))).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hZ) hW)
  have hrare := hexc B h hp.1 (by have := hp.2.1;omega)

  have hconv : Real.exp (-e*(n:ℝ))≤W := by
    dsimp only [W]
    rw [Real.rpow_def_of_pos (zero_lt_one.trans qgt)]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ hlog).mp hae) (Nat.cast_nonneg (α:=ℝ) n)]
  change _ ≤ 2*Real.exp (-e*(n:ℝ)) at hrare
  have hrp := hrare.trans (mul_le_mul_of_nonneg_left hconv (by norm_num : 0≤(2:ℝ)))
  have hzW := mul_le_mul_of_nonneg_right hZ hW
  apply hmain.trans
  change _ ≤ (C+176)*Z*W
  have hrp' := mul_le_mul_of_nonneg_left hrp (by norm_num : 0≤(32:ℝ))
  have sum := add_le_add (add_le_add (add_le_add main haxis) hdiag) hrp'
  convert! (sum.trans (show C*Z*W+96*Z*W+16*Z*W+32*(2*W)≤(C+176)*Z*W by linarith only [hzW])) using 1
  ring

end SuperPolyChar2.Part44v
