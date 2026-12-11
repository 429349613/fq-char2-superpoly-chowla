import SuperPolyChar2.Part53RayLog
import SuperPolyChar2.Part53RayPairPositive
import SuperPolyChar2.Part53RayGap

/-! # Common-modulus real-pair log bound when both characters and product have finite L-polynomials -/
namespace SuperPolyChar2.Part53RayPairLog
open Polynomial Finset Char2Chowla.Part27a1
open Part53RayEuler Part53RaySeries Part53RayLog Part53RayPairPositive Part53GeometricPage
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The real pair positivity excludes two target roots whenever the
other roots and any discarded Euler factors fit the common budget.
This statement uses actual ray trace identities for all three terms. -/
theorem actual_pair_log_bound {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi eta : Ray M k →* ℂ) (hc : ∀ g, chi g=1 ∨ chi g= -1)
    (he : ∀ g, eta g=1 ∨ eta g= -1)
    {d e f : ℕ} (a : Fin d → ℂ) (b : Fin e → ℂ) (c : Fin f → ℂ)
    (ta : ∀ n : ℕ, 1 ≤ n → (rayWeight M k chi).trace n = -(∑ i, (a i)^n))
    (tb : ∀ n : ℕ, 1 ≤ n → (rayWeight M k eta).trace n = -(∑ i, (b i)^n))
    (tc : ∀ n : ℕ, 1 ≤ n → (rayWeight M k (chi*eta)).trace n = -(∑ i, (c i)^n))
    (s t : ℂ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) {r : ℝ} (r0 : 0≤r) (r1 : r<1) :
    let a0 := fun i => ((r/(qK K:ℝ):ℝ):ℂ)*s*a i
    let b0 := fun i => ((r/(qK K:ℝ):ℝ):ℂ)*t*b i
    let c0 := fun i => ((r/(qK K:ℝ):ℝ):ℂ)*(s*t)*c i
    (∑ i,(a0 i/(1-a0 i)).re)+(∑ i,(b0 i/(1-b0 i)).re)+(∑ i,(c0 i/(1-c0 i)).re)≤r/(1-r) := by
  dsimp only
  let q : ℝ := qK K
  have qp : 0<q := qK_cast_pos
  let u := r/q
  have un : 0≤u := div_nonneg r0 qp.le
  let a0 := fun i => (u:ℂ)*s*a i
  let b0 := fun i => (u:ℂ)*t*b i
  let c0 := fun i => (u:ℂ)*(s*t)*c i
  change (∑ i,(a0 i/(1-a0 i)).re)+(∑ i,(b0 i/(1-b0 i)).re)+(∑ i,(c0 i/(1-c0 i)).re)≤r/(1-r)
  have hs1 : ‖s‖=1 := by rcases hs with rfl|rfl <;> simp
  have ht1 : ‖t‖=1 := by rcases ht with rfl|rfl <;> simp
  have st1 : ‖s*t‖=1 := by rw [norm_mul,hs1,ht1,mul_one]
  have inside (w x : ℂ) (w1 : ‖w‖=1) (xq : ‖x‖≤q) : ‖(u:ℂ)*w*x‖<1 := by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg un,w1,mul_one]
    exact ((mul_le_mul_of_nonneg_left xq un).trans_eq (div_mul_cancel₀ _ qp.ne')).trans_lt r1
  have Ha := hasSum_block univ a0 (fun i _ => inside s _ hs1 (ray_spectral_radius hm chi a ta i))
  have Hb := hasSum_block univ b0 (fun i _ => inside t _ ht1 (ray_spectral_radius hm eta b tb i))
  have Hc := hasSum_block univ c0 (fun i _ => inside (s*t) _ st1 (ray_spectral_radius hm (chi*eta) c tc i))
  have R : HasSum (fun n : ℕ => r^(n+1)) (r/(1-r)) := by
    simpa only [pow_succ',div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one r0 r1).mul_left r
  have bound (n : ℕ) :
      0≤r^(n+1)-(∑ i,((a0 i)^(n+1)).re)-(∑ i,((b0 i)^(n+1)).re)-(∑ i,((c0 i)^(n+1)).re) := by
    let j := n+1
    have hp := actual_pair_trace_positive M k chi eta hc he s t hs ht (Nat.succ_pos n)
    change 0≤q^j+(s^j*(rayWeight M k chi).trace j).re+
      (t^j*(rayWeight M k eta).trace j).re+((s*t)^j*(rayWeight M k (chi*eta)).trace j).re at hp
    simp only [ta j (Nat.succ_pos n),tb j (Nat.succ_pos n),tc j (Nat.succ_pos n),mul_neg,Complex.neg_re] at hp
    have hp' := mul_nonneg (pow_nonneg un j) hp
    have uqp : u^j*q^j=r^j := by rw [←mul_pow,div_mul_cancel₀ _ qp.ne']
    change 0≤r^j-(∑ i,(((u:ℂ)*s*a i)^j).re)-
      (∑ i,(((u:ℂ)*t*b i)^j).re)-(∑ i,(((u:ℂ)*(s*t)*c i)^j).re)
    rw [←sum_rotated a s u j,←sum_rotated b t u j,←sum_rotated c (s*t) u j]
    nlinarith only [hp',uqp]
  have P : 0≤ ∑' n : ℕ, (r^(n+1)-(∑ i,((a0 i)^(n+1)).re)-
      (∑ i,((b0 i)^(n+1)).re)-(∑ i,((c0 i)^(n+1)).re)) := tsum_nonneg bound
  rw [(((R.sub Ha).sub Hb).sub Hc).tsum_eq] at P
  linarith only [P]

open Part53RayGap

private theorem target_lower {q ss : ℝ} (qp : 0<q) (sp : 0<ss) (ss1 : ss<1)
    {z s : ℂ} (real : s*z=(‖z‖:ℂ)) (ub : ‖z‖≤q) (lb : q*(1-ss/100)<‖z‖) :
    (9/10:ℝ)/ss-1≤H (((1-ss)/q:ℝ)*s*z) := by
  let r := 1-ss
  let x := r/q*‖z‖
  have rp : 0<r := sub_pos.mpr ss1
  have rq : 0≤r/q := div_nonneg rp.le qp.le
  have xle : x≤r := (mul_le_mul_of_nonneg_left ub rq).trans_eq (div_mul_cancel₀ _ qp.ne')
  have xpos : 0<1-x := by dsimp [r] at xle; linarith
  have tmp := mul_le_mul_of_nonneg_left lb.le rq
  have eq : r/q*(q*(1-ss/100))=r*(1-ss/100) := by field_simp
  rw [eq] at tmp
  change r*(1-ss/100)≤x at tmp
  dsimp only [r] at tmp
  have xbound : 1-x≤(101/100:ℝ)*ss := by nlinarith only [tmp,sq_nonneg ss]
  have hz : (((1-ss)/q:ℝ):ℂ)*s*z=(x:ℂ) := by
    rw [mul_assoc,real,←Complex.ofReal_mul]
  unfold H
  rw [hz,←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re]
  have E : x/(1-x)=1/(1-x)-1 := by field_simp;ring
  rw [E,sub_le_sub_iff_right]
  apply (div_le_div_iff₀ sp xpos).mpr
  nlinarith only [xbound,sp]

/-- Common-modulus Page comparison for two real targets when the three
trace representations are finite; hence it covers the nonprincipal
product case. Transport from primitive moduli is a separate step. -/
theorem real_pair_cannot_both_be_exceptional {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi eta : Ray M k →* ℂ) (hc : ∀ g, chi g=1 ∨ chi g= -1)
    (he : ∀ g, eta g=1 ∨ eta g= -1)
    {d e f : ℕ} (a : Fin d → ℂ) (b : Fin e → ℂ) (c : Fin f → ℂ)
    (ta : ∀ n : ℕ, 1 ≤ n → (rayWeight M k chi).trace n = -(∑ i, (a i)^n))
    (tb : ∀ n : ℕ, 1 ≤ n → (rayWeight M k eta).trace n = -(∑ i, (b i)^n))
    (tc : ∀ n : ℕ, 1 ≤ n → (rayWeight M k (chi*eta)).trace n = -(∑ i, (c i)^n))
    (s t : ℂ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) {D : ℝ} (D1 : 1≤D)
    (budget : (d:ℝ)+(e:ℝ)+(f:ℝ)≤8*D) (i : Fin d) (j : Fin e)
    (ar : s*a i=(‖a i‖:ℂ)) (br : t*b j=(‖b j‖:ℂ))
    (an : (qK K:ℝ)*(1-1/(100000*D))<‖a i‖)
    (bn : (qK K:ℝ)*(1-1/(100000*D))<‖b j‖) : False := by
  let ss : ℝ := 1/(1000*D)
  let r := 1-ss
  let q : ℝ := qK K
  have qp : 0<q := qK_cast_pos
  have sp : 0<ss := by dsimp [ss]; positivity
  have ssb : ss≤1/1000 := by
    dsimp [ss]; apply one_div_le_one_div_of_le (by norm_num); linarith
  have r0 : 0≤r := by dsimp [r]; linarith
  have r1 : r<1 := by dsimp [r]; linarith
  have S : 1/(100000*D)=ss/100 := by dsimp [ss]; ring
  rw [S] at an bn
  let a0 := fun i => ((r/q:ℝ):ℂ)*s*a i
  let b0 := fun i => ((r/q:ℝ):ℂ)*t*b i
  let c0 := fun i => ((r/q:ℝ):ℂ)*(s*t)*c i
  have hs1 : ‖s‖=1 := by rcases hs with rfl|rfl <;> simp
  have ht1 : ‖t‖=1 := by rcases ht with rfl|rfl <;> simp
  have st1 : ‖s*t‖=1 := by rw [norm_mul,hs1,ht1,mul_one]
  have inside (w z : ℂ) (w1 : ‖w‖=1) (ub : ‖z‖≤q) : ‖((r/q:ℝ):ℂ)*w*z‖<1 := by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg r0 qp.le),w1,mul_one]
    exact ((mul_le_mul_of_nonneg_left ub (div_nonneg r0 qp.le)).trans_eq
      (div_mul_cancel₀ _ qp.ne')).trans_lt r1
  have ha := sum_lower (univ.erase i) a0
    (fun i' _ => inside s _ hs1 (ray_spectral_radius hm chi a ta i'))
  have hb := sum_lower (univ.erase j) b0
    (fun j' _ => inside t _ ht1 (ray_spectral_radius hm eta b tb j'))
  have hc' := sum_lower univ c0
    (fun l _ => inside (s*t) _ st1 (ray_spectral_radius hm (chi*eta) c tc l))
  simp only [card_univ,Fintype.card_fin] at hc'
  have ca : ((univ.erase i).card:ℝ)≤d := by exact_mod_cast (by simp : (univ.erase i).card≤d)
  have cb : ((univ.erase j).card:ℝ)≤e := by exact_mod_cast (by simp : (univ.erase j).card≤e)
  have sepA := sum_erase_add univ (fun l => H (a0 l)) (mem_univ i)
  have sepB := sum_erase_add univ (fun l => H (b0 l)) (mem_univ j)
  have log : (∑ l,H (a0 l))+(∑ l,H (b0 l))+(∑ l,H (c0 l))≤r/(1-r) :=
    actual_pair_log_bound hm chi eta hc he a b c ta tb tc s t hs ht r0 r1
  have rden : r/(1-r)=1/ss-1 := by
    rw [show r=1-ss from rfl,show 1-(1-ss)=ss by ring]
    field_simp
  rw [rden] at log
  have A := target_lower qp sp (by linarith : ss<1) ar (ray_spectral_radius hm chi a ta i) an
  have B := target_lower qp sp (by linarith : ss<1) br (ray_spectral_radius hm eta b tb j) bn
  have top : H (a0 i)+H (b0 j)≤1/ss+6*D+1 :=
    by linarith only [log,ha,hb,hc',ca,cb,sepA,sepB,budget,D1]
  exact Part53ExceptionalGate.two_roots_impossible D1 rfl A B top

end
end SuperPolyChar2.Part53RayPairLog
#print axioms SuperPolyChar2.Part53RayPairLog.actual_pair_log_bound
#print axioms SuperPolyChar2.Part53RayPairLog.real_pair_cannot_both_be_exceptional
