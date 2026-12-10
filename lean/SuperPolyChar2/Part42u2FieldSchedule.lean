import SuperPolyChar2.Part42dBandwidthBudgets
import SuperPolyChar2.Part42q4BilinearBandwidth
import SuperPolyChar2.Part42nNarrowPairMoments

/-! # From fixed retained slopes over a fixed field to the full narrow-band norm -/
namespace SuperPolyChar2.Part42u
open Finset Filter Polynomial Char2Chowla.Part27a1
open Part32d Part37k Part39a Part39s Part40c Part40d Part42q Part42n
open scoped Classical Topology

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

/-- The low nonzero shifts and the monic upper targets. -/
def lowOrUpper (n A B : ℕ) (h : F[X]) : Prop :=
  (h ≠ 0 ∧ h.natDegree < A+B ∧ A+B=n) ∨ (h.Monic ∧ h.natDegree=n ∧ A+B+1=n)
noncomputable local instance narrowNormalizationMonic (n : ℕ) : Fintype (MonicDegK F n) := fintypeMonicDegK F n

/-- The actual retained Gram bound, at the integer parameters of the two
prime markers. Constants in this bound precede every slope and shift. -/
def NarrowPairEstimateFor (f : F[X]→ℤ) (C : ℝ) (S : ℕ) : Prop :=
  ∃ u : ℝ, 0<u ∧ ∀ᶠ n : ℕ in atTop, ∀ A B r d m : ℕ,
    1≤B → A+B≤n → n≤A+B+1 → 20*B≤n → 16*S+8≤r → 20000*r≤n → n≤2*S*r →
    d+m=A → ∀ h : F[X], h≠0 → h.natDegree≤n →
    ((A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1)) →
    ∀ b c : MonicDegK F B, b≠c → ¬exceptSlope h r b.1 → ¬exceptSlope h r c.1 →
    |wAvg (fun x : MonicDegK F A => (f (b.1*x.1+h):ℝ)*(f (c.1*x.1+h):ℝ))| ≤
      C*(n:ℝ)^5*(qK F:ℝ)^(-u*n)

omit [Fintype F] [CharP F 2] in
private theorem retain_mono {h b : F[X]} {J r : ℕ} (hj : J≤r) (hb : ¬exceptSlope h J b) :
    ¬exceptSlope h r b := by
  rintro (hg|⟨z,hm,hd,hz⟩)
  · exact hb (Or.inl (hj.trans_lt hg))
  · exact hb (Or.inr ⟨z,hm,hj.trans_lt hd,hz⟩)

/-- The diagonal is removed before the probability of the discarded slopes
is added. This preserves its unit coefficient for bounded complex weights. -/
theorem narrow_squared_for (f : F[X]→ℤ) (hf₀ : ∀ x, |f x|≤1) (C : ℝ) (hC : 0<C)
    (S : ℕ) (hS : 40000≤S) (H : NarrowPairEstimateFor f C S) :
    SquaredBranch f lowOrUpper S (fun n B => 20*B≤n) := by
  obtain ⟨u,hu,H⟩ := H
  have hq : 1<(qK F:ℝ) := by exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card F)
  let v := (Real.log (9/8)/(4*((2*S:ℕ):ℝ)))/Real.log (qK F)
  have hS' : 0<((2*S:ℕ):ℝ) := by exact_mod_cast (show 0<2*S by omega)
  have hlog := Real.log_pos hq
  have hv : 0<v := div_pos (div_pos (Real.log_pos (by norm_num)) (by positivity)) hlog
  let w := min u v
  have hw : 0<w := lt_min hu hv
  refine ⟨C+4,w,by positivity,hw,5,?_⟩
  filter_upwards [H,Part42d.linear_exceptional_slope (K:=F) (2*S) (by omega),
    eventually_ge_atTop ((2*S)*(16*S+8))] with n hh he hbig A B hB hsum hsum' hfrac hshort h hheight α β hα hβ
  let p := if h.natDegree=A+B+1 then A else A+1
  let r := Part42f.parityRadius S n p
  have hn : 2*S≤n := (Nat.le_mul_of_pos_right (2*S) (by omega : 0<16*S+8)).trans hbig
  obtain ⟨hr,hpar,hrlin,hsmall,hgap⟩ := Part42f.radius_spec p hS hn hfrac
  change n≤2*S*r at hrlin
  change 20000*r≤n at hsmall
  change r%2=p%2 at hpar
  have hlarge : 16*S+8≤r := Nat.le_of_mul_le_mul_left (hbig.trans hrlin) (by omega)
  let d := (A+r)/2
  let m := A-d
  have hsplit : d+m=A := by dsimp [m,d];omega
  have hdata : h≠0 ∧ h.natDegree≤n ∧
      ((A+r=2*d+1 ∧ h.natDegree<A+B) ∨ (A+r=2*d ∧ h.Monic ∧ h.natDegree=A+B+1)) := by
    rcases hheight with ⟨hh₀,hd,_⟩|⟨hm,hd,hn'⟩
    · have hp : p=A+1 := ite_eq_right (by omega)
      rw [hp] at hpar
      exact ⟨hh₀,by omega,Or.inl ⟨by dsimp [d];omega,hd⟩⟩
    · have ht : h.natDegree=A+B+1 := hd.trans hn'.symm
      rw [show p=A by simp [p,ht]] at hpar
      exact ⟨hm.ne_zero,hd.le,Or.inr ⟨by dsimp [d];omega,hm,ht⟩⟩
  let row := fun (a : MonicDegK F A) (b : MonicDegK F B) => (f (b.1*a.1+h):ℝ)
  let bad := fun b : MonicDegK F B => exceptSlope h (n/(2*S)) b.1
  let _ : Nonempty (MonicDegK F A) := ⟨monicOfDegLT A 0⟩
  let _ : Nonempty (MonicDegK F B) := ⟨monicOfDegLT B 0⟩
  have hrJ : n/(2*S)≤r := Nat.div_le_of_le_mul (by simpa only [mul_comm (2*S)] using hrlin)
  have Hpair := hh A B r d m hB hsum hsum' hshort hlarge hsmall hrlin hsplit h hdata.1 hdata.2.1 hdata.2.2
  have Hs := complex_bilinear_sq_le row (fun a b => by dsimp only [row];exact_mod_cast hf₀ _)
    (fun a => α a.1) (fun b => β b.1) (fun a => hα _) (fun b => hβ _) bad
    (E:=C*(n:ℝ)^5*(qK F:ℝ)^(-u*n)) (by positivity) (fun b c hn hb hc =>
      Hpair b c hn (retain_mono hrJ hb) (retain_mono hrJ hc))
  change ‖weightedShift f h A B α β‖^2 ≤ _ at Hs
  rw [card_monicDegK,Nat.cast_pow,mul_div_assoc] at Hs
  let W := (qK F:ℝ)^(-w*n)
  have rq {u' : ℝ} (huw : w≤u') : (qK F:ℝ)^(-u'*n)≤W :=
    Real.rpow_le_rpow_of_exponent_le hq.le (mul_le_mul_of_nonneg_right (neg_le_neg huw) (Nat.cast_nonneg n))
  have Hbad := he B h hdata.1 (by omega)
  have hrate : Real.exp (-(Real.log (9/8)/(4*((2*S:ℕ):ℝ)))*n)=(qK F:ℝ)^(-v*n) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hq)]
    dsimp [v]
    congr 1
    field_simp
  rw [hrate] at Hbad
  have t := mul_le_mul_of_nonneg_left (rq (min_le_left u v)) (by positivity : 0≤C*(n:ℝ)^5)
  have t' := Hbad.trans (mul_le_mul_of_nonneg_left (rq (min_le_right u v)) (by norm_num))
  have hw₀ : 0≤W := by dsimp [W];positivity
  have hpow : W ≤ (n:ℝ)^5*W := le_mul_of_one_le_left hw₀ (one_le_pow₀ (by exact_mod_cast (show 1≤n by omega)))
  change _ ≤ 1/(qK F:ℝ)^B + (C+4)*(n:ℝ)^5*W
  calc _ ≤ _ := Hs
       _ ≤ _ := by dsimp only [bad] at *; linarith only [t,t',hpow]

end SuperPolyChar2.Part42u
