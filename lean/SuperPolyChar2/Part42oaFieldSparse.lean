import SuperPolyChar2.Part42o3SparseGram
import SuperPolyChar2.Part42u2FieldSchedule

/-! # Prime-pair averages from the exponential fixed-slope bounds -/
namespace SuperPolyChar2.Part42o
open Polynomial Finset Filter Char2Chowla.Part27a1
open Part32d Part37k Part39a Part42q Part42u
open scoped Classical Topology
variable {F : Type*} [Field F] [Fintype F] [CharP F 2]
noncomputable local instance fieldSparseMonic (n : ℕ) : Fintype (MonicDegK F n) := fintypeMonicDegK F n

omit [Fintype F] [CharP F 2] in
private theorem field_keep_mono {h b : F[X]} {J r : ℕ} (hJ : J≤r) (hk : ¬exceptSlope h J b) :
    ¬exceptSlope h r b := by
  rintro (hv|⟨z,hz,hd,hdiv⟩)
  · exact hk (Or.inl (hJ.trans_lt hv))
  · exact hk (Or.inr ⟨z,hz,hJ.trans_lt hd,hdiv⟩)

/-- The diagonal costs only the square root of the two inverse prime densities. -/
theorem field_primeKernelMean_sparse_of_pairs (f : F[X]→ℤ)
    {C : ℝ} (hC : 0<C) (H : NarrowPairEstimateFor f C 40000) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A B : ℕ, 1≤B → 20*B≤n →
      ∀ h : F[X], lowOrUpper n A B h →
      ∀ G : F[X]→F[X]→ℝ, (∀ a b, |G a b|≤1) →
      (∀ i j : MonicDegK F B,
        |wAvg (fun a : MonicDegK F A => G a.1 i.1*G a.1 j.1)| ≤
        |wAvg (fun a : MonicDegK F A => (f (i.1*a.1+h):ℝ)*(f (j.1*a.1+h):ℝ))|) →
      |primeKernelMean G A B| ≤ 2*Real.sqrt ((A:ℝ)*B)/Real.sqrt ((qK F:ℝ)^B)+(qK F:ℝ)^(-c*n) := by
  have hq : 1<(qK F:ℝ) := by exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card F)
  let S := 40000
  have hS : 40000≤S := le_rfl
  obtain ⟨u,hu,H⟩ := H
  let v := (Real.log (9/8)/(4*((2*S:ℕ):ℝ)))/Real.log (qK F)
  have hS' : 0<((2*S:ℕ):ℝ) := by exact_mod_cast (show 0<2*S by omega)
  have hlog : 0<Real.log (qK F:ℝ) := Real.log_pos hq
  have hv : 0<v := div_pos (div_pos (Real.log_pos (by norm_num)) (by positivity)) hlog
  let w := min u v
  have hw : 0<w := lt_min hu hv
  refine ⟨w/4,by positivity,?_⟩
  filter_upwards [H,Part42d.linear_exceptional_slope (K:=F) (2*S) (by omega),
    eventually_ge_atTop ((2*S)*(16*S+8)),Part41k.absorb_q_polynomial hq
    (by linarith : w/2<w) (by linarith : 0<2*C+16) 6] with n hh he hbig hab A B hB hshort h hheight G hG hgram
  have hsum : A+B≤n := by rcases hheight with ⟨_,_,e⟩|⟨_,_,e⟩ <;> omega
  have hsum' : n≤A+B+1 := by rcases hheight with ⟨_,_,e⟩|⟨_,_,e⟩ <;> omega
  have hfrac : 2000*n≤S*(n-4*B) := by dsimp [S];omega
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
  have hA : 1≤A := by omega
  have hpair := hh A B r d m hB hsum hsum' hshort hlarge hsmall hrlin hsplit h hdata.1 hdata.2.1 hdata.2.2
  have hrJ : n/(2*S)≤r := Nat.div_le_of_le_mul (by simpa only [mul_comm (2*S)] using hrlin)
  have hbad := he B h hdata.1 (by omega)
  have hrate : Real.exp (-(Real.log (9/8)/(4*((2*S:ℕ):ℝ)))*n)=(qK F:ℝ)^(-v*n) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hq)]
    dsimp [v];congr 1;field_simp
  rw [hrate] at hbad
  have Hf := primeKernelMean_sq_finite G hG h hA hB (E:=C*(n:ℝ)^5*(qK F:ℝ)^(-u*n))
    (by positivity) (by positivity : 0≤2*(qK F:ℝ)^(-v*n)) hbad
    (fun i j hn hi hj => (hgram i j).trans (hpair i j hn (field_keep_mono hrJ hi) (field_keep_mono hrJ hj)))
  let W := (qK F:ℝ)^(-w*n)
  have hW : 0≤W := Real.rpow_nonneg (zero_lt_one.trans_le hq.le).le _
  have rq {z : ℝ} (hzw : w≤z) : (qK F:ℝ)^(-z*n)≤W := Real.rpow_le_rpow_of_exponent_le hq.le
    (mul_le_mul_of_nonneg_right (neg_le_neg hzw) (Nat.cast_nonneg _))
  have ha : (A:ℝ)≤n := by exact_mod_cast (show A≤n by omega)
  have hb : (B:ℝ)≤n := by exact_mod_cast (show B≤n by omega)
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hc₁ := mul_le_mul ha (rq (min_le_left u v)) (Real.rpow_nonneg (zero_lt_one.trans_le hq.le).le _) (by positivity)
  have hc₂ := mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity)) (rq (min_le_right u v))
    (Real.rpow_nonneg (zero_lt_one.trans_le hq.le).le _) (by positivity)
  have hp₁ := mul_le_mul_of_nonneg_left hc₁ (show 0≤2*C*(n:ℝ)^5 by positivity)
  have hp₂ := mul_le_mul_of_nonneg_left hc₂ (by norm_num : 0≤(16:ℝ))
  have h26 : (n:ℝ)^2≤(n:ℝ)^6 := pow_le_pow_right₀ hn1 (by decide)
  have hrr : 2*A*(C*(n:ℝ)^5*(qK F:ℝ)^(-u*n))+8*A*B*(2*(qK F:ℝ)^(-v*n)) ≤
      (2*C+16)*(n:ℝ)^6*W := by nlinarith only [hp₁,hp₂,mul_le_mul_of_nonneg_right h26 hW]
  let d₀ := 2*Real.sqrt ((A:ℝ)*B)/Real.sqrt ((qK F:ℝ)^B)
  let e := (qK F:ℝ)^(-(w/4)*n)
  have hdiag : d₀^2 = 4*(A:ℝ)*B/(qK F:ℝ)^B := by
    dsimp only [d₀]
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    ring
  have he2 : e^2=(qK F:ℝ)^(-(w/2)*n) := by
    dsimp [e];rw [← Real.rpow_natCast _ 2,←Real.rpow_mul (zero_lt_one.trans_le hq.le).le]; push_cast;congr 1;ring
  apply (sq_le_sq₀ (abs_nonneg _) (show 0≤d₀+e by dsimp [d₀,e];positivity)).mp
  rw [sq_abs]
  apply Hf.trans
  have hx : 0≤d₀*e := by dsimp [d₀,e];positivity
  nlinarith only [hdiag,he2,hrr.trans hab,hx]


end SuperPolyChar2.Part42o
