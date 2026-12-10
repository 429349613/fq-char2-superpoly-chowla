import SuperPolyChar2.Part46jPrimeTypeII
import SuperPolyChar2.Part47dPrimeRemainder
import SuperPolyChar2.Part47fSieveSchedule

/-! # A logarithmic lower cutoff and a square-root gap below one third -/

namespace SuperPolyChar2.Part49b

open Filter Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part40d Part46b Part46f Part47f
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK

/-- A separate bounded short-side weight permits a product of same-degree
primes, not only one marked prime. -/
noncomputable def bilinearSum (f : K[X]→ℤ) (h : K[X]) (n D : ℕ) (α β : K[X]→ℝ) : ℝ :=
  ∑ b ∈ monics K D, ∑ a ∈ monics K (n-D), α a*β b*(f (b*a+h):ℝ)

omit [CharP K 2] in
private theorem monic_sum (k : ℕ) (F : K[X]→ℝ) :
    ∑ x ∈ monics K k,F x = ∑ x : MonicDegK K k,F x.1 :=
  Finset.sum_image (fun _ _ _ _ e => Subtype.ext e)

private theorem raw_bound (f : K[X]→ℤ) (h : K[X]) {n D : ℕ} (fit : D≤n)
    (α β : K[X]→ℝ) (ha : ∀ a∈monics K (n-D), |α a|≤(n:ℝ)+1)
    (hb : ∀ b∈monics K D, |β b|≤1) {R : ℝ}
    (H : ∀ φ ψ : K[X]→ℂ, (∀ a, ‖φ a‖≤1) → (∀ b, ‖ψ b‖≤1) →
      ‖weightedShift f h (n-D) D φ ψ‖≤R) :
    |(bilinearSum f h n D α β:ℝ)| ≤ R*(((n:ℝ)+1)*(qK K:ℝ)^n) := by
  classical
  let W := (n:ℝ)+1
  let φ (a : K[X]) : ℝ := if a∈monics K (n-D) then (α a:ℝ)/W else 0
  let ψ (b : K[X]) : ℝ := if b∈monics K D then (β b:ℝ) else 0
  have wp : 0<W := by dsimp [W]; positivity
  have hφ (a : K[X]) : |φ a|≤1 := by
    dsimp [φ];split_ifs with t
    · rw [abs_div,abs_of_pos wp,div_le_one wp];dsimp only [W];exact_mod_cast ha a t
    · norm_num
  have hψ (b : K[X]) : |ψ b|≤1 := by dsimp [ψ];split_ifs with t;exact_mod_cast hb b t;norm_num
  have he := Part42o.real_bound_of_complex f h (n-D) D H φ ψ hφ hψ
  have mem {k : ℕ} (a : MonicDegK K k) : a.1∈monics K k := mem_image.mpr ⟨a,mem_univ _,rfl⟩
  have eq : Part40f.realWeightedShift f h (n-D) D φ ψ =
      (bilinearSum f h n D α β:ℝ)/(W*(qK K:ℝ)^n) := by
    unfold Part40f.realWeightedShift bilinearSum
    rw [←pow_add,Nat.sub_add_cancel fit,←div_div]
    congr 1
    rw [Finset.sum_comm,monic_sum]
    simp_rw [monic_sum,Finset.sum_div]
    simp only [φ,ψ,mem,ite_true]
    apply Finset.sum_congr rfl;intro a _
    apply Finset.sum_congr rfl;intro b _
    ring
  rwa [eq,abs_div,abs_of_pos (mul_pos wp (pow_pos (qK_cast_pos (K:=K)) _)),
    div_le_iff₀ (mul_pos wp (pow_pos (qK_cast_pos (K:=K)) _))] at he

noncomputable def logCut (K : Type*) [Fintype K] (n : ℕ) : ℕ :=
  ⌊20*Real.log (n:ℝ)/Real.log (qK K:ℝ)⌋₊

omit [CharP K 2] in
private theorem short_end_power (n D : ℕ) (hn : 1≤n) (hD : logCut K n≤D) :
    (qK K:ℝ)^(-(D:ℝ)/2) ≤ qK K/(n:ℝ)^10 := by
  let Q : ℝ := qK K
  have hQ : 1<Q := by dsimp [Q,qK];exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  have L := Real.log_pos hQ
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have hp := Nat.lt_floor_add_one (20*Real.log (n:ℝ)/Real.log Q)
  change 20*Real.log (n:ℝ)/Real.log Q < (logCut K n:ℝ)+1 at hp
  have hr : (logCut K n:ℝ)≤D := by exact_mod_cast hD
  have pay := (div_lt_iff₀ L).mp hp
  change Q^(-(D:ℝ)/2) ≤ Q/(n:ℝ)^10
  rw [le_div_iff₀ (pow_pos np _), ←Real.rpow_natCast (x:=(n:ℝ)) (n:=10),
    Real.rpow_def_of_pos (zero_lt_one.trans hQ), Real.rpow_def_of_pos np,←Real.exp_add,←Real.exp_log (zero_lt_one.trans hQ)]
  apply Real.exp_le_exp.mpr
  rw [Real.log_exp]; push_cast
  nlinarith only [pay,mul_le_mul_of_nonneg_right hr L.le,L]

/-- Polynomial absorption for the square-root gap, independent of the
logarithmic cutoff on the short degree. -/
private theorem root_end_power {Q c : ℝ} (hQ : 1<Q) (hc : 0<c) :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℕ, n.sqrt≤g → Q^(-c*(g:ℝ))≤1/(n:ℝ)^10 := by
  obtain ⟨D,hD⟩ := exists_nat_gt (1/c)
  have dp : 0<D := by exact_mod_cast (one_div_pos.mpr hc).trans hD
  have dl : 1 ≤ c*(D:ℝ) := by linarith [(div_lt_iff₀ hc).mp hD]
  filter_upwards [Part45w.polynomial_paid_by_gap hQ (C:=1) (by norm_num) 10 D dp,
    eventually_ge_atTop (1:ℕ)] with n pay hn
  intro g root
  have gr : (g/D:ℕ) ≤ c*(g:ℝ) := by
    have le : (D:ℝ)*(g/D:ℕ)≤(g:ℝ) := by exact_mod_cast Nat.mul_div_le g D
    nlinarith only [mul_le_mul_of_nonneg_left le hc.le,
      mul_le_mul_of_nonneg_right dl (Nat.cast_nonneg (g/D) : (0:ℝ)≤_)]
  have he := Real.rpow_le_rpow_of_exponent_le hQ.le gr
  rw [Real.rpow_natCast] at he
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [neg_mul,Real.rpow_neg (zero_lt_one.trans hQ).le,one_div]
  apply (inv_le_inv₀ (Real.rpow_pos_of_pos (zero_lt_one.trans hQ) _) (pow_pos np _)).mpr
  simpa only [one_mul] using (pay g root).trans he

/-- Up to (n+1)^2 choices of the tie multiplicity and the prime degree,
with n+1 available on the long coefficient. The bound is O_q(n⁻⁶)
after division by the actual number of monic irreducibles. -/
theorem logarithmic_typeII_family {f : K[X]→ℤ} (H : Part45ah.GapThird f) {ι : Type*} :
    ∀ᶠ n : ℕ in atTop, ∀ (S : Finset ι) (D : ι→ℕ), S.card≤(n+1)^2 →
      (∀ i∈S, 1≤D i ∧ logCut K n≤D i ∧ D i≤roughCut n) →
      ∀ h : K[X], ((h≠0 ∧ h.natDegree<n) ∨ h.natDegree=n+1) →
      ∀ α β : ι→K[X]→ℝ, (∀ i∈S, ∀ a∈monics K (n-D i), |α i a|≤(n:ℝ)+1) →
      (∀ i∈S, ∀ b∈monics K (D i), |β i b|≤1) →
      (∑ i∈S, |(bilinearSum f h n (D i) (α i) (β i):ℝ)|)/(Iq K n:ℝ) ≤
        16*((qK K:ℝ)+1)/(n:ℝ)^6 := by
  classical
  obtain ⟨c,hc,estimate⟩ := H
  let Q : ℝ := qK K
  have hQ : 1<Q := by dsimp [Q,qK];exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  filter_upwards [estimate,root_end_power hQ hc,cutoff_geometry (C:=0) (by norm_num),
    eventually_ge_atTop (1:ℕ)] with n hn long geo nn
  intro S D size fit h dh α β ha hb
  have npos : 0<(n:ℝ) := by exact_mod_cast nn
  have qpos := pow_pos (zero_lt_one.trans hQ) n
  have count : Q^n ≤ 2*((n:ℝ)*Iq K n) := by dsimp only [Q];exact_mod_cast Iq_lower_bound (K:=K) nn
  have ip : 0 < (Iq K n:ℝ) := by
    by_contra! ng
    nlinarith only [count,qpos,mul_nonpos_of_nonneg_of_nonpos npos.le ng]
  let w := ((n:ℝ)+1)*Q^n
  have wp : 0≤w := by dsimp [w]; positivity
  have each (i : ι) (hi : i∈S) : |(bilinearSum f h n (D i) (α i) (β i):ℝ)| ≤ ((Q+1)/(n:ℝ)^10)*w := by
    obtain ⟨pos,lo,up⟩ := fit i hi
    have key := geo.2.2.2.2.2.2.2.1
    have gsum := geo.2.2.2.1
    have root : n.sqrt≤n-3*D i := by omega
    have a := hn (n-D i) (D i) (n-3*D i) (by omega) pos (by omega) root h dh
    apply (raw_bound f h (by omega) (α i) (β i) (ha i hi) (hb i hi) a).trans
    apply mul_le_mul_of_nonneg_right _ wp
    rw [add_div]
    exact add_le_add (short_end_power n _ nn lo) (long _ root)
  have sum := (Finset.sum_le_sum each).trans_eq (by simp :
    (∑ _i∈S,((Q+1)/(n:ℝ)^10)*w)=(S.card:ℝ)*(((Q+1)/(n:ℝ)^10)*w))
  have sizeR : (S.card:ℝ)≤((n:ℝ)+1)^2 := by exact_mod_cast size
  have full := sum.trans (mul_le_mul_of_nonneg_right sizeR (show 0≤((Q+1)/(n:ℝ)^10)*w by positivity))
  rw [div_le_div_iff₀ ip (pow_pos npos 6)]
  have one : (1:ℝ)≤n := by exact_mod_cast nn
  have cube := pow_le_pow_left₀ (show 0≤(n:ℝ)+1 by positivity) (show (n:ℝ)+1≤2*n by linarith) 3
  have qc : ((n:ℝ)+1)^3*Q^n≤(2*(n:ℝ))^3*(2*((n:ℝ)*Iq K n)) :=
    mul_le_mul cube count qpos.le (by positivity)
  apply (mul_le_mul_of_nonneg_right full (pow_nonneg npos.le 6)).trans
  dsimp only [w]
  field_simp
  change (n:ℝ)^4*16*(Q+1)*(Iq K n:ℝ) ≥ ((n:ℝ)+1)^3*(Q+1)*Q^n
  nlinarith only [mul_le_mul_of_nonneg_right qc (show 0≤Q+1 by positivity)]

omit [CharP K 2] in
/-- Inserting the prime mask gives the raw short-prime sum used with either
the unmarked or the marked fractional cofactor weight. -/
theorem prime_mask (f : K[X]→ℤ) (h : K[X]) (n D : ℕ) (α : K[X]→ℝ) :
    bilinearSum f h n D α (fun b => if Irreducible b then 1 else 0) =
      ∑ b ∈ monicIrredFinsetK K D, ∑ a ∈ monics K (n-D), α a*(f (b*a+h):ℝ) := by
  classical
  unfold bilinearSum
  rw [show monicIrredFinsetK K D=(monics K D).filter Irreducible from rfl,Finset.sum_filter]
  apply Finset.sum_congr rfl;intro b _
  by_cases hi : Irreducible b <;> simp [hi]

/-- A square-root gap costs at most 512/n in the normalized ordered
triprime count and 1536/n in the prime-to-sieve comparison. -/
theorem sqrt_gap_remainders :
    ∀ᶠ n : ℕ in atTop,
      let z := roughCut n
      let g := n-3*z
      (orderedTriprimes K z g:ℝ)/(Iq K n:ℝ)≤512/(n:ℝ) ∧
        384*(((g+1:ℕ):ℝ)/(n:ℝ))^2≤1536/(n:ℝ) := by
  filter_upwards [cutoff_geometry (C:=0) (by norm_num),eventually_ge_atTop (36:ℕ)] with n G hn
  intro z g
  have root : 6≤n.sqrt := Nat.le_sqrt'.mpr hn
  have gr : g+1≤2*n.sqrt := by have := G.2.2.2.2.2.2.2.2.1; dsimp [g,z]; omega
  have gn : (g+1)^2≤4*n := by
    have := Nat.pow_le_pow_left gr 2
    nlinarith [Nat.sqrt_le' n]
  have bound := ordered_triprime_quadratic K G.1 G.2.2.2.1 G.2.2.2.2.1.le
  have npos : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have gr' : (((g+1:ℕ):ℝ))^2≤4*(n:ℝ) := by exact_mod_cast gn
  constructor
  · by_cases zero : Iq K n=0
    · simp [zero]; positivity
    · have ip : 0 < (Iq K n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
      have hh : (n:ℝ)^2*(orderedTriprimes K z g:ℝ) ≤ 128*((g+1:ℕ):ℝ)^2*Iq K n := by exact_mod_cast bound
      rw [div_le_div_iff₀ ip npos]
      apply le_of_mul_le_mul_left _ npos
      nlinarith only [hh,mul_le_mul_of_nonneg_right gr' ip.le]
  · rw [div_pow,←mul_div_assoc,div_le_div_iff₀ (pow_pos npos _) npos]
    nlinarith only [mul_le_mul_of_nonneg_right gr' npos.le]

end SuperPolyChar2.Part49b
