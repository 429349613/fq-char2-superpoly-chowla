import SuperPolyChar2.Part36b1aCompositeApDensities
import SuperPolyChar2.Part46eSquareDivisorTail

/-! # Square divisors among shifted prime polynomials

The prime count in a square-divisor class uses a Selberg upper bound on the
short quotient box. For large divisors, comparison with the entire monic
layer is effective. Both arguments apply before any use of equidistribution
of prime polynomials in fixed arithmetic progressions.
-/

namespace SuperPolyChar2.Part46k

open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part33a Part36b1a Part46e
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

/-- Actual prime mass of one residue condition (normalized by the number
of monic irreducibles of degree n). -/
noncomputable def primeMass (K : Type*) [Field K] [Fintype K] (n : ℕ) (p : K[X] → Prop) : ℝ :=
  (((monicIrredFinsetK K n).filter p).card : ℝ) / Iq K n

omit [Fintype K] [CharP K 2] in
private theorem sub_monic_mem {n : ℕ} {a b : K[X]} (ha : a.Monic) (hb : b.Monic)
    (da : a.natDegree=n) (db : b.natDegree=n) : a-b ∈ degreeLT K n := by
  rw [mem_degreeLT]
  calc
    _ < a.degree := Polynomial.degree_sub_lt_left (by rw [degree_eq_natDegree ha.ne_zero,
      degree_eq_natDegree hb.ne_zero,da,db]) ha.ne_zero (by rw [ha.leadingCoeff,hb.leadingCoeff])
    _ = _ := by rw [degree_eq_natDegree ha.ne_zero,da]

/-- Selberg's upper bound for a single shifted square-divisor condition on
prime inputs. No coprimality hypothesis on the shift is needed. -/
theorem prime_square_ap_card {n j : ℕ} (hn : 0<n) {Q : K[X]} (hQ : Q.Monic)
    (hi : Irreducible Q) (hdeg : Q.natDegree=j) (h : K[X]) :
    let N := n-2*j
    (((monicIrredFinsetK K n).filter fun P => Q^2 ∣ P+h).card : ℝ) ≤
      8*(qK K:ℝ)^N/((N/2+1:ℕ):ℝ) := by
  classical
  intro N
  let S := (monicIrredFinsetK K n).filter (fun P => Q^2 ∣ P+h)
  change (S.card:ℝ) ≤ _
  by_cases hS : S.Nonempty
  · obtain ⟨p₀,h₀⟩ := hS
    have h₀' := mem_monicIrredFinsetK_iff.mp (mem_filter.mp h₀).1
    let M := Q^2
    have hm : M.Monic := hQ.pow 2
    have dm : M.natDegree=2*j := by dsimp [M];rw [natDegree_pow,hdeg]
    let B := (univ : Finset (degreeLT K N)).filter (fun t =>
      Irreducible (M*t.1+p₀) ∧ N/2 < (M*t.1+p₀).natDegree)
    have sub : S ⊆ B.image (fun t => M*t.1+p₀) := by
      intro p hp
      have hp' := mem_monicIrredFinsetK_iff.mp (mem_filter.mp hp).1
      have mem := sub_monic_mem hp'.1 h₀'.1 hp'.2.2 h₀'.2.2
      let u : degreeLT K N := ⟨(p-p₀)/ₘM, by
        simpa only [N,dm] using divByMonic_mem_degreeLTK_33a hm mem⟩
      have hdvd : M ∣ p-p₀ := by
        have hh := dvd_sub (mem_filter.mp hp).2 (mem_filter.mp h₀).2
        simpa only [add_sub_add_right_eq_sub] using hh
      have he : M*u.1+p₀=p := by
        have hh := Polynomial.modByMonic_add_div (p-p₀) M
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hm).mpr hdvd,zero_add] at hh
        dsimp only [u];rw [hh];abel
      exact Finset.mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,he ▸ ⟨hp'.2.1,by
        rw [hp'.2.2];dsimp [N];omega⟩⟩,he⟩
    apply ((Nat.cast_le.mpr ((card_le_card sub).trans Finset.card_image_le)) :
      (S.card:ℝ) ≤ (B.card:ℝ)).trans
    have hsel := selberg1_ap_irred_card_le_composite (K:=K) (N:=N) (z:=N/2) (by omega) hm p₀
    have hf : fBadModK (K:=K) M ≤ 4 := by
      have hl := fBadModK_le_two_of_irred hQ hi
      dsimp [M];rw [pow_two]
      exact (fBadModK_mul_le hQ.ne_zero hQ.ne_zero).trans (by
        nlinarith [mul_le_mul hl hl (fBadModK_ge_one (K:=K) Q |>.trans' (by norm_num)) (by norm_num : (0:ℝ)≤2)])
    apply hsel.trans
    gcongr
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS,card_empty,Nat.cast_zero]; positivity

/-- For a short squared modulus, the prime-normalized loss is bounded by
a constant times its ordinary residue density. -/
theorem prime_square_ap_mass {n j : ℕ} (hn : 0<n) (hj : 4*j≤n) {Q : K[X]}
    (hQ : Q.Monic) (hi : Irreducible Q) (dj : Q.natDegree=j) (h : K[X]) :
    primeMass K n (fun P => Q^2 ∣ P+h) ≤ 64 / (qK K:ℝ)^(2*j) := by
  have hit := prime_square_ap_card hn hQ hi dj h
  let q : ℝ := qK K
  have hq : 0 < q := qK_cast_pos
  have hI : 0 < (Iq K n:ℝ) := by
    have h := Iq_lower_bound (K:=K) hn
    have hp : 0 < qK K^n := pow_pos Fintype.card_pos _
    have hnI : Iq K n ≠ 0 := by
      intro he
      rw [he,mul_zero,mul_zero] at h
      exact hp.not_ge h
    exact_mod_cast Nat.pos_of_ne_zero hnI
  have H : q^n ≤ 2*((n:ℝ)*Iq K n) := by dsimp [q]; exact_mod_cast Iq_lower_bound (K:=K) hn
  rw [primeMass,div_le_iff₀ hI]
  apply hit.trans
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (pow_pos hq _),
    mul_assoc, ←pow_add, show n-2*j+2*j=n by omega]
  have hr : (n:ℝ) ≤ 4*((((n-2*j)/2+1:ℕ)):ℝ) := by
    exact_mod_cast (by omega : n ≤ 4*((n-2*j)/2+1))
  change 8*q^n ≤ 64*(_ : ℝ)*_
  nlinarith [mul_le_mul_of_nonneg_right hr hI.le]


omit [CharP K 2] in
theorem prime_card_le_pow (j : ℕ) : (monicIrredFinsetK K j).card ≤ qK K^j := by
  classical
  let F (v : MonicDegK K j) := v.1
  have hs : monicIrredFinsetK K j ⊆ univ.image F := by
    intro p hp
    obtain ⟨hm,_,hd⟩ := mem_monicIrredFinsetK_iff.mp hp
    exact mem_image.mpr ⟨⟨p,hm,hd⟩,mem_univ _,rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans_eq (by rw [card_univ,card_monicDegK]))

/-- Sum over all prime square divisors of one short degree, with each
incidence counted even when the same shifted input has several divisors. -/
theorem short_degree_tail (h : K[X]) {n j : ℕ} (hn : 0<n) (hj : 4*j≤n) :
    (∑ Q ∈ monicIrredFinsetK K j, primeMass K n (fun P => Q^2 ∣ P+h)) ≤
      64*((qK K:ℝ)⁻¹)^j := by
  calc
    _ ≤ ∑ _Q ∈ monicIrredFinsetK K j, 64/(qK K:ℝ)^(2*j) := by
      apply sum_le_sum
      intro Q hQ
      obtain ⟨hm,hi,hd⟩ := mem_monicIrredFinsetK_iff.mp hQ
      exact prime_square_ap_mass hn hj hm hi hd h
    _ ≤ (qK K:ℝ)^j*(64/(qK K:ℝ)^(2*j)) := by
      rw [sum_const,nsmul_eq_mul]
      gcongr
      exact_mod_cast prime_card_le_pow (K:=K) j
    _ = _ := by
      rw [two_mul,pow_add,inv_pow]
      field_simp [pow_ne_zero j (qK_cast_pos (K:=K)).ne']

/-- For every individual degree above the Selberg range, comparison with
the whole monic layer costs at most the inverse prime density. -/
theorem long_degree_tail (h : K[X]) {n j : ℕ} (hn : 0<n) (hj : 2*j≤n) :
    (∑ Q ∈ monicIrredFinsetK K j, primeMass K n (fun P => Q^2 ∣ P+h)) ≤
      2*n*((qK K:ℝ)⁻¹)^j := by
  classical
  let q : ℝ := qK K
  have hq : 0 < q := qK_cast_pos
  have lb : q^n ≤ 2*((n:ℝ)*Iq K n) := by dsimp [q]; exact_mod_cast Iq_lower_bound (K:=K) hn
  have hI : 0 < (Iq K n:ℝ) := by
    by_contra! hI
    have := pow_pos hq n
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hI]
  have cap (Q : K[X]) (hQ : Q∈monicIrredFinsetK K j) :
      ((monicIrredFinsetK K n).filter (fun P => Q^2∣P+h)).card ≤ qK K^(n-2*j) := by
    obtain ⟨hm,_,hd⟩ := mem_monicIrredFinsetK_iff.mp hQ
    let S := (univ : Finset (MonicDegK K n)).filter fun p => Q^2∣p.1+h
    have hs : ((monicIrredFinsetK K n).filter (fun P => Q^2∣P+h)) ⊆ S.image Subtype.val := by
      intro p hp
      obtain ⟨hpI,hpD⟩ := mem_filter.mp hp
      obtain ⟨hm',_,hd'⟩ := mem_monicIrredFinsetK_iff.mp hpI
      exact mem_image.mpr ⟨⟨p,hm',hd'⟩,mem_filter.mpr ⟨mem_univ _,hpD⟩,rfl⟩
    have dQ : (Q^2).natDegree=2*j := by rw [natDegree_pow,hd]
    have he : S.card=qK K^(n-2*j) := by
      simpa only [S,dQ,one_mul] using card_monicDegK_ap_dvd (N:=n) (Q:=1) (C:=h)
        (hm.pow 2) isCoprime_one_left (by rwa [dQ])
    exact (card_le_card hs).trans (card_image_le.trans_eq he)
  unfold primeMass
  rw [←Finset.sum_div,div_le_iff₀ hI]
  calc
    _ ≤ ∑ _Q ∈ monicIrredFinsetK K j, q^(n-2*j) := by
      apply sum_le_sum; intro Q hQ
      dsimp only [q];exact_mod_cast cap Q hQ
    _ ≤ q^j*q^(n-2*j) := by
      rw [sum_const,nsmul_eq_mul];gcongr
      dsimp only [q];exact_mod_cast prime_card_le_pow (K:=K) j
    _ = q^n*(q⁻¹)^j := by
      rw [←pow_add,inv_pow,←div_eq_mul_inv,eq_div_iff (pow_ne_zero _ hq.ne'),←pow_add]
      congr 1;omega
    _ ≤ _ := by
      simpa only [q,mul_assoc,mul_comm,mul_left_comm] using
        mul_le_mul_of_nonneg_right lb (pow_nonneg (inv_nonneg.mpr hq.le) j)


/-- Mass of a prime square in a reduced residue class. -/
noncomputable def localBad (K : Type*) [Field K] [Fintype K] (Q : K[X]) : ℝ :=
  (((qK K : ℝ)^Q.natDegree)*((qK K : ℝ)^Q.natDegree-1))⁻¹

/-- Fixed-modulus prime polynomial theorem restricted to the reduced classes
and square moduli needed here. It is an explicit proposition, with no global
instance. The product on the right is the reciprocal of the unit-group size. -/
def FixedPrimeAP (K : Type*) [Field K] [Fintype K] (h : K[X]) : Prop :=
  ∀ S : Finset K[X], (∀ Q ∈ S, Q.Monic ∧ Irreducible Q ∧ ¬Q∣h) →
    Tendsto (fun n => primeMass K n (fun P => (∏ Q ∈ S, Q^2) ∣ P+h)) atTop
      (nhds (∏ Q ∈ S, localBad K Q))

omit [Fintype K] [CharP K 2] in
private theorem square_product_dvd {S : Finset K[X]} (hs : ∀ Q ∈ S, Q.Monic ∧ Irreducible Q)
    (f : K[X]) : (∏ Q ∈ S, Q^2) ∣ f ↔ ∀ Q ∈ S, Q^2 ∣ f := by
  constructor
  · intro h Q hQ
    exact dvd_trans (Finset.dvd_prod_of_mem (fun Q : K[X] => Q^2) hQ) h
  · apply Finset.prod_dvd_of_coprime
    intro p hp q hq hpq
    have hprime := (hs p hp).2
    have hcop : IsCoprime p q := hprime.coprime_iff_not_dvd.mpr fun h =>
      hpq (monic_prime_dvd_prime_eq (hs p hp).1 (hs q hq).1 hprime.prime (hs q hq).2.prime h)
    exact hcop.pow_left.pow_right

omit [CharP K 2] in
/-- Inclusion-exclusion transfers joint fixed-modulus prime densities to the
finite Euler product. The modulus varies only after the degree limit. -/
theorem finite_prime_euler (h : K[X]) (hap : FixedPrimeAP K h) (S : Finset K[X])
    (hs : ∀ Q ∈ S, Q.Monic ∧ Irreducible Q ∧ ¬Q ∣ h) :
    Tendsto (fun n => primeMass K n (fun P => ∀ Q∈S, ¬Q^2 ∣ P+h)) atTop
      (nhds (∏ Q ∈ S, (1-localBad K Q))) := by
  classical
  let (p : Prop) : Decidable p := Classical.propDecidable _
  let term (T : Finset K[X]) (n : ℕ) := (-1:ℝ)^T.card *
    primeMass K n (fun P => ∀ Q ∈ T, Q^2 ∣ P+h)
  have hx (P : K[X]) (T : Finset K[X]) :
      (∏ Q ∈ T, if Q^2 ∣ P+h then (1:ℝ) else 0) =
        if ∀ Q∈T, Q^2 ∣ P+h then 1 else 0 := by
    by_cases H : ∀ Q∈T, Q^2 ∣ P+h
    · rw [ite_eq_left H]
      exact Finset.prod_eq_one fun i hi => ite_eq_left (H i hi)
    · rw [ite_eq_right H]
      push Not at H
      obtain ⟨Q,hQ,hn⟩ := H
      exact Finset.prod_eq_zero hQ (ite_eq_right hn)
  have he (P : K[X]) : (if ∀ Q∈S, ¬Q^2 ∣ P+h then (1:ℝ) else 0) =
      ∑ T∈S.powerset, (-1:ℝ)^T.card*(if ∀ Q∈T,Q^2 ∣ P+h then 1 else 0) := by
    let a (Q : K[X]) : ℝ := if Q^2 ∣ P+h then 1 else 0
    have hp : (∏ Q∈S, (1+(-1)*a Q)) = if ∀ Q∈S, ¬Q^2 ∣ P+h then (1:ℝ) else 0 := by
      by_cases H : ∀ Q∈S, ¬Q^2 ∣ P+h
      · rw [ite_eq_left H]
        exact Finset.prod_eq_one fun Q hQ => by simp [a,H Q hQ]
      · rw [ite_eq_right H]
        push Not at H
        obtain ⟨Q,hQ,hd⟩ := H
        exact Finset.prod_eq_zero hQ (by simp [a,hd])
    rw [← hp,Finset.prod_one_add]
    apply sum_congr rfl
    intro T _
    rw [Finset.prod_mul_distrib,prod_const,hx]
  have hmass n : primeMass K n (fun P => ∀ Q∈S, ¬Q^2 ∣ P+h) =
      ∑ T ∈ S.powerset, term T n := by
    unfold term primeMass
    have co (p : K[X] → Prop) : (((monicIrredFinsetK K n).filter p).card : ℝ) =
        ∑ f ∈ monicIrredFinsetK K n, if p f then (1:ℝ) else 0 := by rw [sum_boole]
    simp_rw [co]
    change (∑ P ∈ monicIrredFinsetK K n, if ∀ Q∈S, ¬Q^2∣P+h then (1:ℝ) else 0) / _ = _
    conv_lhs => enter [1,2,P]; rw [he P]
    rw [Finset.sum_comm,Finset.sum_div]
    apply sum_congr rfl
    intro T _
    rw [←Finset.mul_sum,mul_div_assoc]
  have hterm T (hT : T ∈ S.powerset) : Tendsto (term T) atTop
      (nhds ((-1:ℝ)^T.card * ∏ Q∈T, localBad K Q)) := by
    have sub := Finset.mem_powerset.mp hT
    have H := hap T (fun Q hQ => hs Q (sub hQ))
    simp_rw [square_product_dvd (fun Q hQ => ⟨(hs Q (sub hQ)).1,(hs Q (sub hQ)).2.1⟩)] at H
    exact tendsto_const_nhds.mul H
  have hlim := tendsto_finsetSum S.powerset hterm
  simp_rw [hmass]
  convert hlim using 2
  simp_rw [sub_eq_add_neg,←neg_one_mul (localBad K _)]
  rw [Finset.prod_one_add]
  simp_rw [Finset.prod_mul_distrib,prod_const]


theorem geom_tail {u : ℝ} (hu : 0≤u) (h1 : u<1) (k N : ℕ) :
    ∑ j ∈ Icc k N, u^j ≤ u^k/(1-u) := by
  by_cases h : k≤N
  · rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
    simp only [pow_add,←mul_sum]
    rw [geom_sum_eq h1.ne]
    have hfrac : (u^(N+1-k)-1)/(u-1) ≤ 1/(1-u) := by
      rw [←neg_div_neg_eq,neg_sub,neg_sub]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hu (N+1-k)]) (by linarith)
    simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hfrac (pow_nonneg hu k)
  · rw [Icc_eq_empty_of_lt (by omega),sum_empty];positivity

/-- All prime-square incidences past the cutoff, on the correct prime scale.
The first term is uniform in the degree. The second tends to zero as the
degree increases. -/
theorem prime_tail_total (h : K[X]) (k n : ℕ) (hn : 0<n) :
    let u := (qK K : ℝ)⁻¹
    (∑ j ∈ Icc k (n/2), ∑ Q ∈ monicIrredFinsetK K j,
      primeMass K n (fun P => Q^2 ∣ P+h)) ≤
      64*u^k/(1-u) + 2*n*u^(n/4+1)/(1-u) := by
  classical
  intro u
  have hq := qK_cast_ge_two (K:=K)
  have hu : 0 ≤ u := by dsimp [u];positivity
  have h1 : u<1 := (inv_lt_one₀ (qK_cast_pos (K:=K))).mpr (by linarith)
  let b j := ∑ Q ∈ monicIrredFinsetK K j, primeMass K n (fun P => Q^2∣P+h)
  let U := Icc k (n/2)
  let V := U.filter (fun j => n/4<j)
  have hsub : V ⊆ Icc (n/4+1) (n/2) := by
    intro j hj
    obtain ⟨hx,hy⟩ := mem_filter.mp hj
    exact mem_Icc.mpr ⟨hy,(mem_Icc.mp hx).2⟩
  change ∑ j ∈ U, b j ≤ _
  calc
    _ ≤ ∑ j ∈ U, (64*u^j + (if n/4<j then 2*n*u^j else 0)) := by
      apply sum_le_sum
      intro j hj
      by_cases hh : n/4<j
      · rw [ite_eq_left hh]
        have hj' := (mem_Icc.mp hj).2
        exact (long_degree_tail h hn (by omega : 2*j≤n)).trans (le_add_of_nonneg_left (by positivity))
      · rw [ite_eq_right hh,add_zero]
        exact short_degree_tail h hn (by omega)
    _ = 64 * (∑ j ∈ U,u^j) + 2*n*(∑ j ∈ V,u^j) := by
      rw [sum_add_distrib,←Finset.sum_filter,←mul_sum,←mul_sum]
    _ ≤ _ := by
      rw [mul_div_assoc,mul_div_assoc (2*(n:ℝ))]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (geom_tail hu h1 _ _) (by norm_num)
      · exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun j _ _ => pow_nonneg hu j).trans (geom_tail hu h1 _ _)) (by positivity)

noncomputable def cutoffPrimes (K : Type*) [Field K] [Fintype K] (h : K[X]) (k : ℕ) :=
  (smoothPrimesK K k).filter (fun Q => ¬Q∣h)

noncomputable def finiteDensity (K : Type*) [Field K] [Fintype K] (h : K[X]) (k : ℕ) : ℝ :=
  ∏ Q∈cutoffPrimes K h k, (1-localBad K Q)

/-- Euler product ordered by prime degree. -/
noncomputable def squarefreeConstant (K : Type*) [Field K] [Fintype K] (h : K[X]) : ℝ :=
  ⨅ k : ℕ, finiteDensity K h k

omit [CharP K 2] in
theorem local_range {Q : K[X]} (hi : Irreducible Q) : 0≤localBad K Q ∧ localBad K Q≤1 := by
  have hd := Irreducible.natDegree_pos hi
  have hq : 2≤(qK K:ℝ) := by
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have hp : 2 ≤ (qK K:ℝ)^Q.natDegree := calc
    _ ≤ (qK K:ℝ)^1 := by simpa using hq
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hd
  unfold localBad
  have hu : 1 ≤ (qK K:ℝ)^Q.natDegree*((qK K:ℝ)^Q.natDegree-1) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  exact ⟨inv_nonneg.mpr (by linarith),inv_le_one_of_one_le₀ hu⟩

omit [CharP K 2] in
theorem finiteDensity_tendsto (h : K[X]) :
    Tendsto (finiteDensity K h) atTop (nhds (squarefreeConstant K h)) := by
  have hb (k : ℕ) (Q : K[X]) (hQ : Q∈cutoffPrimes K h k) : 0≤1-localBad K Q ∧ 1-localBad K Q≤1 := by
    obtain ⟨hn,hu⟩ := local_range ((mem_smoothPrimesK_iff.mp (mem_filter.mp hQ).1).2.1)
    exact ⟨by linarith,by linarith⟩
  apply tendsto_atTop_ciInf
  · intro k l hkl
    apply Finset.prod_le_prod_of_subset_of_le_one₀
    · intro Q hQ
      obtain ⟨hit,ok⟩ := mem_filter.mp hQ
      obtain ⟨m,i,d⟩ := mem_smoothPrimesK_iff.mp hit
      exact mem_filter.mpr ⟨mem_smoothPrimesK_iff.mpr ⟨m,i,d.trans hkl⟩,ok⟩
    · exact fun Q hQ => (hb l Q hQ).1
    · exact fun Q hQ _ => (hb l Q hQ).2
  · refine ⟨0,?_⟩
    rintro _ ⟨k,rfl⟩
    exact Finset.prod_nonneg (fun Q hQ => (hb k Q hQ).1)

end SuperPolyChar2.Part46k
