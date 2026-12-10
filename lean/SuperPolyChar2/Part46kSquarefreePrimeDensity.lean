import SuperPolyChar2.Part46k0FinitePrimeSieve

/-! # Squarefree prime density from the fixed-modulus prime polynomial theorem -/

namespace SuperPolyChar2.Part46k

open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part33a Part36b1a Part46e
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

set_option maxHeartbeats 1000000 in
/-- The full squarefree indicator differs from its finite sieve only in
the tail already bounded above. Primes dividing the shift are removed
without a loss since the input is itself prime of larger degree. -/
theorem cutoff_error (h : K[X]) (n k : ℕ) (hn : h.natDegree<n) :
    let S := cutoffPrimes K h k
    let u := (qK K : ℝ)⁻¹
    |primeMass K n (fun P => ∀ Q∈S, ¬Q^2∣P+h) - primeMass K n (fun P => Squarefree (P+h))| ≤
      64*u^(k+1)/(1-u) + 2*n*u^(n/4+1)/(1-u) := by
  classical
  intro S u
  let (P : K[X]) : Decidable (∀ Q∈S, ¬Q^2∣P+h) := Classical.propDecidable _
  let I := monicIrredFinsetK K n
  let avoided := @Finset.filter (K[X]) (fun P => ∀ Q∈S, ¬Q^2∣P+h) (fun _ => Classical.propDecidable _) I
  let sqfree := @Finset.filter (K[X]) (fun P => Squarefree (P+h)) (fun _ => Classical.propDecidable _) I
  have hs : sqfree ⊆ avoided := by
    intro P hP
    refine mem_filter.mpr ⟨(mem_filter.mp hP).1,?_⟩
    intro Q hQ hbad
    have hi := (mem_smoothPrimesK_iff.mp (mem_filter.mp hQ).1).2.1
    exact hi.not_isUnit ((mem_filter.mp hP).2 Q (by simpa [sq] using hbad))
  have cover : avoided \ sqfree ⊆ (Icc (k+1) (n/2)).biUnion (fun j =>
      (monicIrredFinsetK K j).biUnion fun Q => I.filter fun P => Q^2∣P+h) := by
    intro P hP
    obtain ⟨hA,hN⟩ := mem_sdiff.mp hP
    obtain ⟨hPI,havoid⟩ := mem_filter.mp hA
    obtain ⟨hPm,hPi,hPd⟩ := mem_monicIrredFinsetK_iff.mp hPI
    have HM : (P+h).Monic := hPm.add_of_left (degree_lt_degree (hPd ▸ hn))
    have HD : (P+h).natDegree=n := (natDegree_add_eq_left_of_natDegree_lt (hPd ▸ hn)).trans hPd
    have hsf : ¬ Squarefree (P+h) := fun hh => hN (mem_filter.mpr ⟨hPI,hh⟩)
    rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero HM.ne_zero] at hsf
    push Not at hsf
    obtain ⟨x,hx,hx2⟩ := hsf
    let Q := normalize x
    have hQ : Q.Monic := Polynomial.monic_normalize hx.ne_zero
    have hQi : Irreducible Q := (associated_normalize x).irreducible_iff.mp hx
    have hdiv : Q^2 ∣ P+h := dvd_trans (show Associated (x^2) (Q^2) from (associated_normalize x).pow_pow).symm.dvd
      (by simpa [sq] using hx2)
    have hwidth := natDegree_le_of_dvd hdiv HM.ne_zero
    rw [natDegree_pow,HD] at hwidth
    have hh : ¬Q∣h := by
      intro hd
      have qp : Q∣P := by
        have h0 := dvd_sub (dvd_trans (dvd_pow_self Q (by decide : 2≠0)) hdiv) hd
        simpa using h0
      have eq := monic_prime_dvd_prime_eq hQ hPm hQi.prime hPi.prime qp
      rw [eq,hPd] at hwidth
      omega
    have hbig : k<Q.natDegree := by
      by_contra! hsmall
      exact havoid Q (mem_filter.mpr ⟨mem_smoothPrimesK_iff.mpr ⟨hQ,hQi,hsmall⟩,hh⟩) hdiv
    exact mem_biUnion.mpr ⟨Q.natDegree,mem_Icc.mpr ⟨hbig,by omega⟩,mem_biUnion.mpr
      ⟨Q,mem_monicIrredFinsetK_iff.mpr ⟨hQ,hQi,rfl⟩,mem_filter.mpr ⟨hPI,hdiv⟩⟩⟩
  have hbound : (avoided \ sqfree).card ≤ ∑ j∈Icc (k+1) (n/2), ∑ Q ∈ monicIrredFinsetK K j,
      (I.filter (fun P => Q^2 ∣ P+h)).card := (card_le_card cover).trans (Finset.card_biUnion_le.trans
    (sum_le_sum fun j _ => Finset.card_biUnion_le))
  have he : (avoided.card:ℝ)-(sqfree.card:ℝ) = (avoided \ sqfree).card := by
    rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
  change |(avoided.card:ℝ)/Iq K n-(sqfree.card:ℝ)/Iq K n|≤_
  rw [←sub_div,he,abs_of_nonneg (by positivity)]
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hbound : ((avoided \ sqfree).card:ℝ) ≤
      ((∑ j∈Icc (k+1) (n/2), ∑ Q ∈ monicIrredFinsetK K j,
        (I.filter (fun P => Q^2∣P+h)).card : ℕ):ℝ)) (Nat.cast_nonneg (Iq K n))).trans
  have H := prime_tail_total h (k+1) n (by omega)
  unfold primeMass at H
  simpa only [Nat.cast_sum,Finset.sum_div,I] using H


private theorem tail_at_quarter {u : ℝ} (h0 : 0≤u) (h1 : u<1) :
    Tendsto (fun n : ℕ => 2*(n:ℝ)*u^(n/4+1)/(1-u)) atTop (nhds 0) := by
  have hidx : Tendsto (fun n : ℕ => n/4+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (4*m)] with n hn
    omega
  have hp := (tendsto_self_mul_const_pow_of_lt_one h0 h1).comp hidx
  have hupper : Tendsto (fun n : ℕ => 8*((n/4+1:ℕ):ℝ)*u^(n/4+1)/(1-u)) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_assoc, mul_zero, zero_div] using
      ((tendsto_const_nhds (x:= (8:ℝ))).mul hp).div_const (1-u)
  apply squeeze_zero (fun n => div_nonneg (by positivity) (by linarith)) _ hupper
  intro n
  apply div_le_div_of_nonneg_right _ (by linarith)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg h0 _)
  exact_mod_cast (by omega : 2*n ≤ 8*(n/4+1))

/-- The shifted squarefree prime density, conditional only on the explicit
fixed-modulus PNT above. The Selberg and full-layer estimates handle all
moduli that grow with the degree. -/
theorem squarefree_prime_density (h : K[X]) (hap : FixedPrimeAP K h) :
    Tendsto (fun n => primeMass K n (fun P => Squarefree (P+h))) atTop
      (nhds (squarefreeConstant K h)) := by
  classical
  let u := (qK K:ℝ)⁻¹
  have hu : 0≤u := (inv_pos.mpr (qK_cast_pos (K:=K))).le
  have h1 : u<1 := (inv_lt_one₀ (qK_cast_pos (K:=K))).mpr (by linarith [qK_cast_ge_two (K:=K)])
  have early : Tendsto (fun k : ℕ => 64*u^(k+1)/(1-u)) atTop (nhds 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hu h1
    simpa only [pow_succ,mul_zero,zero_mul,zero_div] using
      ((tendsto_const_nhds (x:=(64:ℝ))).mul (hp.mul_const u)).div_const (1-u)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have small : 0 < ε/5 := by linarith
  have A := (Metric.tendsto_nhds.mp early (ε/5) small).and
    (Metric.tendsto_nhds.mp (finiteDensity_tendsto (K:=K) h) (ε/5) small)
  obtain ⟨k,hk₁,hk₂⟩ := A.exists
  have hk' : 64*u^(k+1)/(1-u)<ε/5 := by
    rw [Real.dist_eq,sub_zero] at hk₁
    exact (le_abs_self _).trans_lt hk₁
  have hf := finite_prime_euler h hap (cutoffPrimes K h k) (fun Q hQ => by
    obtain ⟨hS,hh⟩ := mem_filter.mp hQ
    obtain ⟨hm,hi,_⟩ := mem_smoothPrimesK_iff.mp hS
    exact ⟨hm,hi,hh⟩)
  have late := Metric.tendsto_nhds.mp (tail_at_quarter hu h1) (ε/5) small
  filter_upwards [Metric.tendsto_nhds.mp hf (ε/5) small,late,
    eventually_ge_atTop (h.natDegree+1)] with n hfn hlate hn
  have ht := cutoff_error h n k (by omega)
  have hcut : dist (primeMass K n fun P => Squarefree (P+h))
      (primeMass K n fun P => ∀ Q∈cutoffPrimes K h k, ¬Q^2∣P+h) < 2*ε/5 := by
    rw [dist_comm,Real.dist_eq]
    apply ht.trans_lt
    rw [Real.dist_eq,sub_zero] at hlate
    change 64*u^(k+1)/(1-u)+2*(n:ℝ)*u^(n/4+1)/(1-u)<_
    linarith [le_abs_self (2*(n:ℝ)*u^(n/4+1)/(1-u))]
  change dist _ _ < _
  have htri := dist_triangle (primeMass K n fun P => Squarefree (P+h))
    (primeMass K n fun P => ∀ Q∈cutoffPrimes K h k, ¬Q^2∣P+h) (squarefreeConstant K h)
  have htri' := dist_triangle
    (primeMass K n fun P => ∀ Q∈cutoffPrimes K h k, ¬Q^2∣P+h)
    (finiteDensity K h k) (squarefreeConstant K h)
  change dist _ (finiteDensity K h k) < _ at hfn
  linarith


omit [CharP K 2] in
private theorem local_small {Q : K[X]} (hir : Irreducible Q) :
    localBad K Q ≤ 2/((qK K:ℝ)^Q.natDegree)^2 ∧ localBad K Q < 1 := by
  let z := (qK K:ℝ)^Q.natDegree
  have hq : 2 ≤ (qK K:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hz : 2≤z := hq.trans (by
    have h := pow_le_pow_right₀ (by linarith : 1 ≤ (qK K:ℝ)) hir.natDegree_pos
    simpa [z] using h)
  have hp : 0<z*(z-1) := mul_pos (by linarith) (by linarith)
  change (z*(z-1))⁻¹ ≤ 2/z^2 ∧ (z*(z-1))⁻¹<1
  constructor
  · rw [←one_div,div_le_div_iff₀ hp (sq_pos_of_pos (by linarith))]
    nlinarith [mul_nonneg (show 0≤z by linarith) (show 0≤z-2 by linarith)]
  · apply (inv_lt_one₀ hp).mpr
    nlinarith [mul_nonneg (show 0≤z-1 by linarith) (show 0≤z-2 by linarith)]

omit [CharP K 2] in
private theorem local_degree_sum (j : ℕ) :
    ∑ Q ∈ monicIrredFinsetK K j, localBad K Q ≤ 2*((qK K:ℝ)⁻¹)^j := by
  have hp := pow_pos (show 0<(qK K:ℝ) by exact_mod_cast (Fintype.card_pos (α:=K))) j
  calc
    _ ≤ ∑ _Q ∈ monicIrredFinsetK K j, 2/((qK K:ℝ)^j)^2 := by
      apply sum_le_sum
      intro Q hQ
      obtain ⟨_,hi,hd⟩ := mem_monicIrredFinsetK_iff.mp hQ
      simpa only [hd] using (local_small hi).1
    _ ≤ (qK K:ℝ)^j*(2/((qK K:ℝ)^j)^2) := by
      rw [sum_const,nsmul_eq_mul];gcongr
      exact_mod_cast prime_card_le_pow (K:=K) j
    _ = _ := by rw [inv_pow];field_simp

private theorem one_sub_sum_le_product {α : Type*} (s : Finset α) (v : α → ℝ)
    (hv : ∀ a∈s, 0≤v a ∧ v a≤1) : 1-(∑ a∈s,v a) ≤ ∏ a∈s,(1-v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [sum_insert ha,prod_insert ha]
    have h0 := hv a (mem_insert_self _ _)
    have hmem (i) (hi : i∈t) := hv i (mem_insert_of_mem hi)
    have hsum := Finset.sum_nonneg (fun i hi => (hmem i hi).1)
    have hh := mul_le_mul_of_nonneg_left (ih hmem) (sub_nonneg.mpr h0.2)
    nlinarith [mul_nonneg h0.1 hsum]

omit [CharP K 2] in
/-- Strict positivity follows by fixing the finitely many primes through
degree three. The rest remove at most one quarter in total Euler mass. -/
theorem squarefreeConstant_pos (h : K[X]) : 0 < squarefreeConstant K h := by
  classical
  let T := cutoffPrimes K h 3
  have good (n : ℕ) (Q : K[X]) (hq : Q∈cutoffPrimes K h n) := (mem_smoothPrimesK_iff.mp (mem_filter.mp hq).1)
  have hprod : 0<finiteDensity K h 3 :=
    Finset.prod_pos fun Q hQ => sub_pos.mpr (local_small (good 3 Q hQ).2.1).2
  have hq : 2≤(qK K:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α:=K))
  let u := (qK K:ℝ)⁻¹
  have hu : 0≤u := (inv_pos.mpr (by linarith : 0<(qK K:ℝ))).le
  have hh : u≤1/2 := by
    change ((qK K:ℝ))⁻¹ ≤ 1/2
    rw [←one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq
  have mono {i j : ℕ} (hle : i≤j) : cutoffPrimes K h i ⊆ cutoffPrimes K h j := by
    intro Q hQ
    obtain ⟨hm,hi,hd⟩ := good i Q hQ
    exact mem_filter.mpr ⟨mem_smoothPrimesK_iff.mpr ⟨hm,hi,hd.trans hle⟩,(mem_filter.mp hQ).2⟩
  have lb (k : ℕ) : finiteDensity K h 3 / 2 ≤ finiteDensity K h k := by
    by_cases hk : k<3
    · have le : finiteDensity K h 3 ≤ finiteDensity K h k :=
        prod_le_prod_of_subset_of_le_one₀ (mono hk.le)
          (fun Q hQ => sub_nonneg.mpr (local_range (good 3 Q hQ).2.1).2)
          (fun Q hQ _ => by linarith [(local_range (good 3 Q hQ).2.1).1])
      linarith
    let S := cutoffPrimes K h k
    let A := S \ T
    have hS := mono (i:=3) (by omega : 3≤k)
    have tail : ∑ Q∈A,localBad K Q ≤ 1/2 := by
      have hc : A ⊆ (Icc 4 k).biUnion (monicIrredFinsetK K) := by
        intro Q hQ
        obtain ⟨hsk,hst⟩ := mem_sdiff.mp hQ
        obtain ⟨hm,hi,hd⟩ := good k Q hsk
        have hlow : 4 ≤ Q.natDegree := by
          by_contra! hh
          exact hst (mem_filter.mpr ⟨mem_smoothPrimesK_iff.mpr ⟨hm,hi,by omega⟩,(mem_filter.mp hsk).2⟩)
        exact mem_biUnion.mpr ⟨Q.natDegree,mem_Icc.mpr ⟨hlow,hd⟩,mem_monicIrredFinsetK_iff.mpr ⟨hm,hi,rfl⟩⟩
      have hpos (Q : K[X]) (hq : Q ∈ (Icc 4 k).biUnion (monicIrredFinsetK K)) : 0≤localBad K Q := by
        obtain ⟨j,_,hQ⟩ := mem_biUnion.mp hq
        exact (local_range (mem_monicIrredFinsetK_iff.mp hQ).2.1).1
      apply (sum_le_sum_of_subset_of_nonneg hc (fun Q hQ _ => hpos Q hQ)).trans
      rw [sum_biUnion]
      · apply (sum_le_sum (fun j _ => local_degree_sum (K:=K) j)).trans
        rw [←mul_sum]
        have bound := geom_tail hu (by linarith : u<1) 4 k
        change 2*(∑ i ∈ Icc 4 k,u^i) ≤ _
        apply (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ)≤2)).trans
        have hp := pow_le_pow_left₀ hu hh 4
        rw [mul_div_assoc',div_le_iff₀ (by linarith)]
        norm_num at hp;linarith
      · intro a ha b hb hab
        apply Finset.disjoint_left.mpr
        intro Q hQa hQb
        exact hab ((mem_monicIrredFinsetK_iff.mp hQa).2.2.symm.trans (mem_monicIrredFinsetK_iff.mp hQb).2.2)
    have hprodA := one_sub_sum_le_product A (localBad K) (fun Q hQ => local_range (good k Q (mem_sdiff.mp hQ).1).2.1)
    have he : finiteDensity K h k = (∏ Q∈A,(1-localBad K Q))*finiteDensity K h 3 := by
      exact (Finset.prod_sdiff hS).symm
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_right (show 1/2≤∏ Q∈A,(1-localBad K Q) by linarith) hprod.le]
  exact lt_of_lt_of_le (half_pos hprod) (le_ciInf lb)

end SuperPolyChar2.Part46k
