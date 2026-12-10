import SuperPolyChar2.Part48eTotientCofactors
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # A strict numerical bound for the reciprocal-totient layer -/

namespace SuperPolyChar2.Part48e
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part36b1a Part46l5 Part47e
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

private noncomputable def localCost (K : Type*) [Field K] [Fintype K] (P : K[X]) : ℝ :=
  (((qK K:ℝ)^P.natDegree)-1)⁻¹

private theorem prime_formula {P : K[X]} (pm : P.Monic) (pi : Irreducible P) {e : ℕ} (pe : 0<e) :
    (qK K:ℝ)^(P^e).natDegree = (residueUnitCount (P^e):ℝ)*(1+localCost K P) := by
  let d := P.natDegree
  have fit : d≤e*d := Nat.le_mul_of_pos_left _ pe
  have q := qK_cast_ge_two (K:=K)
  have hpos : 1 < (qK K:ℝ)^d := one_lt_pow₀ (by linarith) pi.natDegree_pos.ne'
  have eq : (qK K:ℝ)^(e*d)=(qK K:ℝ)^(e*d-d)*(qK K:ℝ)^d := by
    rw [←pow_add,Nat.sub_add_cancel fit]
  rw [pm.natDegree_pow,totient_prime_power pm pi pe,
    Nat.cast_sub (Nat.pow_le_pow_right (by exact Fintype.card_pos (α:=K)) (Nat.sub_le _ _)),
    Nat.cast_pow,Nat.cast_pow]
  change _ = ((qK K:ℝ)^(e*d)-(qK K:ℝ)^(e*d-d))*(1+(((qK K:ℝ)^d)-1)⁻¹)
  rw [eq,←mul_sub_one,mul_assoc]
  field_simp
  ring

private theorem product_formula (S : Finset K[X]) (e : K[X]→ℕ)
    (pr : ∀ p∈S,p.Monic ∧ Irreducible p ∧ 0<e p) :
    (qK K:ℝ)^(∏ p∈S,p^e p).natDegree =
      (residueUnitCount (∏ p∈S,p^e p):ℝ)*∏ p∈S,(1+localCost K p) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty,natDegree_one,pow_zero,mul_one]
    rw [residueUnitCount,filter_true_of_mem (fun _ _ => isCoprime_one_right),card_univ,
      card_degreeLTK,natDegree_one,pow_zero,Nat.cast_one]
  | @insert P S hnot ih =>
    obtain ⟨pm,pi,pe⟩ := pr P (mem_insert_self ..)
    have old q (hq : q∈S) := pr q (mem_insert_of_mem hq)
    have cop : IsCoprime (P^e P) (∏ q∈S,q^e q) := IsCoprime.prod_right (fun q hq =>
      IsCoprime.pow_right (IsCoprime.pow_left (pi.coprime_iff_not_dvd.mpr (by
        intro dv
        exact hnot ((monic_prime_dvd_prime_eq pm (old q hq).1 pi.prime (old q hq).2.1.prime dv) ▸ hq)))))
    have hm := monic_prod_of_monic S (fun q => q^e q) (fun q hq => (old q hq).1.pow _)
    rw [prod_insert hnot,prod_insert hnot,(pm.pow _).natDegree_mul hm,pow_add,
      residue_unit_mul (pm.pow _) hm cop,Nat.cast_mul,prime_formula pm pi pe,ih old]
    ring

private theorem cost_nonneg (P : K[X]) : 0 ≤ localCost K P := by
  dsimp [localCost]
  exact inv_nonneg.mpr (sub_nonneg.mpr (one_le_pow₀ (by linarith [qK_cast_ge_two (K:=K)])))

/-- Expanding the local inverse-totient factors and counting multiples of
each squarefree divisor leaves an Euler product over the primes up to L. -/
theorem reciprocal_totient_euler (L : ℕ) :
    (∑ b : MonicDegK K L, (residueUnitCount b.1:ℝ)⁻¹) ≤
      ∏ P∈smoothPrimesK K L,(1+localCost K P*((qK K:ℝ)^P.natDegree)⁻¹) := by
  classical
  let U := smoothPrimesK K L
  let q := (qK K:ℝ)
  have qpos : 0<q := qK_cast_pos (K:=K)
  have ps (P : K[X]) (hP : P∈U) := mem_smoothPrimesK_iff.mp hP
  let co (S : Finset K[X]) := ∏ P∈S, localCost K P
  let D (S : Finset K[X]) := ∏ P∈S,P
  have main (b : MonicDegK K L) : (residueUnitCount b.1:ℝ)⁻¹ =
      (q^L)⁻¹ * ∑ S∈U.powerset, if D S ∣ b.1 then co S else 0 := by
    have H := product_formula (K:=K) (irredSuppK b.1) (multK b.1) (fun _ hp =>
      ⟨monic_of_mem_irredSuppK hp,irreducible_of_mem_irredSuppK hp,multK_pos_of_mem_irredSuppK hp⟩)
    rw [←monic_eq_prod_irredSuppK b.2.1,b.2.2,prod_one_add] at H
    have eq : U.powerset.filter (fun S => D S∣b.1)=(irredSuppK b.1).powerset := by
      ext S
      simp only [mem_filter,mem_powerset]
      constructor
      · rintro ⟨sub,hdiv⟩ P hp
        obtain ⟨hm,hi,_⟩ := ps P (sub hp)
        exact (mem_irredSuppK_iff b.2.1.ne_zero).mpr ⟨hm,hi,(dvd_prod_of_mem _ hp).trans hdiv⟩
      · intro sub
        refine ⟨fun P hp => ?_,?_⟩
        · obtain ⟨hm,hi,dv⟩ := (mem_irredSuppK_iff b.2.1.ne_zero).mp (sub hp)
          exact mem_smoothPrimesK_iff.mpr ⟨hm,hi,b.2.2 ▸ natDegree_le_of_dvd dv b.2.1.ne_zero⟩
        · exact (prod_monic_primes_dvd_iff_K (fun _ hp => monic_of_mem_irredSuppK (sub hp))
            (fun _ hp => prime_of_mem_irredSuppK (sub hp)) b.1).mpr
            (fun _ hp => ((mem_irredSuppK_iff b.2.1.ne_zero).mp (sub hp)).2.2)
    rw [←sum_filter,eq]
    change q^L = (residueUnitCount b.1:ℝ)*∑ S∈(irredSuppK b.1).powerset, co S at H
    field_simp [(totient_pos b.2.1).ne',qpos.ne']
    nlinarith only [H]
  simp_rw [main]
  rw [←mul_sum,sum_comm,mul_sum,prod_one_add]
  apply sum_le_sum
  intro S hS
  obtain sub := mem_powerset.mp hS
  have pm : (D S).Monic := monic_prod_of_monic S id (fun _ hp => (ps _ (sub hp)).1)
  have deg : (D S).natDegree = ∑ P∈S,P.natDegree := natDegree_prod_of_monic S id (fun _ hp => (ps _ (sub hp)).1)
  have rhs : (∏ P∈S,localCost K P*((qK K:ℝ)^P.natDegree)⁻¹)=co S*(q^(D S).natDegree)⁻¹ := by
    rw [prod_mul_distrib,prod_inv_distrib,deg,prod_pow_eq_pow_sum]
  rw [rhs,←sum_filter,sum_const,nsmul_eq_mul]
  by_cases ht : (D S).natDegree≤L
  · rw [card_monicDegK_dvd pm ht,Nat.cast_pow]
    have hq : q^L=q^(L-(D S).natDegree)*q^(D S).natDegree := by rw [←pow_add,Nat.sub_add_cancel ht]
    rw [hq]
    change _ ≤ co S * (q^(D S).natDegree)⁻¹
    dsimp only [q] at *
    field_simp; rfl
  · have empty : (univ.filter (fun b : MonicDegK K L => D S∣b.1))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      exact ht ((natDegree_le_of_dvd (mem_filter.mp hb).2 b.2.1.ne_zero).trans b.2.2.le)
    rw [empty,card_empty,Nat.cast_zero,zero_mul,mul_zero]
    exact mul_nonneg (prod_nonneg (fun P _ => cost_nonneg P)) (by positivity)

private noncomputable def layerProd (K : Type*) [Field K] [Fintype K] (d : ℕ) :=
  ∏ P∈monicIrredFinsetK K d,(1+localCost K P*((qK K:ℝ)^P.natDegree)⁻¹)

omit [CharP K 2] in
private theorem layer_power (d : ℕ) :
    layerProd K d = (1+(((qK K:ℝ)^d)-1)⁻¹*((qK K:ℝ)^d)⁻¹)^(Iq K d) := by
  classical
  unfold layerProd localCost
  rw [prod_congr rfl (fun P hP => by rw [(mem_monicIrredFinsetK_iff.mp hP).2.2]),
    prod_const]
  rfl

private theorem layer_ge_one (d : ℕ) : 1 ≤ layerProd K d := by
  apply one_le_prod₀
  intro P _
  exact le_add_of_nonneg_right (mul_nonneg (cost_nonneg P) (by positivity))

private theorem prime_layer_one :
    layerProd K 1 ≤ (9/4:ℝ) := by
  classical
  have q2 : 2≤qK K := by exact_mod_cast qK_cast_ge_two (K:=K)
  have cnt := Iq_upper_bound (K:=K) (d:=1) (by decide)
  rw [one_mul,pow_one] at cnt
  rw [layer_power,pow_one]
  let q := (qK K:ℝ)
  have qr : 2≤q := qK_cast_ge_two (K:=K)
  have qpos : 0<q := by linarith
  have qm : 0<q-1 := by linarith
  have x0 : 0 ≤ (q-1)⁻¹*q⁻¹ := by positivity
  by_cases b : qK K=2
  · apply (pow_le_pow_right₀ (le_add_of_nonneg_right x0) (cnt.trans b.le)).trans
    dsimp only [q];rw [b];norm_num
  · have q3 : 3≤q := by dsimp only [q];exact_mod_cast (show 3 ≤ qK K by omega)
    have prodB : (1+(q-1)⁻¹*q⁻¹)^Iq K 1 ≤ Real.exp ((Iq K 1:ℝ)*((q-1)⁻¹*q⁻¹)) := by
      rw [Real.exp_nat_mul]
      apply pow_le_pow_left₀ (by positivity)
      linarith only [Real.add_one_le_exp ((q-1)⁻¹*q⁻¹)]
    have nx : (Iq K 1:ℝ)*((q-1)⁻¹*q⁻¹) ≤ 1/2 := by
      have hi : (Iq K 1:ℝ)≤q := by dsimp only [q];exact_mod_cast cnt
      apply (mul_le_mul_of_nonneg_right hi x0).trans
      rw [show q*((q-1)⁻¹*q⁻¹)=(q-1)⁻¹ by field_simp]
      rw [one_div];exact inv_anti₀ (by norm_num : (0:ℝ)<2) (by linarith)
    apply prodB.trans ((Real.exp_le_exp.mpr nx).trans ?_)
    have twice := Real.exp_add (1/2:ℝ) (1/2)
    norm_num at twice
    nlinarith [Real.exp_one_lt_three,Real.exp_pos (1/2:ℝ)]

private theorem tail_log {d : ℕ} (hd : 3≤d) :
    layerProd K d ≤ Real.exp ((8/21:ℝ)*(1/2:ℝ)^d) := by
  rw [layer_power]
  let x := (qK K:ℝ)^d
  have q2 := qK_cast_ge_two (K:=K)
  have x4 : 8≤x := by
    calc (8:ℝ) = 2^3 := by norm_num
         _ ≤ (qK K:ℝ)^3 := pow_le_pow_left₀ (by norm_num) q2 3
         _ ≤ _ := pow_le_pow_right₀ (by linarith) hd
  have pos : 0<x := by linarith
  have fac : 0< x-1 := by linarith
  have hIq : (d:ℝ)*(Iq K d:ℝ)≤x := by
    dsimp only [x]; exact_mod_cast Iq_upper_bound (K:=K) (show 1≤d by omega)
  have hd' : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  have iq0 : (0:ℝ)≤Iq K d := by positivity
  have i2 : 3*(Iq K d:ℝ) ≤ x := by nlinarith [mul_nonneg (sub_nonneg.mpr hd') iq0]
  have en : (1+(x-1)⁻¹*x⁻¹)^Iq K d ≤ Real.exp ((Iq K d:ℝ)*((x-1)⁻¹*x⁻¹)) := by
    rw [Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [Real.add_one_le_exp ((x-1)⁻¹*x⁻¹)]
  apply en.trans (Real.exp_le_exp.mpr ?_)
  have le : (Iq K d:ℝ)*((x-1)⁻¹*x⁻¹) ≤ (8/21:ℝ)*x⁻¹ := by
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [←div_eq_mul_inv,div_le_iff₀ fac]
    nlinarith only [i2,x4]
  apply le.trans (mul_le_mul_of_nonneg_left _ (by norm_num))
  rw [one_div,inv_pow]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_left₀ (by norm_num) q2 d)

private theorem prime_layer_two : layerProd K 2 ≤ 169/144 := by
  have q2 := qK_cast_ge_two (K:=K)
  by_cases b : qK K=2
  · have ht := Iq_upper_bound (K:=K) (d:=2) (by decide)
    rw [b] at ht
    have cnt : Iq K 2 ≤ 2 := by omega
    rw [layer_power,b]
    norm_num
    apply (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤13/12) cnt).trans
    norm_num
  · let x := (qK K:ℝ)^2
    have q3 : (3:ℝ)≤qK K := by exact_mod_cast (show 3≤qK K by
      have H : 2≤qK K := by exact_mod_cast q2
      omega)
    have x9 : 9≤x := by dsimp [x]; nlinarith
    have x0 : 0<x := by linarith
    have x1 : 0<x-1 := by linarith
    have hI : (2:ℝ)*(Iq K 2:ℝ) ≤ x := by
      dsimp [x];exact_mod_cast Iq_upper_bound (K:=K) (d:=2) (by decide)
    rw [layer_power]
    have hsum : (Iq K 2:ℝ)*((x-1)⁻¹*x⁻¹) ≤ 1/16 := by
      field_simp
      nlinarith [mul_nonneg x0.le (sub_nonneg.mpr x9)]
    have en : (1+(x-1)⁻¹*x⁻¹)^Iq K 2 ≤ Real.exp ((Iq K 2:ℝ)*((x-1)⁻¹*x⁻¹)) := by
      rw [Real.exp_nat_mul]
      apply pow_le_pow_left₀ (by positivity)
      linarith only [Real.add_one_le_exp ((x-1)⁻¹*x⁻¹)]
    apply en.trans ((Real.exp_le_exp.mpr hsum).trans ?_)
    have s := Real.exp_bound_div_one_sub_of_interval (x:=(1/16:ℝ)) (by norm_num) (by norm_num)
    norm_num at s ⊢
    linarith

omit [CharP K 2] in
private theorem prime_layers (N : ℕ) :
    (∏ P ∈ smoothPrimesK K N,(1+localCost K P*((qK K:ℝ)^P.natDegree)⁻¹)) =
      ∏ d ∈ Icc 1 N,layerProd K d := by
  classical
  have he : smoothPrimesK K N = (Icc 1 N).biUnion (monicIrredFinsetK K) := by
    ext P
    simp only [mem_smoothPrimesK_iff,mem_biUnion,mem_Icc,mem_monicIrredFinsetK_iff]
    exact ⟨fun ⟨hm,hi,hd⟩ => ⟨_,⟨hi.natDegree_pos,hd⟩,hm,hi,rfl⟩,
      fun ⟨_,⟨_,hN⟩,hm,hi,hdeg⟩ => ⟨hm,hi,hdeg ▸ hN⟩⟩
  rw [he,prod_biUnion]
  · rfl
  intro x _ y _ hxy
  rw [Function.onFun,disjoint_left]
  intro P hp hq
  exact hxy ((mem_monicIrredFinsetK_iff.mp hp).2.2.symm.trans (mem_monicIrredFinsetK_iff.mp hq).2.2)

/-- A uniform strict bound obtained by isolating degrees one and two.
For degrees at least three the logarithm of the remaining product is at
most 2/21, using the elementary upper bound on each prime count. -/
theorem reciprocal_totient_lt_three (L : ℕ) :
    (∑ b : MonicDegK K L,(residueUnitCount b.1:ℝ)⁻¹) < 3 := by
  classical
  apply lt_of_le_of_lt (reciprocal_totient_euler (K:=K) L)
  rw [prime_layers]
  have inc : (∏ d ∈ Icc 1 L,layerProd K d) ≤ ∏ d ∈ Icc 1 (L+2),layerProd K d := by
    apply prod_le_prod_of_subset_of_one_le₀
    · intro d hd; exact mem_Icc.mpr ⟨(mem_Icc.mp hd).1,by have := (mem_Icc.mp hd).2;omega⟩
    · intro d _; exact zero_le_one.trans (layer_ge_one d)
    · intro d _ _;exact layer_ge_one d
  have part : Icc 1 (L+2) = insert 1 (insert 2 (Icc 3 (L+2))) := by ext d; simp;omega
  rw [part,prod_insert (by simp),prod_insert (by simp)] at inc
  have tail : (∏ d ∈ Icc 3 (L+2),layerProd K d) ≤ Real.exp (2/21) := by
    apply (prod_le_prod₀ (fun d _ => zero_le_one.trans (layer_ge_one d))
      (fun d hd => tail_log (K:=K) (mem_Icc.mp hd).1)).trans
    rw [←Real.exp_sum,←mul_sum]
    apply Real.exp_le_exp.mpr
    have tr : (∑ d∈Icc 3 (L+2),(1/2:ℝ)^d) = (1/2:ℝ)^3 * ∑ k∈range L,(1/2:ℝ)^k := by
      rw [mul_sum]
      refine sum_bij' (fun d _ => d-3) (fun k _ => k+3) ?_ ?_ ?_ ?_ ?_
      · intro d hd; have := mem_Icc.mp hd;rw [mem_range];omega
      · intro k hk; rw [mem_range] at hk; exact mem_Icc.mpr (by omega)
      · intro d hd; have := mem_Icc.mp hd;omega
      · intro k _;omega
      · intro d hd; have := (mem_Icc.mp hd).1;rw [←pow_add];congr 1;omega
    rw [tr,geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
    norm_num [div_sub_div]; nlinarith [pow_nonneg (by norm_num : 0≤(2:ℝ)⁻¹) L,
      pow_nonneg (by norm_num : 0≤(1/2:ℝ)) L]
  have ex := Real.exp_bound_div_one_sub_of_interval (x:=2/21) (by norm_num) (by norm_num)
  calc
    _ ≤ layerProd K 1*(layerProd K 2*∏ d∈Icc 3 (L+2),layerProd K d) := inc
    _ ≤ (9/4:ℝ)*((169/144:ℝ)*(1/(1-2/21))) := by
      apply mul_le_mul (prime_layer_one (K:=K)) _
        (mul_nonneg (zero_le_one.trans (layer_ge_one 2)) (prod_nonneg (fun d _ => zero_le_one.trans (layer_ge_one d)))) (by norm_num)
      apply mul_le_mul (prime_layer_two (K:=K)) (tail.trans ex)
        (prod_nonneg (fun d _ => zero_le_one.trans (layer_ge_one d))) (by norm_num)
    _ < _ := by norm_num

/-- The numerical P1 bound with the reciprocal-totient constant paid once. -/
theorem p1_conductor_error_twelve {D n k R Δ : ℕ} (hD : 0<D) (hn : D≤n) (hgap : R+Δ≤D)
    (S : ∀ r : ℕ, MonicDegK K r → Finset (MonicDegK K (k-r)))
    (hu : ∀ r c b, b∈S r c → IsCoprime c.1 b.1)
    (v : ∀ r : ℕ, MonicDegK K r → MonicDegK K (k-r) → K[X] → MonicDegK K n → ℂ)
    (hv : ∀ r c b P F, ‖v r c b P F‖≤1) :
    (∑ r ∈ range (R+1), ∑ c : MonicDegK K r, ∑ b ∈ S r c,
      (residueUnitCount c.1:ℝ)/(residueUnitCount (c.1*b.1):ℝ) *
      ∑ P ∈ monicIrredFinsetK K D,
       ‖∑ F : MonicDegK K n, if P∣F.1 then v r c b P F else 0‖/(residueUnitCount P:ℝ)) ≤
      (12/(D:ℝ)) * (qK K:ℝ)^(n-Δ) := by
  have small (L : ℕ) (s : Finset (MonicDegK K L)) :
      (∑ b∈s, (residueUnitCount b.1:ℝ)⁻¹) ≤ 3 := by
    apply le_trans _ (reciprocal_totient_lt_three (K:=K) L).le
    apply sum_le_sum_of_subset_of_nonneg (subset_univ s)
    intro b _ _
    positivity
  simpa only [show (4:ℝ)*3=12 by norm_num] using
    p1_conductor_error_of_layer (by norm_num : (0:ℝ)≤3) small hD hn hgap S hu v hv

end SuperPolyChar2.Part48e
