import SuperPolyChar2.Part46l5ResidueCounts
import SuperPolyChar2.Part36b1aCompositeApDensities

/-! # Reciprocal totients of polynomial cofactors in a fixed degree layer -/

namespace SuperPolyChar2.Part48e

open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part33a Part36b1a Part46l5 Part47e
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

omit [CharP K 2] in
/-- Nonunits modulo a prime power are exactly the residues divisible
by the underlying prime. -/
theorem totient_prime_power {P : K[X]} (hm : P.Monic) (hi : Irreducible P) {e : ℕ}
    (he : 0<e) : residueUnitCount (P^e) = qK K^(e*P.natDegree) -
      qK K^(e*P.natDegree-P.natDegree) := by
  classical
  let N := (P^e).natDegree
  have deg : N=e*P.natDegree := hm.natDegree_pow _
  have fit : P.natDegree≤N := deg ▸ Nat.le_mul_of_pos_left _ he
  have cop (a : degreeLT K N) : IsCoprime a.1 (P^e) ↔ ¬P∣a.1 := by
    rw [IsCoprime.pow_right_iff he,isCoprime_comm]
    exact hi.coprime_iff_not_dvd
  have split := card_filter_add_card_filter_not (s:=univ) (fun a : degreeLT K N => P∣a.1)
  have count := card_degreeLTK_ap_dvd (K:=K) (N:=N) (Q:=1) (C:=0) hm isCoprime_one_left fit
  simp only [one_mul,add_zero] at count
  have eq : univ.filter (fun a : degreeLT K N => IsCoprime a.1 (P^e)) =
      univ.filter (fun a : degreeLT K N => ¬P∣a.1) := by
    ext a; simp only [mem_filter, mem_univ, true_and, cop]
  change (univ.filter (fun a : degreeLT K N => IsCoprime a.1 (P^e))).card = _
  rw [eq]
  rw [count,card_univ,card_degreeLTK] at split
  have e := Nat.eq_sub_of_add_eq' split
  simpa only [deg] using e

private theorem prime_factor_cost {P : K[X]} (hm : P.Monic) (hi : Irreducible P) {e : ℕ}
    (he : 0<e) :
    (qK K:ℝ)^(P^e).natDegree ≤ (residueUnitCount (P^e):ℝ) *
      (1+(qK K:ℝ)^(-(P.natDegree:ℤ)))^2 := by
  have q2 := qK_cast_ge_two (K:=K)
  have q1 : 1 ≤ (qK K:ℝ) := by linarith
  let d := P.natDegree
  have pos : 0<d := hi.natDegree_pos
  have fit : d≤e*d := Nat.le_mul_of_pos_left _ he
  have hq : 2 ≤ (qK K:ℝ)^d := q2.trans ((le_of_eq (pow_one _).symm).trans
    (pow_le_pow_right₀ q1 (show 1≤d from pos)))
  have natq : 1 ≤ qK K := Fintype.card_pos
  have mon := Nat.pow_le_pow_right (n:=qK K) (by omega : 0<qK K) (show e*d-d≤e*d by omega)
  have deg : (P^e).natDegree=e*d := hm.natDegree_pow e
  rw [deg,totient_prime_power hm hi he,Nat.cast_sub mon,Nat.cast_pow,Nat.cast_pow,zpow_neg,zpow_natCast]
  change (qK K:ℝ)^(e*d) ≤ ((qK K:ℝ)^(e*d)-(qK K:ℝ)^(e*d-d)) *
    (1+((qK K:ℝ)^d)⁻¹)^2
  have pop : (qK K:ℝ)^(e*d) = (qK K:ℝ)^(e*d-d)*(qK K:ℝ)^d := by
    rw [←pow_add, Nat.sub_add_cancel fit]
  rw [pop, ←mul_sub_one]
  have base (x : ℝ) (hx : 2≤x) : x ≤ (x-1)*(1+x⁻¹)^2 := by
    have hp : 0<x := by linarith
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x by linarith)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (base _ hq) (by positivity)

private theorem product_cost (S : Finset K[X]) (e : K[X]→ℕ)
    (pr : ∀ P∈S,P.Monic ∧ Irreducible P ∧ 0<e P) :
    (qK K:ℝ)^(∏ P ∈ S,P^(e P)).natDegree ≤
      (residueUnitCount (∏ P ∈ S,P^(e P)) : ℝ) *
        ∏ P ∈ S,(1+(qK K:ℝ)^(-(P.natDegree:ℤ)))^2 := by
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
      residue_unit_mul (pm.pow _) hm cop,Nat.cast_mul]
    have hp := prime_factor_cost pm pi pe
    have hs := ih old
    calc _ ≤ ((residueUnitCount (P^e P):ℝ)*(1+(qK K:ℝ)^(-(P.natDegree:ℤ)))^2) *
                ((residueUnitCount (∏ q∈S,q^e q):ℝ)*∏ q∈S,(1+(qK K:ℝ)^(-(q.natDegree:ℤ)))^2) :=
               mul_le_mul hp hs (by positivity) (by positivity)
         _ = _ := by ring

/-- Degree-normalized inverse totient dominated by the square of the
prime-support product used in the elementary Selberg sieve. -/
theorem normalized_totient_cost {b : K[X]} (hm : b.Monic) :
    (qK K:ℝ)^b.natDegree ≤ (residueUnitCount b:ℝ)*(fBadModK b)^2 := by
  have H := product_cost (K:=K) (irredSuppK b) (multK b) (fun _ hp =>
    ⟨monic_of_mem_irredSuppK hp,irreducible_of_mem_irredSuppK hp,multK_pos_of_mem_irredSuppK hp⟩)
  rwa [←monic_eq_prod_irredSuppK hm,prod_pow] at H

/-- The bound is independent of the cofactor degree and the field. It
includes nonsquarefree cofactors and the unit modulus in degree zero. -/
theorem reciprocal_totient_layer (L : ℕ) :
    (∑ b : MonicDegK K L, ((residueUnitCount b.1:ℝ))⁻¹) ≤ Real.exp 3 := by
  have hq := pow_pos (qK_cast_pos (K:=K)) L
  have H := avg_fBadModK_sq_le (K:=K) L
  calc _ ≤ ∑ b : MonicDegK K L,(1/(qK K:ℝ)^L)*(fBadModK b.1)^2 := by
          apply sum_le_sum
          intro b _
          have hb := normalized_totient_cost b.2.1
          rw [b.2.2] at hb
          have pos : 0 < (residueUnitCount b.1:ℝ) := by
            by_contra! hc
            have := Nat.cast_nonneg (α:=ℝ) (residueUnitCount b.1)
            have hz := le_antisymm hc this
            rw [hz,zero_mul] at hb
            linarith
          rw [←one_div,div_mul_eq_mul_div,one_mul,div_le_div_iff₀ pos hq,one_mul,mul_comm]
          exact hb
       _ ≤ _ := by rw [←mul_sum];exact H

theorem totient_pos {b : K[X]} (hm : b.Monic) : 0 < (residueUnitCount b : ℝ) := by
  have h := normalized_totient_cost hm
  by_contra! hz
  rw [le_antisymm hz (Nat.cast_nonneg _),zero_mul] at h
  exact (not_le_of_gt (pow_pos (qK_cast_pos (K:=K)) _)) h

/-- Fixing the inducing conductor first leaves a complete monic cofactor
layer. Arbitrary restrictions, including coprimality, only decrease
this positive sum. -/
theorem restricted_totient_layer (L : ℕ) (S : Finset (MonicDegK K L)) :
    (∑ b ∈ S, ((residueUnitCount b.1:ℝ))⁻¹) ≤ Real.exp 3 := by
  classical
  apply le_trans _ (reciprocal_totient_layer (K:=K) L)
  apply sum_le_sum_of_subset_of_nonneg (subset_univ S)
  intro _ _ _
  positivity

/-- Each reduced residue character of the small modulus carries a factor
of its order in the denominator. The CRT identity cancels that factor
before summing over the remaining cofactor. -/
theorem conductor_weight_layer {c : K[X]} (hc : c.Monic) (L : ℕ)
    (S : Finset (MonicDegK K L)) (hu : ∀ b∈S, IsCoprime c b.1) :
    (∑ b ∈ S,(residueUnitCount c:ℝ)/(residueUnitCount (c*b.1):ℝ)) ≤ Real.exp 3 := by
  classical
  have eq (b : MonicDegK K L) (hb : b∈S) :
      (residueUnitCount c:ℝ)/(residueUnitCount (c*b.1):ℝ) =
        ((residueUnitCount b.1:ℝ))⁻¹ := by
    rw [residue_unit_mul hc b.2.1 (hu b hb),Nat.cast_mul]
    field_simp [(totient_pos hc).ne',(totient_pos b.2.1).ne']
  rw [sum_congr rfl eq]
  exact restricted_totient_layer L S

/-- The weighted prime-divisible part of a monic row. -/
theorem prime_multiple_error {D n : ℕ} (hD : 0<D) (hn : D≤n)
    (v : K[X]→MonicDegK K n→ℂ) (hv : ∀ P F, ‖v P F‖≤1) :
    (∑ P ∈ monicIrredFinsetK K D,
      ‖∑ F : MonicDegK K n, if P∣F.1 then v P F else 0‖ / (residueUnitCount P:ℝ)) ≤
        (2/(D:ℝ))*(qK K:ℝ)^(n-D) := by
  classical
  let q := (qK K : ℝ)
  have hq := qK_cast_ge_two (K:=K)
  have hq2 : 2≤q^D := hq.trans ((le_of_eq (pow_one _).symm).trans
    (pow_le_pow_right₀ (by dsimp [q];linarith : 1≤q) hD))
  have oneP (P : K[X]) (hP : P ∈ monicIrredFinsetK K D) :
      ‖∑ F : MonicDegK K n, if P∣F.1 then v P F else 0‖ / (residueUnitCount P:ℝ) ≤
      (q^(n-D)) * (2/q^D) := by
    obtain ⟨pm,pd,pi⟩ := mem_monicIrredFinsetK.mp hP
    have normcap : ‖∑ F : MonicDegK K n, if P∣F.1 then v P F else 0‖ ≤ q^(n-D) := by
      rw [←sum_filter]
      apply (norm_sum_le ..).trans
      calc _ ≤ ∑ _F ∈ univ.filter (fun F : MonicDegK K n => P∣F.1), (1:ℝ) :=
                 sum_le_sum fun F _ => hv P F
           _ = _ := by simp [card_monicDegK_dvd pm (pd ▸ hn),pd,q]
    have prime := totient_prime_power (K:=K) pm pi (e:=1) (by decide)
    simp only [pow_one,one_mul,pd,Nat.sub_self,pow_zero] at prime
    have pos : 0<q^D := by dsimp [q];positivity
    have cnt : (residueUnitCount P:ℝ)=q^D-1 := by
      rw [prime,Nat.cast_sub (by exact Nat.pow_pos (Fintype.card_pos (α:=K)))]
      simp [q]
    rw [cnt]
    apply (div_le_div_of_nonneg_right normcap (by linarith)).trans
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by dsimp [q]; positivity)
    rw [←one_div,div_le_div_iff₀ (by linarith) pos]
    linarith
  apply (sum_le_sum oneP).trans
  simp only [sum_const,nsmul_eq_mul]
  have upper : (D:ℝ)*((monicIrredFinsetK K D).card:ℝ)≤q^D := by
    change (D:ℝ)*(Iq K D:ℝ)≤(qK K:ℝ)^D
    exact_mod_cast Iq_upper_bound (K:=K) hD
  have pos : 0 < q^D := by dsimp [q]; positivity
  have dd : 0 < (D:ℝ) := by exact_mod_cast hD
  change _ ≤ (2/(D:ℝ))*q^(n-D)
  calc _ = (((monicIrredFinsetK K D).card:ℝ)*(2/q^D))*q^(n-D) := by ring
       _ ≤ _ := by
         apply mul_le_mul_of_nonneg_right _ (by dsimp [q]; positivity)
         rw [mul_div_assoc',div_le_div_iff₀ pos dd]
         nlinarith only [upper]

/-- For one fixed small conductor, the unit-group factor cancels before
the cofactor layer and the prime-divisible error are summed. The row
can depend on both factors of the short modulus. -/
private theorem fixed_conductor_error_of_layer {C : ℝ}
    (layer : ∀ (L : ℕ) (S : Finset (MonicDegK K L)), (∑ b ∈ S,(residueUnitCount b.1:ℝ)⁻¹) ≤ C) {D n L : ℕ} (hD : 0<D) (hn : D≤n)
    {c : K[X]} (hc : c.Monic) (S : Finset (MonicDegK K L))
    (hu : ∀ b∈S, IsCoprime c b.1) (v : MonicDegK K L→K[X]→MonicDegK K n→ℂ)
    (hv : ∀ b P F, ‖v b P F‖≤1) :
    (∑ b∈S,(residueUnitCount c:ℝ)/(residueUnitCount (c*b.1):ℝ) *
      ∑ P∈monicIrredFinsetK K D,
        ‖∑ F : MonicDegK K n, if P∣F.1 then v b P F else 0‖/(residueUnitCount P:ℝ)) ≤
        C * ((2/(D:ℝ))*(qK K:ℝ)^(n-D)) := by
  set cap := (2/(D:ℝ))*(qK K:ℝ)^(n-D)
  calc _ ≤ ∑ b∈S,(residueUnitCount c:ℝ)/(residueUnitCount (c*b.1):ℝ)*cap := by
          apply sum_le_sum
          intro b _
          apply mul_le_mul_of_nonneg_left (prime_multiple_error hD hn (v b) (hv b))
          positivity
       _ ≤ _ := by
         rw [←sum_mul]
         have weight (b : MonicDegK K L) (hb : b∈S) :
             (residueUnitCount c:ℝ)/(residueUnitCount (c*b.1):ℝ) = (residueUnitCount b.1:ℝ)⁻¹ := by
           rw [residue_unit_mul hc b.2.1 (hu b hb),Nat.cast_mul]
           field_simp [(totient_pos hc).ne',(totient_pos b.2.1).ne']
         rw [sum_congr rfl weight]
         exact mul_le_mul_of_nonneg_right (layer L S) (by dsimp [cap];positivity)

/-- The P1 error on all conductor degrees at most `R`, with a fixed
original short degree `k`. An arbitrary restricted cofactor layer is
allowed for each conductor. The saving requires `R+Δ ≤ D`, in particular
`2*Δ ≤ D` at the cutoff `R=Δ`. -/
theorem p1_conductor_error_of_layer {C : ℝ} (hC : 0 ≤ C)
    (layer : ∀ (L : ℕ) (S : Finset (MonicDegK K L)), (∑ b ∈ S,(residueUnitCount b.1:ℝ)⁻¹) ≤ C) {D n k R Δ : ℕ} (hD : 0<D) (hn : D≤n) (hgap : R+Δ≤D)
    (S : ∀ r : ℕ, MonicDegK K r → Finset (MonicDegK K (k-r)))
    (hu : ∀ r c b, b∈S r c → IsCoprime c.1 b.1)
    (v : ∀ r : ℕ, MonicDegK K r → MonicDegK K (k-r) → K[X] → MonicDegK K n → ℂ)
    (hv : ∀ r c b P F, ‖v r c b P F‖≤1) :
    (∑ r ∈ range (R+1), ∑ c : MonicDegK K r, ∑ b ∈ S r c,
      (residueUnitCount c.1:ℝ)/(residueUnitCount (c.1*b.1):ℝ) *
      ∑ P ∈ monicIrredFinsetK K D,
       ‖∑ F : MonicDegK K n, if P∣F.1 then v r c b P F else 0‖/(residueUnitCount P:ℝ)) ≤
      (4*C/(D:ℝ)) * (qK K:ℝ)^(n-Δ) := by
  classical
  let q := (qK K:ℝ)
  have q2 : 2≤q := qK_cast_ge_two (K:=K)
  have q1 : 1<q := by linarith
  set cap := C*((2/(D:ℝ))*q^(n-D))
  have geom : (∑ r∈range (R+1),q^r) ≤ 2*q^R := by
    rw [geom_sum_eq (by linarith : q≠1),div_le_iff₀ (by linarith : 0<q-1),pow_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr q2) (pow_nonneg (by linarith : 0≤q) R)]
  calc _ ≤ ∑ r∈range (R+1),∑ _c : MonicDegK K r,cap :=
           sum_le_sum fun r _ => sum_le_sum fun c _ =>
             fixed_conductor_error_of_layer layer hD hn c.2.1 (S r c) (hu r c) (v r c) (hv r c)
       _ = (∑ r∈range (R+1),q^r)*cap := by
         simp only [sum_const,card_univ,card_monicDegK,nsmul_eq_mul,Nat.cast_pow]
         exact (sum_mul ..).symm
       _ ≤ (2*q^R)*cap := mul_le_mul_of_nonneg_right geom (by dsimp [cap,q];positivity)
       _ = (4*C/(D:ℝ))*q^(R+(n-D)) := by rw [pow_add];dsimp only [cap];ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1.le (by omega)) (by positivity)

/-- The P1 error on all conductor degrees at most `R`, with a fixed
original short degree `k`. An arbitrary restricted cofactor layer is
allowed for each conductor. The saving requires `R+Δ ≤ D`, in particular
`2*Δ ≤ D` at the cutoff `R=Δ`. -/
theorem p1_conductor_error {D n k R Δ : ℕ} (hD : 0<D) (hn : D≤n) (hgap : R+Δ≤D)
    (S : ∀ r : ℕ, MonicDegK K r → Finset (MonicDegK K (k-r)))
    (hu : ∀ r c b, b∈S r c → IsCoprime c.1 b.1)
    (v : ∀ r : ℕ, MonicDegK K r → MonicDegK K (k-r) → K[X] → MonicDegK K n → ℂ)
    (hv : ∀ r c b P F, ‖v r c b P F‖≤1) :
    (∑ r ∈ range (R+1), ∑ c : MonicDegK K r, ∑ b ∈ S r c,
      (residueUnitCount c.1:ℝ)/(residueUnitCount (c.1*b.1):ℝ) *
      ∑ P ∈ monicIrredFinsetK K D,
       ‖∑ F : MonicDegK K n, if P∣F.1 then v r c b P F else 0‖/(residueUnitCount P:ℝ)) ≤
      (4*Real.exp 3/(D:ℝ)) * (qK K:ℝ)^(n-Δ) := by
  exact p1_conductor_error_of_layer (by positivity) restricted_totient_layer hD hn hgap S hu v hv

/-- The reciprocal totient mass of a single prime layer. -/
theorem prime_totient_layer {D : ℕ} (hD : 0<D) :
    (∑ P ∈ monicIrredFinsetK K D, ((residueUnitCount P:ℝ))⁻¹) ≤ 2/(D:ℝ) := by
  classical
  have H := prime_multiple_error (K:=K) hD (n:=D) le_rfl (fun _ _ => (1:ℂ)) (by simp)
  have inner {P : K[X]} (hP : P ∈ monicIrredFinsetK K D) :
      (∑ F : MonicDegK K D, if P∣F.1 then (1:ℂ) else 0) = 1 := by
    rw [sum_boole]
    obtain ⟨hm,deg,_⟩ := mem_monicIrredFinsetK.mp hP
    rw [card_monicDegK_dvd hm deg.le,deg,Nat.sub_self,pow_zero,Nat.cast_one]
  rw [sum_congr rfl (fun P hP => by rw [inner hP,norm_one,one_div]),Nat.sub_self,pow_zero,mul_one] at H
  exact H

end SuperPolyChar2.Part48e
