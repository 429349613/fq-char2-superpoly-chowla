import SuperPolyChar2.Part45jAxisCovariance
import SuperPolyChar2.Part45kWitnessEnergy
import SuperPolyChar2.Part45lUpperWitnesses
import SuperPolyChar2.Part45oEvenCovariance

/-! # Replacement of the two-slope prime witness by its constant density -/

namespace SuperPolyChar2.Part45s

open Finset Part39a Part45e
open scoped Classical

variable {X I G : Type*} [Fintype X] [Fintype I] [Fintype G] [DecidableEq G]

/-- The sum over the joint slope pair and all label cells is on counting
measure. Squaring after restricting to one cell does not cost two powers
of the number of cells: the indicator functions partition the rows. -/
theorem cell_pair_error (j : X → G) (f : X → I → ℝ) {p M : ℝ}
    (hop : TransposeEnergyBound (fun x i => f x i - p) M) :
    ∑ g, ∑ i, ∑ b, (∑ x, if j x=g then f x i*f x b-p^2 else 0)^2 ≤
      2*M*(∑ i, ∑ x, (f x i)^2) + 2*p^2*Fintype.card I*M*Fintype.card X := by
  classical
  let mask (g : G) (x : X) : ℝ := if j x=g then 1 else 0
  let a (g : G) (i b : I) := ∑ x, (f x b-p)*(mask g x*f x i)
  let z (g : G) (i : I) := ∑ x, (f x i-p)*mask g x
  have he (g : G) (i b : I) :
      (∑ x, if j x=g then f x i*f x b-p^2 else 0) = a g i b+p*z g i := by
    dsimp only [a,z]
    rw [Finset.mul_sum, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : j x=g <;> simp only [mask,h,ite_true,ite_false,one_mul,mul_one,zero_mul,mul_zero] <;> ring
  have hmask (x : X) : ∑ g, (mask g x)^2 = 1 := by simp [mask,ite_pow]
  have zbound : ∑ g, ∑ i, (z g i)^2 ≤ M*(Fintype.card X:ℝ) := by
    calc
      _ ≤ ∑ g, M*∑ x, (mask g x)^2 := Finset.sum_le_sum fun g _ => hop (mask g)
      _ = _ := by rw [←Finset.mul_sum, Finset.sum_comm]; simp [hmask]
  have abound : ∑ g, ∑ i, ∑ b, (a g i b)^2 ≤ M*(∑ i, ∑ x, (f x i)^2) := by
    calc
      _ ≤ ∑ g, ∑ i, M * ∑ x, (mask g x * f x i)^2 :=
        Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun i _ => hop (fun x => mask g x*f x i)
      _ = _ := by
        simp_rw [←Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        simp_rw [mul_pow, ←Finset.sum_mul, hmask, one_mul]
  have estimate (g : G) (i b : I) :
      (a g i b + p*z g i)^2 ≤ 2*(a g i b)^2 + 2*p^2*(z g i)^2 := by
    nlinarith only [sq_nonneg (a g i b - p*z g i)]
  simp_rw [he]
  calc
    _ ≤ ∑ g, ∑ i, ∑ b, (2*(a g i b)^2 + 2*p^2*(z g i)^2) :=
      Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => estimate g i b
    _ = 2*(∑ g, ∑ i, ∑ b, (a g i b)^2) +
        ((Fintype.card I:ℝ)*(2*p^2))*(∑ g, ∑ i, (z g i)^2) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ←mul_assoc, ←Finset.mul_sum]
    _ ≤ _ := by
      have zterm := mul_le_mul_of_nonneg_left zbound
        (show 0 ≤ (Fintype.card I:ℝ)*(2*p^2) by positivity)
      nlinarith only [abound,zterm]

/-- Columns outside the selected slope family have constant witness p.
Their centered transpose coefficients vanish, even if all columns are excluded. -/
theorem pad_transpose_bound (good : I → Prop) [DecidablePred good] (f : X → I → ℝ)
    {p M : ℝ} (hop : TransposeEnergyBound (fun x (i : {b // good b}) => f x i.1-p) M) :
    TransposeEnergyBound (fun x i => (if good i then f x i else p)-p) M := by
  intro v
  let z (i : I) := (∑ x, ((if good i then f x i else p)-p)*v x)^2
  have eq := Fintype.sum_subtype_add_sum_subtype good z
  have zero (i : {b // ¬good b}) : z i.1 = 0 := by simp [z,i.2]
  have same (i : {b // good b}) : z i.1 = (∑ x, (f x i.1-p)*v x)^2 := by simp [z,i.2]
  change ∑ i, z i ≤ _
  rw [←eq]
  simp only [zero,same,sum_const_zero,add_zero]
  exact hop v

omit [Fintype G] in
private theorem fibre_sum (j : X → G) (g : G) (v : X → ℝ) :
    ∑ u : {x // j x=g}, v u.1 = ∑ x, if j x=g then v x else 0 := by
  classical
  rw [←Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun _ => by simp) v).symm

/-- Mean square, over the full slope pair and the label, of the
conditional two-slope error measured against p². -/
noncomputable def labelError (j : X → G) (f : X → I → ℝ) (p : ℝ) : ℝ :=
  wAvg (fun g => wAvg (fun i => wAvg (fun b =>
    (Part45j.fibreMean j (fun x => f x i*f x b-p^2) g)^2)))

theorem label_error_bound (j : X → G) (f : X → I → ℝ) {p M : ℝ} {k : ℕ}
    (uniform : ∀ g, Fintype.card {x // j x=g}=k)
    (hp : 0 ≤ p) (hp1 : p≤1) (hM : 0 ≤ M)
    (hop : TransposeEnergyBound (fun x i => f x i-p) M)
    (mass : ∀ i, ∑ x, (f x i)^2 ≤ 2*Fintype.card X*p) :
    labelError j f p ≤ 6*M*p*(Fintype.card G:ℝ) / ((Fintype.card I:ℝ)*Fintype.card X) := by
  classical
  have N : Fintype.card X = Fintype.card G*k := by
    simpa only [Fintype.card_sigma, uniform, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
      using (Fintype.card_congr (Equiv.sigmaFiberEquiv j)).symm
  have h (g : G) (i b : I) : (Part45j.fibreMean j (fun x => f x i*f x b-p^2) g)^2 =
      (∑ x, if j x=g then f x i*f x b-p^2 else 0)^2/(k:ℝ)^2 := by
    rw [Part45j.fibreMean, wAvg, uniform, fibre_sum j g (fun x => f x i*f x b-p^2), div_pow]
  have H := cell_pair_error j f hop
  have ht : (∑ i, ∑ x, (f x i)^2) ≤ Fintype.card I*(2*Fintype.card X*p) := by
    simpa using (Finset.sum_le_sum fun i (_ : i∈(univ : Finset I)) => mass i)
  have hb : ∑ g, ∑ i, ∑ b, (∑ x, if j x=g then f x i*f x b-p^2 else 0)^2 ≤
      6*M*p*Fintype.card I*Fintype.card X := by
    apply H.trans
    have ht' := mul_le_mul_of_nonneg_left ht (show 0≤2*M by positivity)
    have hp' := mul_le_mul_of_nonneg_right hp1 hp
    have last := mul_le_mul_of_nonneg_right hp' (show 0≤2*(Fintype.card I:ℝ)*M*Fintype.card X by positivity)
    nlinarith only [ht',last]
  unfold labelError
  simp only [wAvg,h,←Finset.sum_div]
  by_cases hi : Fintype.card I = 0
  · simp [hi]
  by_cases hg : Fintype.card G = 0
  · simp [hg, N]
  by_cases hk : k=0
  · simp [hk,N]
  have Hpos (n : ℕ) (hn : n≠0) : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have iPos := Hpos _ hi
  have gPos := Hpos _ hg
  have kPos := Hpos _ hk
  rw [N,Nat.cast_mul] at hb ⊢
  field_simp
  nlinarith only [hb]

open Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part33a Part44b Part44i Part44v Part45g Part45k
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance box (d : ℕ) : Fintype (degreeLT K d) := fintypeDegreeLTK K d
noncomputable local instance monicLayer (d : ℕ) : Fintype (MonicDegK K d) := fintypeMonicDegK K d

/-- Both projected layers have the affine coordinates of a complete coefficient box. -/
structure BoxChart (u : X → K[X]) (d : ℕ) where
  translate : K[X]
  boxEquiv : X ≃ degreeLT K d
  value : ∀ x, u x = translate + (boxEquiv x).1

noncomputable def monicBoxChart (d : ℕ) : BoxChart (fun x : MonicDegK K d => x.1) d where
  translate := Polynomial.X^d
  boxEquiv := (Part32d.monicOfDegLT d).symm
  value x := congrArg Subtype.val ((Part32d.monicOfDegLT d).apply_symm_apply x).symm

noncomputable def evenBoxChart (d : ℕ) : BoxChart (fun x : degreeLT K d => x.1) d where
  translate := 0
  boxEquiv := Equiv.refl _
  value x := by simp

private theorem chart_frequency {u : X → K[X]} {d t : ℕ} (C : BoxChart u d)
    (hd : 0 < d) (hdt : d ≤ 2*t) :
    TransposeEnergyBound (fun x (z : ↥(fractions (F:=K) t)) =>
      primeSign z.1.1 z.1.2 (u x)) ((qK K:ℝ)^(2*t)) := by
  classical
  apply transpose_energy_dual _ (by positivity)
  intro a
  let b (z : ↥(fractions (F:=K) t)) := a z * primeSign z.1.1 z.1.2 C.translate
  have HS := prime_large_sieve (fractions (F:=K) t) hd
    (fun _ hz => (mem_fractions hz).1) (fun _ hz => (mem_fractions hz).2.1)
    (fun _ hz => (mem_fractions hz).2.2.1) (fun _ hz => (mem_fractions hz).2.2.2.1)
    (fun _ hz => (mem_fractions hz).2.2.2.2) b
  have hb (z : ↥(fractions (F:=K) t)) : (b z)^2 = (a z)^2 := by
    simp only [b,mul_pow,primeSign_sq,mul_one]
  simp_rw [hb] at HS
  unfold wAvg at HS
  rw [card_degreeLTK,Nat.cast_pow] at HS
  have HH := (div_le_iff₀ (pow_pos (qK_cast_pos (K:=K)) d)).mp HS
  have eqs := C.boxEquiv.sum_comp (fun v : degreeLT K d => (∑ z, b z*primeSign z.1.1 z.1.2 v.1)^2)
  rw [←eqs] at HH
  rw [mul_right_comm,←pow_add,Nat.sub_add_cancel hdt] at HH
  simpa only [C.value,primeSign_add,b,mul_left_comm,mul_comm,mul_assoc] using HH

/-- Fourier factorization and the affine-box large sieve give the complete
centered transpose bound for either parity and any admissible core family. -/
theorem chart_witness_energy {u : X → K[X]} {d t : ℕ} (C : BoxChart u d)
    (ht : 0 < t) (hd : 0 < d) (hdt : d ≤ 2*t)
    (b v : I → K[X]) (hb : ∀ i,b i≠0) (db : ∀ i,(b i).natDegree<t)
    {M : ℝ} (hM : 0≤M) (hL : TransposeEnergyBound
      (fun (z : ↥(fractions (F:=K) t)) i => witnessPhase (b i) (v i) z.1) M) :
    TransposeEnergyBound (fun x i => affineCount t (b i) (v i) (u x)-primeDensity K t) M := by
  classical
  have hn := (pow_pos (qK_cast_pos (K:=K)) t).ne'
  have entry (x : X) (i : I) :
      affineCount t (b i) (v i) (u x)-primeDensity K t =
        ((qK K:ℝ)^t)⁻¹ * ∑ z : ↥(fractions (F:=K) t),
          primeSign z.1.1 z.1.2 (u x)*witnessPhase (b i) (v i) z.1 := by
    have H := centered_witness_fourier ht (hb i) (db i) (v i) (u x)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul] at H
    rw [show ∑ z : ↥(fractions (F:=K) t), primeSign z.1.1 z.1.2 (u x)*witnessPhase (b i) (v i) z.1 =
        ∑ z : ↥(fractions (F:=K) t), witnessPhase (b i) (v i) z.1*primeSign z.1.1 z.1.2 (u x)
        by apply Finset.sum_congr rfl; intro _ _; ring, ←H,←mul_assoc,inv_mul_cancel₀ hn,one_mul]
    simp only [affineCount,primeDensity,div_eq_mul_inv,Iq]
  have H := factored_transpose_energy _ _ (scale:=((qK K:ℝ)^t)⁻¹) (chart_frequency C hd hdt) hL hM
  have e : (((qK K:ℝ)^t)⁻¹)^2*M*(qK K:ℝ)^(2*t) = M := by
    rw [mul_comm 2 t,pow_mul]; field_simp
  rw [e] at H
  simpa only [entry] using H

private theorem chart_sum {u : X → K[X]} {d t : ℕ} (C : BoxChart u d) (htd : t≤d)
    {b : K[X]} (hb : b≠0) (db : b.natDegree<t) (v : K[X]) :
    ∑ x, affineCount t b v (u x) = Fintype.card X * primeDensity K t := by
  classical
  simp only [affineCount]
  rw [Finset.sum_comm]
  have hit (p : ↥(monicIrredFinsetK K t)) :
      (∑ x, if p.1 ∣ b*u x+v then (1:ℝ) else 0) = (qK K:ℝ)^(d-t) := by
    obtain ⟨hm,hi,dt⟩ := mem_monicIrredFinsetK_iff.mp p.2
    have unit : ¬p.1 ∣ b := fun h => db.not_ge (dt ▸ natDegree_le_of_dvd h hb)
    have tr := C.boxEquiv.sum_comp (fun y : degreeLT K d =>
      if p.1 ∣ b*y.1 + (b*C.translate+v) then (1:ℝ) else 0)
    have eqv (x:X) : b*u x+v = b*(C.boxEquiv x).1+(b*C.translate+v) := by rw [C.value]; ring
    simp_rw [eqv, tr,Finset.sum_boole]
    rw [card_degreeLTK_ap_dvd hm (hi.coprime_iff_not_dvd.mpr unit).symm (dt.trans_le htd),dt,Nat.cast_pow]
  have hc := Fintype.card_congr C.boxEquiv
  simp only [hit, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    hc,card_degreeLTK,Nat.cast_pow,primeDensity,Iq]
  rw [show (qK K:ℝ)^d = (qK K:ℝ)^(d-t)*(qK K:ℝ)^t by rw [←pow_add,Nat.sub_add_cancel htd]]
  field_simp [(pow_pos (qK_cast_pos (K:=K)) t).ne']

/-- Admissibility is tested before centering. The ambient slope degree
layer, and hence its counting denominator, is independent of the axis. -/
def goodCore (π h q : K[X]) : Prop := Squarefree q ∧ IsCoprime q π ∧ IsCoprime q h

noncomputable def paddedWitness (t : ℕ) (π h s : K[X]) (U q : K[X]) : ℝ :=
  if goodCore π h q then affineCount t (s*q) (axisD π (q*h)) U else primeDensity K t

private theorem density_bounds {t : ℕ} (ht : 0<t) :
    0 < primeDensity K t ∧ primeDensity K t ≤ 1 ∧ 1 ≤ 2*(t:ℝ)*primeDensity K t := by
  have hq := pow_pos (qK_cast_pos (K:=K)) t
  have htR : 1≤(t:ℝ) := by exact_mod_cast ht
  have hl : (qK K:ℝ)^t ≤ 2*((t:ℝ)*(Iq K t:ℝ)) := by exact_mod_cast Iq_lower_bound (K:=K) ht
  have hu : (t:ℝ)*Iq K t ≤ (qK K:ℝ)^t := by exact_mod_cast Iq_upper_bound (K:=K) ht
  have hpos : 0 < (Iq K t:ℝ) := by
    by_contra! h; nlinarith only [hl,hq,mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ)≤t by positivity) h]
  refine ⟨div_pos hpos hq, ?_, ?_⟩
  · rw [primeDensity, div_le_iff₀ hq,one_mul]
    nlinarith [mul_le_mul_of_nonneg_right htR hpos.le]
  · rw [primeDensity,←mul_div_assoc, le_div_iff₀ hq,one_mul]
    linarith only [hl]

private theorem normalize_label {E p T Q G N D : ℝ}
    (hT : 0<T) (hQ : 0<Q) (hG : 0≤G) (hN : 0<N) (hD : 0<D)
    (hp : 0<p) (hlow : 1≤2*T*p) (H : E≤6*(4*Q/T)*p*G/(N*D)) :
    E/p^4 ≤ 192*T^2*Q*G/(D*N) := by
  have pow3 : 1≤(2*T*p)^3 := one_le_pow₀ hlow
  apply (div_le_iff₀ (pow_pos hp _)).mpr
  apply H.trans
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left pow3 hG]

/-- Relative mean-square error in a full equal-sized partition. Either
parity may be used for the coefficient chart. Ineligible columns include
all cores divisible by the prime axis; their contribution is padded before
the Gram sum and the bound uses the original cardinality. -/
theorem scheduled_label_error [Nonempty I] {u : X → K[X]} {A B n g r t d m : ℕ}
    (C : BoxChart u d) (j : X → G) (uniform : ∀ z, Fintype.card {x // j x=z}=qK K^m)
    (hn : A+B=n) (hg : 3*B+g=n) (hwide : n≤5*B) (hgap : 400≤g)
    (hr : r≤g/20+1) (ht : t=B+3*g/20) (htd : t≤d) (hdt : d≤2*t)
    (q : I→K[X]) (inj : Function.Injective q) (π h s : K[X]) (hs : s≠0)
    (hm : ∀ i, (q i).Monic) (db : ∀ i,(s*q i).natDegree<t)
    (dπ : π.natDegree≤r) (dh : h.natDegree≤A+B+1) (dq : ∀ i,(q i).natDegree≤B)
    (size : t*Fintype.card I≤qK K^t) (rows : ∀ x i,goodCore π h (q i) →
      s*q i*u x+axisD π (q i*h)≠0 ∧ (s*q i*u x+axisD π (q i*h)).natDegree<3*t) :
    labelError j (fun x i => paddedWitness t π h s (u x) (q i)) (primeDensity K t) /
      (primeDensity K t)^4 ≤
      192*(t:ℝ)^2*(qK K:ℝ)^(2*t)*Fintype.card G / ((qK K:ℝ)^d*Fintype.card I) := by
  classical
  have htpos : 0<t := by omega
  let good (i : I) := goodCore π h (q i)
  let V := {i : I // good i}
  let f := fun x i => paddedWitness t π h s (u x) (q i)
  let p := primeDensity K t
  have hN := Fintype.card_congr C.boxEquiv
  rw [card_degreeLTK] at hN
  have hi : (0:ℝ)<Fintype.card I := by exact_mod_cast Fintype.card_pos
  have htc : t*Fintype.card V ≤ qK K^t := (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)).trans size
  have hgL := Part45l.upper_witness_gram_energy hn hg hwide hgap hr ht (fun i : V => q i.1)
    (fun i j eq => Subtype.ext (inj eq)) π h s hs (fun i => hm i.1)
    (fun i => i.2.1) (fun i => i.2.2.1) (fun i => i.2.2.2)
    (fun i => db i.1) dπ dh (fun i => dq i.1) htc
  have op := chart_witness_energy C htpos (htpos.trans_le htd) hdt
    (fun i : V => s*q i.1) (fun i : V => axisD π (q i.1*h))
    (fun i => mul_ne_zero hs (hm i.1).ne_zero) (fun i => db i.1) (by positivity) hgL
  have padded : TransposeEnergyBound (fun x i => f x i - p) (4*(qK K:ℝ)^(2*t)/t) := by
    apply pad_transpose_bound good (fun x i => affineCount t (s*q i) (axisD π (q i*h)) (u x)) op
  obtain ⟨hp, hp1, hlow⟩ := density_bounds (K:=K) htpos
  have mass (i : I) : ∑ x, (f x i)^2 ≤ 2*Fintype.card X*p := by
    by_cases valid : goodCore π h (q i)
    · have cap (x : X) : affineCount t (s*q i) (axisD π (q i*h)) (u x) ≤ 2 := by
        rw [affineCount, Finset.sum_coe_sort (monicIrredFinsetK K t) (fun l =>
          if l∣s*q i*u x+axisD π (q i*h) then (1:ℝ) else 0), Finset.sum_boole]
        have rc := rows x i valid
        have td : (s*q i*u x+axisD π (q i*h)).natDegree/t≤2 := by
          rw [Nat.le_iff_lt_add_one,Nat.div_lt_iff_lt_mul htpos]; exact rc.2
        exact_mod_cast (card_irred_dvd_le rc.1 htpos).trans td
      have hnon (x : X) : 0≤affineCount t (s*q i) (axisD π (q i*h)) (u x) := by
        unfold affineCount; exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
      simp only [f,paddedWitness,valid,ite_true]
      calc
        _ ≤ ∑ x, 2*affineCount t (s*q i) (axisD π (q i*h)) (u x) :=
          sum_le_sum fun x _ => by simpa [sq] using mul_le_mul_of_nonneg_right (cap x) (hnon x)
        _ = _ := by rw [←Finset.mul_sum, chart_sum C htd (mul_ne_zero hs (hm i).ne_zero) (db i)]; ring
    · simp only [f,paddedWitness,valid,ite_false,sum_const,card_univ,nsmul_eq_mul]
      have pp := mul_le_mul_of_nonneg_right hp1 hp.le
      have hb : p^2 ≤ 2*p := by dsimp only [p]; nlinarith only [pp,hp]
      nlinarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (Fintype.card X) : (0:ℝ)≤_)]
  have err := label_error_bound j f uniform hp.le hp1 (by positivity) padded mass
  rw [hN,Nat.cast_pow] at err
  exact normalize_label (by exact_mod_cast htpos) (pow_pos (qK_cast_pos (K:=K)) _)
    (Nat.cast_nonneg _) hi (pow_pos (qK_cast_pos (K:=K)) _) hp hlow err

open Part45j Part45o

/-- Signed errors use the same density on every axis and slope pair. -/
noncomputable def pairError (t : ℕ) (π h s : K[X]) (q : I → K[X]) (a : K[X]) (i b : I) : ℝ :=
  paddedWitness t π h s (axisD π a) (q i) * paddedWitness t π h s (axisD π a) (q b)
    - (primeDensity K t)^2

structure ReplacementSchedule (A B n g r t d : ℕ) : Prop where
  total : A+B=n
  third : 3*B+g=n
  wide : n≤5*B
  gap : 400≤g
  radius : r≤g/20+1
  marker : t=B+3*g/20
  fits : t≤d
  sieve : d≤2*t
  axisFits : r≤d
  parity : A+r=2*d+1 ∨ A+r=2*d

structure ReplacementSlopes (B t : ℕ) (q : I → K[X]) (s : K[X]) : Prop where
  injective : Function.Injective q
  root_ne : s≠0
  monic : ∀ i,(q i).Monic
  positive : ∀ i,0<(q i).natDegree
  slopeDegree : ∀ i, (s*q i).natDegree ≤ B
  size : t*Fintype.card I≤qK K^t

private theorem scheduled_rows {A B n g r t d : ℕ} (S : ReplacementSchedule A B n g r t d)
    {π h s b U : K[X]} (dr : π.natDegree=r) (dh : h.natDegree≤A+B+1)
    (du : U.natDegree≤d) (db : b.natDegree≤B) (ds : (s*b).natDegree≤B)
    (bp : 0<b.natDegree) (good : goodCore π h b) :
    s*b*U+axisD π (b*h) ≠ 0 ∧ (s*b*U+axisD π (b*h)).natDegree < 3*t := by
  constructor
  · intro he
    obtain ⟨hsf,hπ,hh⟩ := good
    have H := Part45a.coprime_axis_numerator hsf hπ hh
    have dv : b ∣ axisD π (b*h) := by
      rw [←(add_eq_zero_iff_eq_polyK.mp he)]
      exact (dvd_mul_left b s).trans (dvd_mul_right _ _)
    exact bp.ne' (natDegree_eq_zero_of_isUnit (H.isUnit_of_dvd' dvd_rfl dv))
  · have hdeg := natDegree_derivative_le (π*(b*h))
    rw [show (π*(b*h)).derivative=(axisD π (b*h))^2 from derivative_eq_split1K_sq _,natDegree_pow] at hdeg
    have hd1 := natDegree_mul_le (p:=π) (q:=b*h)
    have hd2 := natDegree_mul_le (p:=b) (q:=h)
    have hleft := natDegree_mul_le (p:=s*b) (q:=U)
    apply (natDegree_add_le _ _).trans_lt
    obtain ⟨hn,hg,hwide,hgap,hr,ht,_,_,_,hp⟩ := S
    omega

private theorem avg_swap {T V : Type*} [Fintype T] [Fintype V] (a : T → V → ℝ) :
    wAvg (fun i => wAvg (a i)) = wAvg (fun v => wAvg (fun i => a i v)) := by
  unfold wAvg
  simp only [←Finset.sum_div,div_div]
  rw [Finset.sum_comm, mul_comm]

private theorem avg_add {T : Type*} [Fintype T] (f g : T → ℝ) :
    wAvg (fun x => f x+g x)=wAvg f + wAvg g := by simp [wAvg,Finset.sum_add_distrib,add_div]

private theorem avg_two {T : Type*} [Fintype T] (f : T → ℝ) :
    wAvg (fun x => 2*f x)=2*wAvg f := by simp only [wAvg,←Finset.mul_sum, mul_div_assoc]

/-- Matched two-axis fibres with a constant target p². Averaging 2uv ≤
u²+v² first keeps the whole external slope-pair denominator. -/
private theorem combine_labels {F : Type*} [Fintype F] (x y : F → X)
    (j l : X → G) (f h : X → I → ℝ) (p : ℝ)
    (matchMean : ∀ u v : X → ℝ, wAvg (fun a => u (x a)*v (y a)) =
      wAvg (fun g => fibreMean j u g*fibreMean l v g))
    {E : ℝ} (hl : labelError j f p≤E) (hr : labelError l h p≤E) :
    wAvg (fun i => wAvg (fun b => wAvg (fun a =>
      (f (x a) i*f (x a) b-p^2) * (h (y a) i*h (y a) b-p^2)))) ≤ E := by
  let U (g : G) (i b : I) := fibreMean j (fun z => f z i*f z b-p^2) g
  let V (g : G) (i b : I) := fibreMean l (fun z => h z i*h z b-p^2) g
  have hreplace (i b : I) := matchMean (fun z => f z i*f z b-p^2) (fun z => h z i*h z b-p^2)
  simp_rw [hreplace]
  change wAvg (fun i => wAvg (fun b => wAvg (fun g => U g i b*V g i b))) ≤ E
  have swap (i : I) := avg_swap (fun b g => U g i b*V g i b)
  simp_rw [swap]
  rw [avg_swap]
  have H := Part41a.mean_mono (fun g : G => Part41a.mean_mono (fun i : I => Part41a.mean_mono
    (fun b : I => show 2*(U g i b*V g i b)≤(U g i b)^2+(V g i b)^2 by nlinarith [sq_nonneg (U g i b - V g i b)])))
  simp_rw [avg_two, avg_add] at H
  change wAvg (fun g => wAvg (fun i => wAvg (fun b => (U g i b)^2)))≤E at hl
  change wAvg (fun g => wAvg (fun i => wAvg (fun b => (V g i b)^2)))≤E at hr
  linarith only [H,hl,hr]

/-- The relative mixed error budget; the odd branch has one fewer label
digit, but this common bound suffices for both branch parities. -/
noncomputable def mixedBudget (K : Type*) [Field K] [Fintype K] (t r d N : ℕ) : ℝ :=
  192*(t:ℝ)^2*(qK K:ℝ)^(2*t)*(qK K:ℝ)^r / ((qK K:ℝ)^d*N)

private theorem chart_label_budget [Nonempty I] {u : X → K[X]} {A B n g r t d m : ℕ}
    (C : BoxChart u d) (du : ∀ x,(u x).natDegree≤d)
    (j : X→G) (uniform : ∀ z, Fintype.card {x // j x=z}=qK K^m)
    (hlabels : Fintype.card G≤qK K^r)
    (S : ReplacementSchedule A B n g r t d)
    {q : I→K[X]} {π h s : K[X]} (H : ReplacementSlopes B t q s)
    (dπ : π.natDegree=r) (dh : h.natDegree≤A+B+1) :
    labelError j (fun x i => paddedWitness t π h s (u x) (q i)) (primeDensity K t) ≤
      mixedBudget K t r d (Fintype.card I)*(primeDensity K t)^4 := by
  have htpos : 0<t := by have := S.marker; have := S.gap; omega
  have bt : B<t := by have := S.marker; have := S.gap; omega
  have dq (i : I) : (q i).natDegree≤B := by
    have hs := H.slopeDegree i
    rw [natDegree_mul H.root_ne (H.monic i).ne_zero] at hs
    omega
  have he := scheduled_label_error C j uniform S.total S.third S.wide S.gap S.radius S.marker S.fits S.sieve
    q H.injective π h s H.root_ne H.monic (fun i => (H.slopeDegree i).trans_lt bt) dπ.le dh dq H.size
    (fun x i good => scheduled_rows S dπ dh (du x) (dq i) (H.slopeDegree i) (H.positive i) good)
  apply (div_le_iff₀ (pow_pos (density_bounds (K:=K) htpos).1 _)).mp
  apply he.trans
  unfold mixedBudget
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast hlabels

omit [CharP K 2] in
private theorem card_labels {e k r : ℕ} (he : e+k ≤ r) :
    Fintype.card (degreeLT K e × (Fin k → K)) ≤ qK K^r := by
  rw [Fintype.card_prod,card_degreeLTK,Fintype.card_fun,Fintype.card_fin]
  change qK K^e*qK K^k ≤ qK K^r
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by exact Fintype.card_pos) he

/-- Uniform pointwise bound on an individual padded arithmetic column. -/
theorem scheduled_axis_bounds {A B n g r t d : ℕ} (S : ReplacementSchedule A B n g r t d)
    {q : I→K[X]} {π h s : K[X]} (H : ReplacementSlopes B t q s)
    (hp : π∈monicIrredFinsetK K r) (dh : h.natDegree≤A+B+1) (a : MonicDegK K A) (i : I) :
    0 ≤ paddedWitness t π h s (axisD π a.1) (q i) ∧
      paddedWitness t π h s (axisD π a.1) (q i) ≤ 2 := by
  classical
  have ht : 0<t := by have := S.marker; have := S.gap; omega
  by_cases hgood : goodCore π h (q i)
  · simp only [paddedWitness,hgood,ite_true,affineCount]
    obtain ⟨hπ,_,dr⟩ := mem_monicIrredFinsetK_iff.mp hp
    have dq := H.slopeDegree i
    rw [natDegree_mul H.root_ne (H.monic i).ne_zero] at dq
    have du : (axisD π a.1).natDegree ≤ d := by
      have hp' := natDegree_derivative_le (π*a.1)
      rw [show (π*a.1).derivative=(axisD π a.1)^2 from derivative_eq_split1K_sq _, natDegree_pow,
        natDegree_mul hπ.ne_zero a.2.1.ne_zero, dr, a.2.2] at hp'
      rcases S.parity with h|h <;> omega
    have rc := scheduled_rows S dr dh du (by omega : (q i).natDegree≤B)
      (H.slopeDegree i) (H.positive i) hgood
    refine ⟨sum_nonneg fun _ _ => by split_ifs <;> norm_num, ?_⟩
    rw [Finset.sum_coe_sort (monicIrredFinsetK K t) (fun l =>
      if l∣s*q i*axisD π a.1+axisD π (q i*h) then (1:ℝ) else 0), Finset.sum_boole]
    have td : (s*q i*axisD π a.1+axisD π (q i*h)).natDegree/t≤2 := by
      rw [Nat.le_iff_lt_add_one,Nat.div_lt_iff_lt_mul ht]; exact rc.2
    exact_mod_cast (card_irred_dvd_le rc.1 ht).trans td
  · obtain ⟨hl, hu, _⟩ := density_bounds (K:=K) ht
    simpa only [paddedWitness,hgood,ite_false] using
      And.intro hl.le (hu.trans (by norm_num : (1:ℝ)≤2))

set_option maxHeartbeats 800000 in
/-- Distinct prime axes, with arbitrary fixed or moving shifts of degree at
most A+B+1. There is no covariance, operator, uniformity, or row nonvanishing
hypothesis; both affine geometries come from the actual polynomial map. -/
theorem scheduled_axis_mixed [Nonempty I] {A B n g r t d : ℕ}
    (S : ReplacementSchedule A B n g r t d)
    {q : I→K[X]} {π τ h s : K[X]} (H : ReplacementSlopes B t q s)
    (hp : π∈monicIrredFinsetK K r) (htau : τ∈monicIrredFinsetK K r)
    (hne : π≠τ) (dh : h.natDegree≤A+B+1) :
    wAvg (fun i => wAvg (fun b => wAvg (fun a : MonicDegK K A =>
      pairError t π h s q a.1 i b * pairError t τ h s q a.1 i b))) ≤
      mixedBudget K t r d (Fintype.card I)*(primeDensity K t)^4 := by
  classical
  obtain ⟨hπ, pπ,dπ⟩ := mem_monicIrredFinsetK_iff.mp hp
  obtain ⟨hτ, pτ,dτ⟩ := mem_monicIrredFinsetK_iff.mp htau
  have rpos : 0<r := dπ ▸ pπ.natDegree_pos
  let D := normalize (axisDet π τ)
  have hD : D.Monic := Polynomial.monic_normalize
    (axisDet_ne_zero_of_monic_irred_ne hπ pπ hτ pτ hne)
  have assoc : Associated D (axisDet π τ) := normalize_associated _
  have detlt : D.natDegree<r := by
    simpa only [D,natDegree_normalize] using Part41b.axisDet_natDegree_lt_common_degree rpos dπ dτ
  have cop := (frobenius_split_squarefree_iff_isCoprime_K (split0K π) (split1K π)).mp
    ((frobenius_split_exists_K π) ▸ pπ.squarefree)
  obtain ⟨v,w,bez⟩ := cop.symm
  rcases S.parity with hA|hA
  · let k := r-D.natDegree-1
    let m := d+1-r
    have hr : r=D.natDegree+k+1 := by dsimp [k]; omega
    have hd : d+1=m+r := by dsimp [m]; have := S.axisFits; omega
    obtain ⟨_,_,_,left,right⟩ := odd_axis_geometry pπ pτ hne hπ hτ dπ dτ hD assoc hr hd hA bez
    have labels := card_labels (K:=K) (e:=D.natDegree) (k:=k) (r:=r) (by omega)
    let j := axisLabel D (v*split1K τ+w*split0K τ) (axisE π τ) hD d k
    let l := axisLabel D 1 π hD d k
    have lE := chart_label_budget (m:=m) (monicBoxChart (K:=K) d) (fun x => x.2.2.le)
      j (fun z => by simpa only [j,qK,←Nat.card_eq_fintype_card] using left z) labels S H dπ dh
    have rE := chart_label_budget (m:=m) (monicBoxChart (K:=K) d) (fun x => x.2.2.le)
      l (fun z => by simpa only [l,qK,←Nat.card_eq_fintype_card] using right z) labels S H dτ dh
    exact combine_labels (monicAxis hπ dπ hA) (monicAxis hτ dτ hA) j l
      (fun x i => paddedWitness t π h s x.1 (q i)) (fun x i => paddedWitness t τ h s x.1 (q i))
      (primeDensity K t) (prime_axis_product_mean pπ pτ hne hπ hτ dπ dτ hD assoc hr hd hA bez) lE rE
  · let k := r-D.natDegree
    let m := d-r
    have hr : r=D.natDegree+k := by dsimp [k]; omega
    have hd : d=m+r := by dsimp [m]; have := S.axisFits; omega
    obtain ⟨_,_,_,left,right⟩ := even_axis_geometry pπ pτ hne hπ hτ dπ dτ hD assoc hr hd hA bez
    have labels := card_labels (K:=K) (e:=D.natDegree) (k:=k) (r:=r) (by omega)
    have du (x : degreeLT K d) : x.1.natDegree≤d := by
      by_cases hx : x.1=0
      · simp [hx]
      · exact (natDegree_lt_of_mem_degreeLTK x.2 hx).le
    let j := evenLabel hπ dπ hA D (v*split1K τ+w*split0K τ) (axisE π τ) hD k
    let l := evenLabel hτ dτ hA D 1 π hD k
    have lE := chart_label_budget (m:=m) (evenBoxChart (K:=K) d) du j
      (fun z => by simpa only [j,qK,←Nat.card_eq_fintype_card] using left z) labels S H dπ dh
    have rE := chart_label_budget (m:=m) (evenBoxChart (K:=K) d) du l
      (fun z => by simpa only [l,qK,←Nat.card_eq_fintype_card] using right z) labels S H dτ dh
    exact combine_labels (evenAxis hπ dπ hA) (evenAxis hτ dτ hA) j l
      (fun x i => paddedWitness t π h s x.1 (q i)) (fun x i => paddedWitness t τ h s x.1 (q i))
      (primeDensity K t) (even_axis_product_mean pπ pτ hne hπ hτ dπ dτ hD assoc hr hd hA bez) lE rE

end SuperPolyChar2.Part45s
