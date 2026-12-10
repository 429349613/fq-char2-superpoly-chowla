import SuperPolyChar2.Part42oPrimeSampling
import SuperPolyChar2.Part42r7NarrowNormalization

/-! # The long prime sample in the fixed-slope Gram estimate -/
namespace SuperPolyChar2.Part42o
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32d Part37k Part39a
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

private theorem avg_swap {X Y : Type*} [Fintype X] [Fintype Y] (g : X→Y→ℝ) :
    wAvg (fun x => wAvg (g x)) = wAvg (fun y => wAvg (fun x => g x y)) := by
  simp only [wAvg,←sum_div,div_div]
  rw [sum_comm,mul_comm (Fintype.card Y:ℝ)]

private theorem square_inner {X Y : Type*} [Fintype X] [Fintype Y] (g : X→Y→ℝ) :
    wAvg (fun x => (wAvg (g x))^2) =
      wAvg (fun i => wAvg (fun j => wAvg (fun x => g x i*g x j))) := by
  have he (x : X) : (wAvg (g x))^2=wAvg (fun i => wAvg (fun j => g x i*g x j)) := by
    simp only [wAvg,←sum_div,←sum_mul,←mul_sum,div_div,sq]
    rw [div_mul_div_comm]
  simp_rw [he]
  rw [avg_swap (fun x i => wAvg (fun j => g x i*g x j))]
  apply congrArg wAvg
  funext i
  exact avg_swap (fun x j => g x i*g x j)

private theorem square_subset {X : Type*} [Fintype X] [Nonempty X] (s : Finset X) (hs : s.Nonempty)
    (f : X→ℝ) :
    ((∑ x∈s,f x)/(s.card:ℝ))^2 ≤ ((Fintype.card X:ℝ)/s.card)*wAvg (fun x => f x^2) := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  have hu := Finset.sum_le_sum_of_subset_of_nonneg (s:=s) (t:=univ) (subset_univ s)
    (fun x _ _ => sq_nonneg (f x))
  have hx : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  have hS : 0 < (s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have he := h.trans (mul_le_mul_of_nonneg_left hu hS.le)
  rw [wAvg,div_pow,div_le_iff₀ (sq_pos_of_pos hS)]
  apply he.trans_eq
  field_simp

/-- The long sample is selected only after taking the second moment;
each short prime contributes its own diagonal term. -/
theorem subset_gram_sq {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (s : Finset X) (hs : s.Nonempty) (g : X→Y→ℝ) (hg : ∀ x y, |g x y|≤1)
    (bad : Y→Prop) {E : ℝ} (hE : 0≤E) (hpair : ∀ i j, i≠j → ¬bad i → ¬bad j →
      |wAvg (fun x => g x i*g x j)|≤E) :
    ((∑ x∈s,wAvg (g x))/(s.card:ℝ))^2 ≤
      ((Fintype.card X:ℝ)/s.card)*(1/(Fintype.card Y:ℝ)+E+
        2*((univ.filter bad).card:ℝ)/(Fintype.card Y:ℝ)) := by
  classical
  let I (i : Y) := if bad i then (1:ℝ) else 0
  have hx : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  have hy : 0 < (Fintype.card Y:ℝ) := by exact_mod_cast Fintype.card_pos
  have ub (i j : Y) : wAvg (fun x => g x i*g x j) ≤ 1 := by
    rw [wAvg,div_le_one hx]
    calc _ ≤ ∑ _x : X,(1:ℝ) := sum_le_sum (fun x _ =>
           (le_abs_self _).trans (by rw [abs_mul];exact (mul_le_mul (hg x i) (hg x j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))
         _ = _ := by simp
  have bound (i j : Y) : wAvg (fun x => g x i*g x j) ≤
      (if i=j then (1:ℝ) else 0)+E+I i+I j := by
    by_cases he : i=j
    · subst j;by_cases hi : bad i <;> simp [I,hi] <;> linarith only [ub i i,hE]
    · by_cases hi : bad i <;> by_cases hj : bad j <;> simp [he,I,hi,hj] <;>
        first | exact (le_abs_self _).trans (hpair i j he hi hj) | linarith only [ub i j,hE]
  have h := square_subset s hs (fun x => wAvg (g x))
  rw [square_inner] at h
  apply h.trans (mul_le_mul_of_nonneg_left _ (by positivity))
  apply (Part41a.mean_mono (fun i => Part41a.mean_mono (bound i))).trans_eq
  have count : ∑ i,I i=((univ.filter bad).card:ℝ) := by simp [I]
  unfold wAvg
  simp only [←sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    sum_ite_eq,mem_univ,ite_true,count]
  field_simp
  rw [←Finset.mul_sum,count]
  ring

noncomputable def primeRows (n : ℕ) : Finset (MonicDegK K n) :=
  univ.filter fun p => Irreducible p.1

theorem primeRows_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : K[X]→M) :
    (∑ x∈primeRows (K:=K) n, f x.1) = ∑ P∈monicIrredFinsetK K n, f P := by
  classical
  rw [primeRows,monicIrredFinsetK,Finset.sum_filter,Finset.sum_filter,Finset.sum_image]
  intro x _ y _ hv
  exact Subtype.ext hv

private theorem primeRows_card (n : ℕ) : (primeRows (K:=K) n).card=Iq K n := by
  simpa only [sum_const,nsmul_eq_mul,mul_one, Nat.cast_id, Iq] using
    primeRows_sum (K:=K) n (fun _ => (1:ℕ))

noncomputable def primeKernelMean (g : K[X]→K[X]→ℝ) (A B : ℕ) : ℝ :=
  (∑ P∈monicIrredFinsetK K A,∑ Q∈monicIrredFinsetK K B,g P Q)/((Iq K A:ℝ)*(Iq K B:ℝ))

/-- Finite prime-normalized estimate. The diagonal is exactly the reciprocal of
the number of short primes before restoring the long prime sample. -/
theorem primeKernelMean_sq_of_retained [CharP K 2] (F : K[X]→K[X]→ℝ) (hf : ∀x y, |F x y|≤1)
    (h : K[X]) {A B J : ℕ} (hA : 0<Iq K A) (hB : 0<Iq K B) {E : ℝ} (hE : 0≤E)
    (hpair : ∀ i j : MonicDegK K B, i≠j → ¬exceptSlope h J i.1 → ¬exceptSlope h J j.1 →
      |wAvg (fun a : MonicDegK K A => F a.1 i.1*F a.1 j.1)|≤E) :
    (primeKernelMean F A B)^2 ≤
      ((qK K:ℝ)^A/(Iq K A:ℝ)) *
      (1/(Iq K B:ℝ)+E+2*((univ.filter (fun b : MonicDegK K B => exceptSlope h J b.1)).card:ℝ)/(Iq K B:ℝ)) := by
  classical
  let X := MonicDegK K A
  let Y := ↥(monicIrredFinsetK K B)
  let _ : Nonempty X := ⟨⟨Polynomial.X^A,monic_X_pow _,natDegree_X_pow _⟩⟩
  let _ : Nonempty Y := Fintype.card_pos_iff.mp (by simpa only [Y,Fintype.card_coe,Iq] using hB)
  let s := primeRows (K:=K) A
  let lift (i : Y) : MonicDegK K B := ⟨i.1,(mem_monicIrredFinsetK.mp i.2).1,(mem_monicIrredFinsetK.mp i.2).2.1⟩
  let g (x : X) (i : Y) : ℝ := F x.1 i.1
  let bad (i : Y) := exceptSlope h J i.1
  have hs : s.Nonempty := card_pos.mp ((primeRows_card (K:=K) A).symm ▸ hA)
  have H := subset_gram_sq s hs g (fun x i => by dsimp [g];exact hf _ _)
    bad hE (fun i j hij hi hj => hpair (lift i) (lift j) (fun e => hij (Subtype.ext (congrArg (fun x : MonicDegK K B => x.1) e))) hi hj)
  have hcount : (univ.filter bad).card ≤ (univ.filter (fun b : MonicDegK K B => exceptSlope h J b.1)).card := by
    apply Finset.card_le_card_of_injOn lift
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · intro i _ j _ he
      exact Subtype.ext (congrArg (fun x : MonicDegK K B => x.1) he)
  have hnum := primeRows_sum A (fun P : K[X] => ∑ Q∈monicIrredFinsetK K B,F P Q)
  have hmean : (∑ x∈s,wAvg (g x))/(s.card:ℝ)=primeKernelMean F A B := by
    have hs' (v : MonicDegK K A) : (∑ i : Y, F v.1 i.1) = ∑ i∈monicIrredFinsetK K B,F v.1 i :=
      Finset.sum_coe_sort _ (fun i => F v.1 i)
    simp only [s,wAvg,g,hs',Y,Fintype.card_coe,←sum_div,primeRows_card,div_div]
    rw [hnum]
    unfold primeKernelMean Iq
    rw [mul_comm]
  rw [hmean] at H
  rw [show Fintype.card X=(qK K)^A from card_monicDegK (K:=K) A,Nat.cast_pow,
    show s.card=Iq K A from primeRows_card A,show Fintype.card Y=Iq K B from Fintype.card_coe _] at H
  exact H.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (by norm_num)) (by positivity)) _)
    (by positivity))

theorem primePairMean_sq_of_retained [CharP K 2] (f : K[X]→ℤ) (hf : ∀x, |f x|≤1)
    (h : K[X]) {A B J : ℕ} (hA : 0<Iq K A) (hB : 0<Iq K B) {E : ℝ} (hE : 0≤E)
    (hpair : ∀ i j : MonicDegK K B, i≠j → ¬exceptSlope h J i.1 → ¬exceptSlope h J j.1 →
      |wAvg (fun a : MonicDegK K A => (f (i.1*a.1+h):ℝ)*(f (j.1*a.1+h):ℝ))|≤E) :
    (primePairMean f h A B)^2 ≤
      ((qK K:ℝ)^A/(Iq K A:ℝ)) *
      (1/(Iq K B:ℝ)+E+2*((univ.filter (fun b : MonicDegK K B => exceptSlope h J b.1)).card:ℝ)/(Iq K B:ℝ)) :=
  primeKernelMean_sq_of_retained (fun a b => (f (b*a+h):ℝ)) (fun a b => by exact_mod_cast hf (b*a+h)) h hA hB hE hpair

private theorem inverse_mass [CharP K 2] {n : ℕ} (hn : 1≤n) :
    0<Iq K n ∧ (qK K:ℝ)^n/(Iq K n:ℝ) ≤ 2*n := by
  have hh := Iq_lower_bound (K:=K) hn
  have hp : 0<Iq K n := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero,mul_zero] at hh
    exact (Nat.pow_pos (show 0<qK K from qK_pos)).not_ge hh
  refine ⟨hp,(div_le_iff₀ (by exact_mod_cast hp : 0<(Iq K n:ℝ))).mpr ?_⟩
  simpa only [mul_assoc] using
    (show (qK K:ℝ)^n≤2*(n*(Iq K n:ℝ)) by exact_mod_cast hh)

/-- The squared diagonal costs at most 4AB/q^B. The two other terms
record the complete-slope Gram bound and the discarded slope mass. -/
theorem primeKernelMean_sq_finite [CharP K 2] (F : K[X]→K[X]→ℝ) (hf : ∀x y, |F x y|≤1)
    (h : K[X]) {A B J : ℕ} (hA : 1≤A) (hB : 1≤B) {E T : ℝ} (hE : 0≤E) (_hT : 0≤T)
    (hs : ((univ.filter (fun b : MonicDegK K B => exceptSlope h J b.1)).card:ℝ)/(qK K:ℝ)^B≤T)
    (hpair : ∀ i j : MonicDegK K B, i≠j → ¬exceptSlope h J i.1 → ¬exceptSlope h J j.1 →
     |wAvg (fun a : MonicDegK K A => F a.1 i.1*F a.1 j.1)|≤E) :
    (primeKernelMean F A B)^2 ≤
      4*(A:ℝ)*B/(qK K:ℝ)^B + 2*A*E+8*A*B*T := by
  obtain ⟨ha,da⟩ := inverse_mass (K:=K) hA
  obtain ⟨hb,db⟩ := inverse_mass (K:=K) hB
  let u := (qK K:ℝ)^B
  let nb : ℝ := ((univ.filter (fun b : MonicDegK K B => exceptSlope h J b.1)).card:ℝ)
  have hu : 0<u := pow_pos (qK_cast_pos (K:=K)) B
  have hp : 0<(Iq K B:ℝ) := by exact_mod_cast hb
  have h₁ : 1/(Iq K B:ℝ) ≤ 2*B/u := by
    apply (le_div_iff₀ hu).mpr
    simpa only [u,one_div,div_eq_mul_inv,one_mul,mul_comm] using db
  have h₂ : 2*nb/(Iq K B:ℝ) ≤ 4*B*T := by
    calc 2*nb/(Iq K B:ℝ) = 2*((u/(Iq K B:ℝ))*(nb/u)) := by field_simp
         _ ≤ 2*((2*B)*T) := by
           apply mul_le_mul_of_nonneg_left _ (by norm_num)
           exact mul_le_mul db hs (by dsimp [nb];positivity) (by positivity)
         _ = _ := by ring
  have H := primeKernelMean_sq_of_retained F hf h ha hb hE hpair
  apply H.trans ((mul_le_mul da (add_le_add (add_le_add h₁ le_rfl) h₂) (by positivity) (by positivity)).trans_eq ?_)
  dsimp only [u];ring

theorem primePairMean_sq_finite [CharP K 2] (f : K[X]→ℤ) (hf : ∀x, |f x|≤1)
    (h : K[X]) {A B J : ℕ} (hA : 1≤A) (hB : 1≤B) {E T : ℝ} (hE : 0≤E) (_hT : 0≤T)
    (hs : ((univ.filter (fun b : MonicDegK K B => exceptSlope h J b.1)).card:ℝ)/(qK K:ℝ)^B≤T)
    (hpair : ∀ i j : MonicDegK K B, i≠j → ¬exceptSlope h J i.1 → ¬exceptSlope h J j.1 →
     |wAvg (fun a : MonicDegK K A => (f (i.1*a.1+h):ℝ)*(f (j.1*a.1+h):ℝ))|≤E) :
    (primePairMean f h A B)^2 ≤
      4*(A:ℝ)*B/(qK K:ℝ)^B + 2*A*E+8*A*B*T :=
  primeKernelMean_sq_finite (fun a b => (f (b*a+h):ℝ)) (fun a b => by exact_mod_cast hf (b*a+h)) h hA hB hE _hT hs hpair

end SuperPolyChar2.Part42o
