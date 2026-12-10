import SuperPolyChar2.Part42oPrimeSampling
import SuperPolyChar2.Part41kExponentialAbsorption

/-! # A lower bound for arbitrary signs on the prime-normalized Liouville matrix -/
namespace SuperPolyChar2.Part42y
open Filter Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical

private def signed (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def expect : (n : ℕ) → ((Fin n → Bool) → ℝ) → ℝ
  | 0,F => F Fin.elim0
  | n+1,F => expect n (fun σ => (F (Fin.cons true σ)+F (Fin.cons false σ))/2)

private theorem expect_const (n : ℕ) (c : ℝ) : expect n (fun _ => c)=c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [expect,add_self_div_two] using ih

private theorem expect_add (n : ℕ) (f g : (Fin n→Bool)→ℝ) :
    expect n (fun s => f s+g s)=expect n f+expect n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [expect,←ih]
    congr 1;funext s;ring

private theorem expect_scale (n : ℕ) (c : ℝ) (f : (Fin n→Bool)→ℝ) :
    expect n (fun s => c*f s)=c*expect n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [expect,←ih]
    congr 1;funext s;ring

private theorem expect_mono {n : ℕ} {f g : (Fin n→Bool)→ℝ} (h : ∀ s,f s≤g s) :
    expect n f≤expect n g := by
  induction n with
  | zero => exact h _
  | succ n ih => exact ih (fun s => by linarith [h (Fin.cons true s),h (Fin.cons false s)])

private theorem reaches (n : ℕ) (f : (Fin n→Bool)→ℝ) : ∃ s,expect n f≤f s := by
  induction n with
  | zero => exact ⟨Fin.elim0,le_rfl⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := ih (fun σ => (f (Fin.cons true σ)+f (Fin.cons false σ))/2)
    change expect (n+1) f≤(f (Fin.cons true s)+f (Fin.cons false s))/2 at hs
    rcases le_total (f (Fin.cons true s)) (f (Fin.cons false s)) with h|h
    · exact ⟨Fin.cons false s,by linarith⟩
    · exact ⟨Fin.cons true s,by linarith⟩

private def rowSum {n : ℕ} (a : Fin n→ℝ) (s : Fin n→Bool) : ℝ := ∑ i,signed (s i)*a i

private theorem split_row {n : ℕ} (a : Fin (n+1)→ℝ) (b : Bool) (s : Fin n→Bool) :
    rowSum a (Fin.cons b s)=signed b*a 0+rowSum (fun i => a i.succ) s := by
  rw [rowSum,Fin.sum_univ_succ]
  simp [rowSum]

private theorem second_fourth (n : ℕ) (a : Fin n→ℝ) (ha : ∀ i,(a i)^2=1) :
    expect n (fun s => (rowSum a s)^2)=n ∧
    expect n (fun s => (rowSum a s)^4)=3*(n:ℝ)^2-2*n := by
  induction n with
  | zero => simp [rowSum,expect]
  | succ n ih =>
    let T (s : Fin n→Bool) := rowSum (fun i => a i.succ) s
    obtain ⟨h₂,h₄⟩ := ih (fun i => a i.succ) (fun i => ha i.succ)
    change expect n (fun s => (T s)^2)=n at h₂
    change expect n (fun s => (T s)^4)=3*(n:ℝ)^2-2*n at h₄
    have hs := ha 0
    have h₁ (s : Fin n→Bool) : ((a 0+T s)^2+(-a 0+T s)^2)/2=(T s)^2+1 := by nlinarith
    have h₃ (s : Fin n→Bool) : ((a 0+T s)^4+(-a 0+T s)^4)/2=(T s)^4+6*(T s)^2+1 := by
      calc _ = (T s)^4+6*(a 0)^2*(T s)^2+((a 0)^2)^2 := by ring
           _ = _ := by rw [hs];ring
    simp only [expect,split_row,signed,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul]
    change expect n (fun s => ((a 0+T s)^2+(-a 0+T s)^2)/2)=_ ∧
      expect n (fun s => ((a 0+T s)^4+(-a 0+T s)^4)/2)=_
    simp only [h₁,h₃,expect_add,expect_scale,expect_const,h₂,h₄,Nat.cast_add,Nat.cast_one]
    constructor
    · push_cast
    · ring

private theorem first_abs_moment {n : ℕ} (hn : 0<n) (a : Fin n→ℝ) (ha : ∀ i,(a i)^2=1) :
    Real.sqrt (n:ℝ)/8 ≤ expect n (fun s => |rowSum a s|) := by
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  let z := Real.sqrt (n:ℝ)
  have hz : 0<z := Real.sqrt_pos.mpr hN
  have hz2 : z^2=(n:ℝ) := Real.sq_sqrt hN.le
  have point (s : Fin n→Bool) : (rowSum a s)^2 ≤
      (2*z)*|rowSum a s|+(1/(4*(n:ℝ)))*(rowSum a s)^4 := by
    let v := |rowSum a s|
    have hv : 0≤v := abs_nonneg _
    have v₂ : v^2=(rowSum a s)^2 := sq_abs _
    rcases le_total v (2*z) with h|h
    · have H := mul_le_mul_of_nonneg_right h hv
      have ex : 0≤1/(4*(n:ℝ))*(rowSum a s)^4 := by positivity
      nlinarith only [H,v₂,ex]
    · have hs := pow_le_pow_left₀ (by positivity : 0≤2*z) h 2
      have he : 4*(n:ℝ) ≤ (rowSum a s)^2 := by nlinarith only [hs,hz2,v₂]
      have hmul := mul_le_mul_of_nonneg_right he (sq_nonneg (rowSum a s))
      have cmp : (rowSum a s)^2 ≤ (1/(4*(n:ℝ)))*(rowSum a s)^4 := by
        field_simp; nlinarith only [hmul]
      exact cmp.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) hv))
  obtain ⟨h₂,h₄⟩ := second_fourth n a ha
  have h := expect_mono point
  rw [expect_add,expect_scale,expect_scale,h₂,h₄] at h
  have hh : (1/(4*(n:ℝ)))*(3*(n:ℝ)^2-2*n)≤3*n/4 := by
    field_simp; linarith
  have hdiv : z*(z/8)≤z*expect n (fun s => |rowSum a s|) := by nlinarith [hz2]
  exact le_of_mul_le_mul_left hdiv hz

private theorem expect_sum {n : ℕ} {I : Type*} (X : Finset I) (f : I→(Fin n→Bool)→ℝ) :
    expect n (fun s => ∑ i∈X,f i s)=∑ i∈X,expect n (f i) := by
  classical
  induction X using Finset.induction_on with
  | empty => simp [expect_const]
  | insert i X hn ih => simp only [sum_insert hn,expect_add,ih]

/-- For any matrix of real signs there are real row and column signs whose
unaveraged matrix sum is at least one eighth of the row count times the
square root of the column count. -/
theorem sign_matrix_lower {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (M : I→J→ℝ) (hM : ∀ i j,(M i j)^2=1) :
    ∃ α : I→ℝ, ∃ β : J→ℝ, (∀ i, |α i|=1) ∧ (∀ j, |β j|=1) ∧
      (Fintype.card I:ℝ)*Real.sqrt (Fintype.card J:ℝ)/8 ≤ ∑ i,∑ j, α i*β j*M i j := by
  classical
  let n := Fintype.card J
  let e := Fintype.equivFin J
  let v (i : I) := fun s : Fin n→Bool => rowSum (fun j => M i (e.symm j)) s
  have hrow (i) : Real.sqrt (n:ℝ)/8≤expect n (fun s => |v i s|) :=
    first_abs_moment Fintype.card_pos _ (fun j => hM i (e.symm j))
  obtain ⟨s,hs⟩ := reaches n (fun s => ∑ i,|v i s|)
  rw [expect_sum] at hs
  have lo : (Fintype.card I:ℝ)*Real.sqrt (n:ℝ)/8≤∑ i,|v i s| := by
    have hsum := Finset.sum_le_sum (s:=univ) (fun i _ => hrow i)
    simp only [sum_const,card_univ,nsmul_eq_mul] at hsum
    rw [mul_div_assoc];exact hsum.trans hs
  let β (j:J) := signed (s (e j))
  let α (i:I) := if 0≤v i s then (1:ℝ) else -1
  have row (i) : ∑ j, α i*β j*M i j=|v i s| := by
    rw [show (∑ j,α i*β j*M i j)=α i*(∑ j,β j*M i j) by simp_rw [mul_assoc,Finset.mul_sum]]
    have he : (∑ j, β j*M i j)=v i s := by
      dsimp [v,rowSum,β];apply Fintype.sum_equiv e _ _;intro j;simp
    rw [he];dsimp [α];split_ifs with h
    · rw [one_mul,abs_of_nonneg h]
    · rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]
  refine ⟨α,β,fun i => ?_,fun j => ?_,?_⟩
  · dsimp [α];split <;> norm_num
  · dsimp [β,signed];split <;> norm_num
  · simpa only [row] using lo

abbrev Prime (K : Type*) [Field K] [Fintype K] (n : ℕ) := ↥(monicIrredFinsetK K n)

/-- The average uses the two prime counts in its denominator. -/
noncomputable def primeWeighted {K : Type*} [Field K] [Fintype K] {A B : ℕ}
    (f : K[X]→ℤ) (h : K[X]) (α : Prime K A→ℝ) (β : Prime K B→ℝ) : ℝ :=
  (∑ a,∑ b,α a*β b*(f (b.1*a.1+h):ℝ))/((Iq K A:ℝ)*(Iq K B:ℝ))

/-- Even for a fixed nonzero lower shift, arbitrary signs on prime pairs
can give an extra square-root-of-degree factor relative to the full
monic diagonal. Both leading-degree regimes keep all Liouville entries nonzero. -/
theorem prime_weighted_liouville_lower {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {A B : ℕ} (hA : 1≤A) (hB : 1≤B) (h : K[X]) (dh : h.natDegree≠A+B) :
    ∃ α : Prime K A→ℝ, ∃ β : Prime K B→ℝ, (∀ a,|α a|=1) ∧ (∀ b,|β b|=1) ∧
      Real.sqrt (B:ℝ)/(8*Real.sqrt ((qK K:ℝ)^B)) ≤ primeWeighted lambdaK h α β := by
  classical
  have pos (d : ℕ) (hd : 1≤d) : 0<Iq K d := by
    have H := Iq_lower_bound (K:=K) hd
    have q : 0<qK K := Fintype.card_pos
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero,mul_zero] at H
    exact (Nat.not_le_of_gt (pow_pos q d)) H
  let _ : Nonempty (Prime K B) := Fintype.card_pos_iff.mp (by simpa only [Prime,Fintype.card_coe,Iq] using pos B hB)
  let M (a : Prime K A) (b : Prime K B) : ℝ := lambdaK (b.1*a.1+h)
  have hM (a : Prime K A) (b : Prime K B) : (M a b)^2=1 := by
    have da := mem_monicIrredFinsetK_iff.mp a.2
    have db := mem_monicIrredFinsetK_iff.mp b.2
    have ne : b.1*a.1+h≠0 := by
      intro e
      have E := congrArg natDegree (eq_neg_of_add_eq_zero_left e)
      rw [natDegree_neg,natDegree_mul db.1.ne_zero da.1.ne_zero,db.2.2,da.2.2] at E
      exact dh (by omega)
    change ((lambdaK (b.1*a.1+h):ℤ):ℝ)^2=1
    simp only [lambdaK,ite_eq_right ne,Int.cast_pow,Int.cast_neg,Int.cast_one,←pow_mul]
    rw [Nat.mul_comm, pow_mul];norm_num
  obtain ⟨α,β,hα,hβ,H⟩ := sign_matrix_lower M hM
  refine ⟨α,β,hα,hβ,?_⟩
  rw [show Fintype.card (Prime K A)=Iq K A by simp only [Prime,Fintype.card_coe,Iq],
    show Fintype.card (Prime K B)=Iq K B by simp only [Prime,Fintype.card_coe,Iq]] at H
  have pA : 0<(Iq K A:ℝ) := by exact_mod_cast pos A hA
  have pB : 0<(Iq K B:ℝ) := by exact_mod_cast pos B hB
  have ps := Real.sqrt_pos.mpr pB
  have pc := Real.sq_sqrt pB.le
  have hl : 1/(8*Real.sqrt (Iq K B:ℝ)) ≤ primeWeighted lambdaK h α β := by
    unfold primeWeighted
    apply (le_div_iff₀ (mul_pos pA pB)).mpr
    calc 1/(8*Real.sqrt (Iq K B:ℝ))*((Iq K A:ℝ)*(Iq K B:ℝ)) =
        (Iq K A:ℝ)*Real.sqrt (Iq K B:ℝ)/8 := by field_simp; nlinarith only [pc]
      _ ≤ _ := H
  have hI : (B:ℝ)*Iq K B≤(qK K:ℝ)^B := by exact_mod_cast Iq_upper_bound (K:=K) hB
  have hq : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card K)
  have geom := Real.sqrt_le_sqrt hI
  rw [Real.sqrt_mul (Nat.cast_nonneg B)] at geom
  apply le_trans _ hl
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [geom])

/-- An explicit finite failure of the bare full-monic diagonal with arbitrary
prime weights. For a fixed positive rate and constant one can first take B
large and then take A arbitrarily large. The shift is the fixed polynomial 1. -/
theorem prime_weighted_liouville_bare_diagonal_fails (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {A B : ℕ} (hA : 1≤A) (hB : 1≤B) (C c : ℝ) (hC : 0≤C)
    (hbig : (16*C)^2 < (B:ℝ)) (hdecay : (B:ℝ)/2≤c*((A:ℝ)+B)) :
    ∃ α : Prime K A→ℝ, ∃ β : Prime K B→ℝ, (∀ a,|α a|=1) ∧ (∀ b,|β b|=1) ∧
      C*((qK K:ℝ)^(-(B:ℝ)/2)+(qK K:ℝ)^(-c*((A:ℝ)+B))) < primeWeighted lambdaK (1:K[X]) α β := by
  obtain ⟨α,β,hα,hβ,H⟩ := prime_weighted_liouville_lower hA hB (1:K[X]) (by rw [natDegree_one];omega)
  refine ⟨α,β,hα,hβ,lt_of_lt_of_le ?_ H⟩
  let q : ℝ := qK K
  have hq : 1<q := by dsimp [q,qK];exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  have ht : q^(-c*((A:ℝ)+B))≤q^(-(B:ℝ)/2) :=
    Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
  have hroot : 16*C<Real.sqrt (B:ℝ) :=
    (Real.lt_sqrt (mul_nonneg (by norm_num) hC)).mpr hbig
  have hc := mul_le_mul_of_nonneg_left (add_le_add_right ht (q^(-(B:ℝ)/2))) hC
  apply hc.trans_lt
  rw [←Part41k.inv_sqrt_nat_pow q (zero_lt_one.trans hq) B]
  have hs : 0<Real.sqrt (q^B) := Real.sqrt_pos.mpr (pow_pos (zero_lt_one.trans hq) _)
  change C*(1/Real.sqrt (q^B)+1/Real.sqrt (q^B)) < Real.sqrt (B:ℝ)/(8*Real.sqrt (q^B))
  field_simp
  linarith

/-- With A = B² the short degree grows to infinity at vanishing
proportion of the total degree. Every choice of uniform positive constants
fails eventually along this single family with fixed shift 1. -/
theorem prime_weighted_liouville_sublinear_fails (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (C c : ℝ) (hC : 0≤C) (hc : 0<c) :
    ∀ᶠ B : ℕ in atTop, ∃ α : Prime K (B^2)→ℝ, ∃ β : Prime K B→ℝ,
      (∀ a,|α a|=1) ∧ (∀ b,|β b|=1) ∧
        C*((qK K:ℝ)^(-(B:ℝ)/2)+(qK K:ℝ)^(-c*((B:ℝ)^2+B))) < primeWeighted lambdaK (1:K[X]) α β := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((16*C)^2)
  obtain ⟨L,hL⟩ := exists_nat_gt (1/(2*c))
  filter_upwards [eventually_ge_atTop (max 1 (max N L))] with B hB
  have hn : (N:ℝ)≤B := by exact_mod_cast (by omega : N≤B)
  have hl : (L:ℝ)≤B := by exact_mod_cast (by omega : L≤B)
  have h1 : 1≤B := by omega
  have he := (div_lt_iff₀ (by positivity : (0:ℝ)<2*c)).mp (hL.trans_le hl)
  have hrate : (B:ℝ)/2 ≤ c*((B:ℝ)^2+B) := by
    nlinarith only [mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg (α:=ℝ) B),
      mul_nonneg hc.le (Nat.cast_nonneg (α:=ℝ) B)]
  simpa only [Nat.cast_pow] using prime_weighted_liouville_bare_diagonal_fails K
    (A:=B^2) (one_le_pow₀ h1) h1 C c hC (hN.trans_le hn) (by simpa only [Nat.cast_pow] using hrate)

end SuperPolyChar2.Part42y
