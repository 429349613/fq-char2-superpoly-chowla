import SuperPolyChar2.Part51
import SuperPolyChar2.Part34a1SquareDivisorReduction

set_option autoImplicit false

namespace SuperPolyChar2.Part51LambdaTail
open Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27a3A Char2Chowla.Part27b1A
  Char2Chowla.Part27b2A SuperPolyChar2.Part32a SuperPolyChar2.Part51

variable {K : Type*} [Field K] [CharP K 2]

/-- Divisibility of the difference of two values forces one additional digit
of agreement once the input precision exceeds the valuation of the linear coefficient. -/
theorem hensel_agree_succ {d a j : ℕ} {Q A B P A₀ F₁ F₂ : K[X]}
    (c : Fin d → K[X]) (hP : Prime P) (hA : A = P ^ a * A₀)
    (hu : ¬ P ∣ A₀) (haj : a < j)
    (hinputs : P ^ j ∣ F₂ - F₁)
    (houtputs : P ^ (j + a + 1) ∣ linearized Q A B c F₂ - linearized Q A B c F₁) :
    P ^ (j + 1) ∣ F₂ - F₁ := by
  obtain ⟨H, hH⟩ := hinputs
  have hF : F₂ = F₁ + P ^ j * H := by rw [← hH]; ring
  have hlin := linearized_local_linearization Q A B (P ^ j) c F₁ H
  rw [← hF] at hlin
  have hpows : P ^ (j + a + 1) ∣ (P ^ j) ^ 2 := by
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)
  have hmul : P ^ (j + a + 1) ∣ A * (P ^ j * H) := by
    have hh := dvd_sub houtputs (hpows.trans hlin)
    convert hh using 1; ring
  rw [hA] at hmul
  have hterm : (P ^ a * A₀) * (P ^ j * H) = P ^ (j + a) * (A₀ * H) := by
    rw [pow_add]; ring
  rw [hterm, pow_succ] at hmul
  have hprime : P ∣ A₀ * H :=
    (mul_dvd_mul_iff_left (pow_ne_zero _ hP.ne_zero)).mp hmul
  have hd : P ∣ H := (hP.dvd_mul.mp hprime).resolve_left hu
  rw [hH, pow_succ]
  exact mul_dvd_mul_left _ hd

/-- In every fixed sufficiently precise initial class, roots modulo the target
power agree modulo that target power minus the derivative valuation. -/
theorem hensel_agree_target {d a j : ℕ} {Q A B P A₀ F₁ F₂ : K[X]}
    (c : Fin d → K[X]) (hP : Prime P) (hA : A = P ^ a * A₀)
    (hu : ¬ P ∣ A₀) (haj : a < j)
    (hinputs : P ^ (a + 1) ∣ F₂ - F₁)
    (houtputs : P ^ (j + a) ∣ linearized Q A B c F₂ - linearized Q A B c F₁) :
    P ^ j ∣ F₂ - F₁ := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj : a < j
    · exact hensel_agree_succ c hP hA hu hj
        (ih hj (by
          exact (pow_dvd_pow _ (by omega : j + a ≤ j.succ + a)).trans houtputs))
        (by simpa [Nat.succ_eq_add_one, Nat.add_right_comm] using houtputs)
    · have h : j + 1 = a + 1 := by omega
      simpa [h] using hinputs

/-- A square divisor already divides the actual odd Frobenius coordinate,
including in the zero-derivative case. -/
theorem dvd_odd_of_sq_dvd_value [Fintype K] {d : ℕ}
    {A B S F : K[X]} (c : Fin d → K[X])
    (h : S ^ 2 ∣ linearized 1 A B c F) :
    S ∣ split1K (A * F + B) := by
  have hs := ((square_divisor_split S _).mp h).2
  rw [odd_linearized] at hs
  exact hs


/-- For monic prime P and a target exponent above 2a, the root classes of a
linearized family inject into a pair of smaller polynomial boxes. -/
theorem hensel_root_class_card [Fintype K] {d a j : ℕ}
    {Q A B P A₀ : K[X]} (c : Fin d → K[X]) (hPm : P.Monic) (hP : Prime P)
    (hA : A = P ^ a * A₀) (hu : ¬ P ∣ A₀) (haj : a < j) :
    Nat.card {F : K[X] // F ∈ degreeLT K ((j + a) * P.natDegree) ∧
      P ^ (j + a) ∣ linearized Q A B c F} ≤ qK K ^ ((2 * a + 1) * P.natDegree) := by
  classical
  let : Fintype (degreeLT K ((a + 1) * P.natDegree)) := fintypeDegreeLTK K _
  let : Fintype (degreeLT K (a * P.natDegree)) := fintypeDegreeLTK K _
  have hM : (P ^ (a + 1)).Monic := hPm.pow _
  have hJ : (P ^ j).Monic := hPm.pow _
  let f : {F : K[X] // F ∈ degreeLT K ((j + a) * P.natDegree) ∧
        P ^ (j + a) ∣ linearized Q A B c F} →
      degreeLT K ((a + 1) * P.natDegree) × degreeLT K (a * P.natDegree) := fun F =>
    (⟨F.val %ₘ P ^ (a + 1), by
        rw [mem_degreeLT]
        simpa only [degree_eq_natDegree hM.ne_zero, natDegree_pow] using
          (degree_modByMonic_lt F.val hM)⟩,
      ⟨F.val /ₘ P ^ j, by
        rw [mem_degreeLT]
        have hf := mem_degreeLT.mp F.property.1
        by_cases hz : F.val /ₘ P ^ j = 0
        · rw [hz, degree_zero]
          exact WithBot.bot_lt_coe _
        have hF : F.val ≠ 0 := by
          intro h
          simp [h] at hz
        rw [← natDegree_lt_iff_degree_lt hz, natDegree_divByMonic _ hJ, natDegree_pow]
        have hlt := (natDegree_lt_iff_degree_lt hF).mpr hf
        have hlow : j * P.natDegree ≤ F.val.natDegree := by
          have hd := le_of_not_gt (mt (divByMonic_eq_zero_iff hJ).2 hz)
          simpa only [degree_eq_natDegree hJ.ne_zero, degree_eq_natDegree hF, natDegree_pow,
            Nat.cast_le] using hd
        have hlt' : F.val.natDegree < j * P.natDegree + a * P.natDegree := by
          simpa only [add_mul] using hlt
        omega⟩)
  have hf : Function.Injective f := by
    intro x y heq
    have hbase : x.val %ₘ P ^ (a+1) = y.val %ₘ P ^ (a+1) :=
      congrArg (fun z => z.1.val) heq
    have hdiv : x.val /ₘ P ^ j = y.val /ₘ P ^ j :=
      congrArg (fun z => z.2.val) heq
    have hd : P ^ (a + 1) ∣ y.val - x.val := by
      refine ⟨y.val /ₘ P ^ (a + 1) - x.val /ₘ P ^ (a + 1), ?_⟩
      have hx := modByMonic_add_div x.val (P ^ (a+1))
      have hy := modByMonic_add_div y.val (P ^ (a+1))
      calc
        y.val - x.val =
            (y.val %ₘ P ^ (a + 1) + P ^ (a + 1) * (y.val /ₘ P ^ (a + 1))) -
              (x.val %ₘ P ^ (a + 1) + P ^ (a + 1) * (x.val /ₘ P ^ (a + 1))) :=
          congrArg₂ (· - ·) hy.symm hx.symm
        _ = _ := by rw [hbase]; ring
    have hagree := hensel_agree_target c hP hA hu haj hd (dvd_sub y.property.2 x.property.2)
    have hrem := modByMonic_eq_of_dvd_sub hJ hagree
    apply Subtype.ext
    exact (modByMonic_add_div x.val (P ^ j)).symm.trans
      ((congrArg₂ (fun r q => r + P ^ j * q) hrem.symm hdiv).trans
        (modByMonic_add_div y.val (P ^ j)))
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, card_degreeLTK, card_degreeLTK, ← pow_add]
  exact le_of_eq (congrArg (fun h : ℕ => qK K ^ h) (by ring))


omit [CharP K 2] in
/-- A common factor of M and B can be removed before counting square
divisibility in a Type I progression. Its effect on the leading coefficients
is itself an exact square times the new common leading factor. -/
theorem typeI_remove_fixed_factor {d : ℕ} (Q A J M₀ B₀ : K[X])
    (c : Fin d → K[X]) :
    ∃ c' : Fin d → K[X], (∀ j, M₀ ∣ c' j) ∧ ∀ H : K[X],
      linearized Q A (J * B₀) c (J * M₀ * H) =
        J * linearized (Q * J) (A * M₀) B₀ c' H := by
  classical
  have hd (j : Fin d) : J * M₀ ∣ c j * frobIter (j : ℕ) (J * M₀) := by
    apply dvd_mul_of_dvd_right
    simpa only [mul_one] using modulus_dvd_frobIter (j : ℕ) (J * M₀) 1
  choose g hg using hd
  let c' : Fin d → K[X] := fun j => M₀ * g j
  refine ⟨c', fun j => dvd_mul_right _ _, fun H => ?_⟩
  have hc (j : Fin d) : c j * frobIter (j : ℕ) (J * M₀) = J * c' j := by
    rw [hg j]
    exact mul_assoc _ _ _
  rw [typeI_substitution]
  unfold linearized
  have hs : (∑ j, (c j * frobIter (j : ℕ) (J * M₀) * frobIter (j : ℕ) H) ^ 2) =
      J ^ 2 * ∑ j, (c' j * frobIter (j : ℕ) H) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hc j]
    ring
  rw [hs]
  ring

omit [CharP K 2] in
/-- A prime still dividing the progression coefficient after removal of
the fixed factor cannot divide any value: only the coprime constant
survives in its residue field. -/
theorem typeI_removed_factor_residue {d : ℕ} (Q A J M₀ B₀ P H : K[X])
    (c : Fin d → K[X]) (hc : ∀ j, M₀ ∣ c j)
    (hcop : IsCoprime M₀ B₀) (hP : Prime P)
    (hM : P ∣ M₀) : ¬ P ∣ linearized (Q * J) (A * M₀) B₀ c H := by
  intro h
  have hcoef : P ∣ A * M₀ := dvd_mul_of_dvd_right hM A
  have hsum : P ∣ Q * J * ∑ j : Fin d, (c j * frobIter (j : ℕ) H)^2 := by
    apply dvd_mul_of_dvd_right
    apply Finset.dvd_sum
    intro j _
    exact (dvd_mul_of_dvd_left (hM.trans (hc j)) _).trans
      (by rw [pow_two]; exact dvd_mul_right _ _)
  unfold linearized at h
  have hB : P ∣ B₀ := by
    have hz := dvd_sub h (dvd_add hsum (dvd_mul_of_dvd_left hcoef H))
    convert hz using 1; ring
  exact hP.not_isUnit (hcop.isUnit_of_dvd' hM hB)


/-- An explicit value polynomial on a residue field; degree rather than a
separability hypothesis bounds the number of its distinct roots. -/
noncomputable def residueValuePolynomial (P : K[X]) {d : ℕ} (Q A B : K[X])
    (c : Fin d → K[X]) : (AdjoinRoot P)[X] :=
  (∑ j : Fin d, C (AdjoinRoot.mk P Q * (AdjoinRoot.mk P (c j)) ^ 2) *
    X ^ (2 ^ ((j : ℕ) + 1))) + C (AdjoinRoot.mk P A) * X + C (AdjoinRoot.mk P B)

omit [CharP K 2] in
theorem residueValuePolynomial_eval (P : K[X]) {d : ℕ} (Q A B : K[X])
    (c : Fin d → K[X]) (F : K[X]) :
    (residueValuePolynomial P Q A B c).eval (AdjoinRoot.mk P F) =
      AdjoinRoot.mk P (linearized Q A B c F) := by
  classical
  change (evalRingHom (AdjoinRoot.mk P F)) (residueValuePolynomial P Q A B c) = _
  simp only [residueValuePolynomial, linearized_eq_powers,
    map_add, map_mul, map_sum, map_pow, Finset.mul_sum]
  simp only [show ∀ x a : AdjoinRoot P, evalRingHom x (C a) = a from fun x a => eval_C,
    show ∀ x : AdjoinRoot P, evalRingHom x X = x from fun x => eval_X]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [CharP K 2] in
theorem residueValuePolynomial_ne_zero (P : K[X]) {d : ℕ} (Q A B : K[X])
    (c : Fin d → K[X]) (hA : ¬ P ∣ A) : residueValuePolynomial P Q A B c ≠ 0 := by
  classical
  have hz (j : Fin d) : (1 : ℕ) ≠ 2 ^ ((j : ℕ) + 1) := by
    rw [pow_succ]
    have hp : 0 < (2 : ℕ) ^ (j : ℕ) := pow_pos (by decide) _
    omega
  have hcoeff : (residueValuePolynomial P Q A B c).coeff 1 = AdjoinRoot.mk P A := by
    simp only [residueValuePolynomial, coeff_add, finsetSum_coeff, coeff_C_mul_X_pow,
      hz, ite_false, Finset.sum_const_zero, coeff_C_mul_X, ite_true, coeff_C, Nat.one_ne_zero,
      add_zero, zero_add]
  intro h
  apply hA
  apply AdjoinRoot.mk_eq_zero.mp
  rw [← hcoeff, h, coeff_zero]

omit [CharP K 2] in
theorem residueValuePolynomial_degree_le (P : K[X]) {d : ℕ} (Q A B : K[X])
    (c : Fin d → K[X]) :
    (residueValuePolynomial P Q A B c).natDegree ≤ 2 ^ d := by
  classical
  unfold residueValuePolynomial
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · apply natDegree_sum_le_of_forall_le
      intro j _
      calc
        _ ≤ (X ^ (2 ^ ((j : ℕ) + 1)) : (AdjoinRoot P)[X]).natDegree := natDegree_C_mul_le _ _
        _ ≤ 2 ^ d := by
          calc
            _ ≤ 2 ^ ((j : ℕ) + 1) * (X : (AdjoinRoot P)[X]).natDegree := natDegree_pow_le
            _ ≤ 2 ^ ((j : ℕ) + 1) := by
              simpa only [mul_one] using Nat.mul_le_mul_left _ (natDegree_X_le (R := AdjoinRoot P))
            _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by have := j.isLt; omega)
    · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (Nat.one_le_pow _ _ (by decide)))
  · simp


omit [CharP K 2] in
/-- A uniform exponential envelope for the number of prime-divisor
choices. The constant absorbs the finitely many low-degree primes. -/
theorem factor_weight_le_exp [Fintype K] {C r : ℝ}
    (hC : 1 ≤ C) (hr : 1 < r) :
    ∃ B : ℝ, ∀ S : K[X], S.Monic →
      C ^ (irredSuppK S).card ≤ B * r ^ S.natDegree := by
  classical
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt C hr
  let : Fintype (degreeLT K L) := fintypeDegreeLTK K L
  refine ⟨C ^ (qK K ^ L), ?_⟩
  intro S hS
  let U := irredSuppK S
  let V := U.filter (fun p => p.natDegree < L)
  have hV : V.card ≤ qK K ^ L := by
    let f : {p // p ∈ V} → degreeLT K L := fun p =>
      ⟨p.val, mem_degreeLT.mpr
        ((lt_of_le_of_lt Polynomial.degree_le_natDegree
          (by exact_mod_cast (Finset.mem_filter.mp p.property).2)))⟩
    simpa [Nat.card_eq_fintype_card, card_degreeLTK] using
      (Nat.card_le_card_of_injective f (by
        intro x y h
        exact Subtype.ext (congrArg (fun x : degreeLT K L => x.val) h)))
  have hdeg : ∑ p ∈ U, p.natDegree ≤ S.natDegree := by
    have hde : S.natDegree = ∑ p ∈ U, multK S p * p.natDegree := by
      change S.natDegree = ∑ p ∈ irredSuppK S, multK S p * p.natDegree
      conv_lhs => rw [monic_eq_prod_irredSuppK hS]
      rw [natDegree_prod_of_monic _ _ (fun _ hp => (monic_of_mem_irredSuppK hp).pow _)]
      exact Finset.sum_congr rfl (fun p hp => (monic_of_mem_irredSuppK hp).natDegree_pow _)
    rw [hde]
    apply Finset.sum_le_sum
    intro p hp
    have hm : 0 < multK S p :=
      (dvd_iff_multK_pos (monic_of_mem_irredSuppK hp) (prime_of_mem_irredSuppK hp)
        hS.ne_zero).mp ((mem_irredSuppK_iff hS.ne_zero).mp hp).2.2
    simpa only [one_mul] using Nat.mul_le_mul_right p.natDegree (show 1 ≤ multK S p from hm)
  have hp : ∏ _p ∈ U, C ≤ ∏ p ∈ U, (if p.natDegree < L then C else 1) * r ^ p.natDegree := by
    refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one.trans hC) ?_
    intro p _
    by_cases h : p.natDegree < L
    · rw [ite_eq_left h]
      exact le_mul_of_one_le_right (zero_le_one.trans hC) (one_le_pow₀ hr.le)
    · rw [ite_eq_right h, one_mul]
      exact hL.le.trans (pow_le_pow_right₀ hr.le (Nat.le_of_not_gt h))
  rw [Finset.prod_const, Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
    Finset.prod_pow_eq_pow_sum] at hp
  exact hp.trans (mul_le_mul
    (pow_le_pow_right₀ hC hV) (pow_le_pow_right₀ hr.le hdeg)
    (by positivity) (by positivity))


/-- At every prime not dividing A, the derivative is a unit, so passing to
higher powers never increases the number of distinct root classes. There
are at most 2^d original roots in the residue field. -/
theorem hensel_good_root_class_card {d k : ℕ} {P Q A B : K[X]}
    (c : Fin d → K[X]) (hPm : P.Monic) (hP : Prime P) (hA : ¬ P ∣ A)
    (hk : 0 < k) :
    Nat.card {F : K[X] // F ∈ degreeLT K (k * P.natDegree) ∧
      P ^ k ∣ linearized Q A B c F} ≤ 2 ^ d := by
  classical
  let : Fact (Irreducible P) := ⟨hP.irreducible⟩
  let g := residueValuePolynomial P Q A B c
  have hg : g ≠ 0 := residueValuePolynomial_ne_zero P Q A B c hA
  let f : {F : K[X] // F ∈ degreeLT K (k * P.natDegree) ∧
        P ^ k ∣ linearized Q A B c F} → {x // x ∈ g.roots.toFinset} := fun F =>
    ⟨AdjoinRoot.mk P F.val, by
      rw [Multiset.mem_toFinset, mem_roots hg]
      unfold IsRoot
      rw [residueValuePolynomial_eval]
      exact AdjoinRoot.mk_eq_zero.mpr ((dvd_pow_self _ (Nat.ne_of_gt hk)).trans F.property.2)⟩
  have hf : Function.Injective f := by
    intro x y heq
    have hbase : AdjoinRoot.mk P y.val = AdjoinRoot.mk P x.val :=
      (congrArg (fun x : {x // x ∈ g.roots.toFinset} => x.val) heq).symm
    have hsame : P ^ k ∣ y.val - x.val := by
      apply hensel_agree_target (a := 0) c hP (by simp : A = P ^ 0 * A) hA hk
      · simpa only [zero_add, pow_one] using AdjoinRoot.mk_eq_mk.mp hbase
      · simpa only [add_zero] using dvd_sub y.property.2 x.property.2
    have hM := hPm.pow k
    have hr := modByMonic_eq_of_dvd_sub hM hsame
    have hmod (F : {F : K[X] // F ∈ degreeLT K (k * P.natDegree) ∧
        P ^ k ∣ linearized Q A B c F}) : F.val %ₘ P ^ k = F.val := by
      apply (modByMonic_eq_self_iff hM).2
      simpa only [degree_eq_natDegree hM.ne_zero, natDegree_pow] using mem_degreeLT.mp F.property.1
    exact Subtype.ext (by simpa only [hmod x, hmod y] using hr.symm)
  have hc : g.roots.card ≤ g.natDegree := by
    have h := card_roots hg
    rw [degree_eq_natDegree hg] at h
    exact_mod_cast h
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact g.roots.toFinset_card_le.trans (hc.trans (residueValuePolynomial_degree_le P Q A B c))


/-- The near-maximal square-divisor strip only extends by the degree of
the affine term. The degenerate (D=0) fibre is separated explicitly. -/
theorem square_divisor_degree_strip [Fintype K] {d : ℕ}
    {A B S F : K[X]} (c : Fin d → K[X])
    (hD : split1K (A * F + B) ≠ 0)
    (h : S ^ 2 ∣ linearized 1 A B c F) :
    2 * S.natDegree + 1 ≤ max (A.natDegree + F.natDegree) B.natDegree := by
  have hSD := dvd_odd_of_sq_dvd_value c h
  have hdeg := natDegree_le_of_dvd hSD hD
  have hodd : 2 * (split1K (A * F + B)).natDegree + 1 ≤ (A * F + B).natDegree := by
    by_contra! h'
    have hz := coeff_eq_zero_of_natDegree_lt h'
    have hh : (split1K (A * F + B)).coeff (split1K (A * F + B)).natDegree ≠ 0 := by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hD
    rw [coeff_split1K, hz, map_zero] at hh
    exact hh rfl
  refine (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hdeg) 1).trans (hodd.trans ?_)
  exact (natDegree_add_le _ _).trans (max_le_max_right _ natDegree_mul_le)


/-- A root-class bound turns into a bound for monic inputs, including
moduli of degree beyond the input box, where each class has at most one
representative. -/
theorem monic_value_dvd_card_le [Fintype K] {d n : ℕ}
    (Q A B M : K[X]) (c : Fin d → K[X]) (hM : M.Monic) :
    Nat.card {F : MonicDegK K n // M ∣ linearized Q A B c F.val} ≤
      Nat.card {r : K[X] // r ∈ degreeLT K M.natDegree ∧ M ∣ linearized Q A B c r} *
        qK K ^ (n - M.natDegree) := by
  classical
  let : Fintype (MonicDegK K n) := fintypeMonicDegK K n
  let : Fintype (degreeLT K M.natDegree) := fintypeDegreeLTK K _
  let U := (Finset.univ : Finset (MonicDegK K n)).filter (fun x => M ∣ linearized Q A B c x.val)
  let T := (Finset.univ : Finset (degreeLT K M.natDegree)).filter
    (fun r => M ∣ linearized Q A B c r.val)
  let f (x : MonicDegK K n) : degreeLT K M.natDegree :=
    ⟨x.val %ₘ M, modByMonic_mem_degreeLTK hM _⟩
  have hm : Set.MapsTo f (↑U : Set (MonicDegK K n)) ↑T := by
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    have hlin := linearized_residue_invariant Q A B M c (x.val %ₘ M) (x.val /ₘ M)
    rw [modByMonic_add_div] at hlin
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa only [sub_sub_cancel] using dvd_sub h hlin⟩
  have hF (r : degreeLT K M.natDegree) :
      ((Finset.univ : Finset (MonicDegK K n)).filter fun x => f x = r).card ≤
        qK K ^ (n - M.natDegree) := by
    by_cases hn : M.natDegree ≤ n
    · have hfilters :
          ((Finset.univ : Finset (MonicDegK K n)).filter fun x => f x = r) =
          ((Finset.univ : Finset (MonicDegK K n)).filter fun x => x.val %ₘ M = r.val) := by
        ext x
        simp only [Finset.mem_filter, f, Subtype.ext_iff]
      rw [hfilters, card_monicDegK_modByMonic_eq hM hn]
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hn), pow_zero]
      apply Finset.card_le_one.mpr
      intro x hx y hy
      have hres (w : MonicDegK K n) : w.val %ₘ M = w.val := by
        apply (modByMonic_eq_self_iff hM).mpr
        rw [degree_eq_natDegree w.property.1.ne_zero, degree_eq_natDegree hM.ne_zero,
          w.property.2, Nat.cast_lt]
        exact Nat.lt_of_not_ge hn
      have hval (w : MonicDegK K n)
          (hw : w ∈ (Finset.univ : Finset (MonicDegK K n)).filter (fun x => f x = r)) :
          w.val = r.val := by
        simpa only [f, hres w] using congrArg (fun w : degreeLT K M.natDegree => w.val)
          (Finset.mem_filter.mp hw).2
      exact Subtype.ext ((hval x hx).trans (hval y hy).symm)
  have hc : U.card ≤ T.card * qK K ^ (n - M.natDegree) := by
    rw [Finset.card_eq_sum_card_fiberwise hm]
    calc
      _ ≤ ∑ r ∈ T, qK K ^ (n - M.natDegree) :=
        Finset.sum_le_sum fun r _ =>
          (Finset.card_le_card (fun x hx =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)).trans (hF r)
      _ = _ := by simp
  have hU : Nat.card {F : MonicDegK K n // M ∣ linearized Q A B c F.val} = U.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let e : {r : K[X] // r ∈ degreeLT K M.natDegree ∧ M ∣ linearized Q A B c r} ≃
      {r : degreeLT K M.natDegree // M ∣ linearized Q A B c r.val} :=
    ⟨fun r => ⟨⟨r.val, r.property.1⟩, r.property.2⟩,
      fun r => ⟨r.val.val, r.val.property, r.property⟩, fun _ => rfl, fun _ => rfl⟩
  rw [hU, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact hc


/-- Uniform good-prime power count in the actual monic input layer, with
`q ^ (n - k deg P) = 1` for a modulus wider than the layer. -/
theorem monic_good_prime_power_eff [Fintype K] {d n k : ℕ} {P Q A B : K[X]}
    (c : Fin d → K[X]) (hPm : P.Monic) (hP : Prime P) (hA : ¬ P ∣ A) (hk : 0 < k) :
    Nat.card {F : MonicDegK K n // P ^ k ∣ linearized Q A B c F.val} ≤
      2 ^ d * qK K ^ (n - k * P.natDegree) := by
  have h := monic_value_dvd_card_le (n := n) Q A B (P ^ k) c (hPm.pow _)
  rw [natDegree_pow] at h
  exact h.trans (Nat.mul_le_mul_right _ (hensel_good_root_class_card c hPm hP hA hk))

/-- The stable bad-prime bound applies just as well in a monic layer. -/
theorem monic_bad_prime_power_eff [Fintype K] {d n a j : ℕ}
    {P Q A B A₀ : K[X]} (c : Fin d → K[X]) (hPm : P.Monic) (hP : Prime P)
    (hA : A = P ^ a * A₀) (hu : ¬ P ∣ A₀) (haj : a < j) :
    Nat.card {F : MonicDegK K n // P ^ (j+a) ∣ linearized Q A B c F.val} ≤
      qK K ^ ((2*a+1)*P.natDegree) * qK K ^ (n - (j+a)*P.natDegree) := by
  have h := monic_value_dvd_card_le (n := n) Q A B (P ^ (j+a)) c (hPm.pow _)
  rw [natDegree_pow] at h
  exact h.trans (Nat.mul_le_mul_right _ (hensel_root_class_card c hPm hP hA hu haj))

/-- Root classes with the canonical choice of a remainder. -/
abbrev ValueRootBox {d : ℕ} (Q A B : K[X]) (c : Fin d → K[X]) (M : K[X]) :=
  {r : K[X] // r ∈ degreeLT K M.natDegree ∧ M ∣ linearized Q A B c r}

omit [CharP K 2] in
private theorem valueRootBoxFinite [Fintype K] {d : ℕ}
    (Q A B : K[X]) (c : Fin d → K[X]) (M : K[X]) :
    Finite (ValueRootBox Q A B c M) := by
  let : Fintype (degreeLT K M.natDegree) := fintypeDegreeLTK K _
  exact Finite.of_injective
    (fun x : ValueRootBox Q A B c M => (⟨x.val, x.property.1⟩ : degreeLT K M.natDegree))
    (fun _ _ h => Subtype.ext (congrArg (fun x : degreeLT K M.natDegree => x.val) h))

private theorem div_value_mod {d : ℕ} (Q A B M F : K[X]) (c : Fin d → K[X])
    (h : M ∣ linearized Q A B c F) :
    M ∣ linearized Q A B c (F %ₘ M) := by
  have hl := linearized_residue_invariant Q A B M c (F %ₘ M) (F /ₘ M)
  rw [modByMonic_add_div] at hl
  simpa only [sub_sub_cancel] using dvd_sub h hl

/-- A root modulo a coprime product is determined by its two root
classes. This inequality is sufficient for the square-divisor tail. -/
theorem valueRootBox_coprime_mul_le [Fintype K] {d : ℕ}
    (Q A B M N : K[X]) (c : Fin d → K[X]) (hM : M.Monic) (hN : N.Monic)
    (hcop : IsCoprime M N) :
    Nat.card (ValueRootBox Q A B c (M*N)) ≤
      Nat.card (ValueRootBox Q A B c M) * Nat.card (ValueRootBox Q A B c N) := by
  let : Finite (ValueRootBox Q A B c M) := valueRootBoxFinite Q A B c M
  let : Finite (ValueRootBox Q A B c N) := valueRootBoxFinite Q A B c N
  let f : ValueRootBox Q A B c (M*N) → ValueRootBox Q A B c M × ValueRootBox Q A B c N :=
    fun x => ⟨⟨x.val %ₘ M, modByMonic_mem_degreeLTK hM _,
      div_value_mod Q A B M x.val c ((dvd_mul_right M N).trans x.property.2)⟩,
      ⟨x.val %ₘ N, modByMonic_mem_degreeLTK hN _,
      div_value_mod Q A B N x.val c ((dvd_mul_left N M).trans x.property.2)⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    have hrM : x.val %ₘ M = y.val %ₘ M := congrArg (fun z => z.1.val) h
    have hrN : x.val %ₘ N = y.val %ₘ N := congrArg (fun z => z.2.val) h
    have hd (T : K[X]) (ht : x.val %ₘ T = y.val %ₘ T) : T ∣ x.val - y.val := by
      have h₁ := dvd_sub (dvd_sub_modByMonic_K x.val T) (dvd_sub_modByMonic_K y.val T)
      rw [ht] at h₁
      convert h₁ using 1; ring
    have hh := modByMonic_eq_of_dvd_sub (hM.mul hN) (hcop.mul_dvd (hd M hrM) (hd N hrN))
    exact Subtype.ext (by simpa only [modByMonic_eq_self_of_mem_degreeLTK (hM.mul hN) x.property.1,
      modByMonic_eq_self_of_mem_degreeLTK (hM.mul hN) y.property.1] using hh)
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective f hf


/-- Multiplicative upper bound for the number of root classes in any
finite product of pairwise coprime monic moduli. -/
theorem valueRootBox_coprime_prod_le [Fintype K] {ι : Type*} {d : ℕ}
    (Q A B : K[X]) (c : Fin d → K[X]) (s : Finset ι) (M : ι → K[X])
    (hm : ∀ i ∈ s, (M i).Monic)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (M i) (M j)) :
    Nat.card (ValueRootBox Q A B c (∏ i ∈ s, M i)) ≤
      ∏ i ∈ s, Nat.card (ValueRootBox Q A B c (M i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      let : Fintype (degreeLT K 0) := fintypeDegreeLTK K 0
      let f (x : ValueRootBox Q A B c 1) : degreeLT K 0 :=
        ⟨x.val, by simpa only [natDegree_one] using x.property.1⟩
      have hi : Function.Injective f := fun x y h => Subtype.ext
        (congrArg (fun z : degreeLT K 0 => z.val) h)
      simpa only [Nat.card_eq_fintype_card, card_degreeLTK, pow_zero] using
        (Nat.card_le_card_of_injective f hi)
  | insert i s his ih =>
      have Hm : ∀ j ∈ s, (M j).Monic :=
        fun j hj => hm j (Finset.mem_insert_of_mem hj)
      have Hc : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → IsCoprime (M j) (M k) :=
        fun j hj k hk h => hc j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) h
      have Hp : IsCoprime (M i) (∏ j ∈ s, M j) :=
        IsCoprime.prod_right (fun j hj => hc i (Finset.mem_insert_self _ _)
          j (Finset.mem_insert_of_mem hj) (fun h => his (h ▸ hj)))
      rw [Finset.prod_insert his, Finset.prod_insert his]
      apply (valueRootBox_coprime_mul_le Q A B _ _ c
        (hm _ (Finset.mem_insert_self _ _)) (monic_prod_of_monic _ _ Hm) Hp).trans
      exact Nat.mul_le_mul_left _ (ih Hm Hc)


/-- Square moduli coprime to the linear coefficient have at most
`(2^d)^ω(S)` root classes, with no requirement that S be squarefree. -/
theorem square_rootBox_le_of_coprime [Fintype K] {d : ℕ} {S Q A B : K[X]}
    (c : Fin d → K[X]) (hS : S.Monic) (hSA : IsCoprime S A) :
    Nat.card (ValueRootBox Q A B c (S^2)) ≤ (2 ^ d) ^ (irredSuppK S).card := by
  classical
  let U := irredSuppK S
  let M (P : K[X]) := P ^ (multK S P * 2)
  have hm : ∀ P ∈ U, (M P).Monic := fun P hP => (monic_of_mem_irredSuppK hP).pow _
  have hp (P : K[X]) (hP : P ∈ U) : Prime P := prime_of_mem_irredSuppK hP
  have hpS (P : K[X]) (hP : P ∈ U) : P ∣ S := ((mem_irredSuppK_iff hS.ne_zero).mp hP).2.2
  have hc : ∀ P ∈ U, ∀ R ∈ U, P ≠ R → IsCoprime (M P) (M R) := by
    intro P hP R hR hne
    have h : IsCoprime P R := (hp P hP).irreducible.coprime_iff_not_dvd.mpr (fun hd =>
      hne (eq_of_monic_of_associated (monic_of_mem_irredSuppK hP) (monic_of_mem_irredSuppK hR)
        ((hp P hP).irreducible.associated_of_dvd (hp R hR).irreducible hd)))
    exact h.pow_left.pow_right
  have hprod : S^2 = ∏ P ∈ U, M P := by
    conv_lhs => rw [monic_eq_prod_irredSuppK hS]
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun P _ => (pow_mul P _ 2).symm)
  rw [hprod]
  calc
    _ ≤ ∏ P ∈ U, Nat.card (ValueRootBox Q A B c (M P)) :=
      valueRootBox_coprime_prod_le Q A B c U M hm hc
    _ ≤ ∏ _P ∈ U, 2 ^ d := by
      refine Finset.prod_le_prod (fun P hP => ?_)
      have hPA : ¬ P ∣ A := fun hh => (hp P hP).not_isUnit (hSA.isUnit_of_dvd' (hpS P hP) hh)
      have hpos : 0 < multK S P :=
        (dvd_iff_multK_pos (monic_of_mem_irredSuppK hP) (hp P hP) hS.ne_zero).mp (hpS P hP)
      simpa only [M, ValueRootBox, natDegree_pow] using
        hensel_good_root_class_card c (monic_of_mem_irredSuppK hP) (hp P hP) hPA
          (Nat.mul_pos hpos (by decide : 0 < 2))
    _ = _ := Finset.prod_const _


/-- Euler weights grouped by $mathrm{deg}(S)$, over all monic S. -/
noncomputable def squareEulerLayer [Fintype K] (C : ℝ) (m : ℕ) : ℝ :=
  letI := fintypeMonicDegK K m
  ∑ S : MonicDegK K m, C ^ (irredSuppK S.val).card / ((qK K : ℝ) ^ m)^2

omit [CharP K 2] in
/-- The square-divisor Euler series converges for every fixed weight C,
including C=2^d over the binary field. This uses exponential absorption
of the number of large prime factors, not the crude bound C^deg(S). -/
theorem summable_squareEulerLayer [Fintype K] {C : ℝ} (hC : 1 ≤ C) :
    Summable (squareEulerLayer (K := K) C) := by
  classical
  have hq : 1 < (qK K : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card (α := K))
  obtain ⟨r, hr, hrq⟩ := exists_between hq
  obtain ⟨B, hB⟩ := factor_weight_le_exp (K := K) hC hr
  have hqpos : (0 : ℝ) < qK K := zero_lt_one.trans hq
  apply Summable.of_nonneg_of_le (f := fun m => B * (r / qK K)^m)
  · intro m
    unfold squareEulerLayer
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  · intro m
    let : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    unfold squareEulerLayer
    calc
      _ ≤ ∑ _ : MonicDegK K m, (B * r ^ m) / ((qK K : ℝ)^m)^2 := by
        apply Finset.sum_le_sum
        intro S _
        have hh := hB _ S.property.1
        rw [S.property.2] at hh
        exact div_le_div_of_nonneg_right hh (by positivity)
      _ = B * (r / qK K)^m := by
        rw [Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, Nat.cast_pow, div_pow]
        field_simp
  · exact (summable_geometric_of_lt_one
      (div_nonneg (zero_le_one.trans hr.le) hqpos.le)
      ((div_lt_one hqpos).mpr hrq)).mul_left B


/-- All exponents at a fixed bad prime have a bound independent of the
target prime power, including powers below the stability threshold. -/
theorem valueRootBox_prime_pow_le [Fintype K] {d k : ℕ}
    {P Q A B : K[X]} (c : Fin d → K[X]) (hPm : P.Monic) (hP : Prime P)
    (hA : A ≠ 0) :
    Nat.card (ValueRootBox Q A B c (P ^ k)) ≤
      qK K ^ ((2 * multK A P + 1) * P.natDegree) := by
  let a := multK A P
  by_cases hk : k ≤ 2 * a + 1
  · let : Fintype (degreeLT K (P ^ k).natDegree) := fintypeDegreeLTK K _
    let f (x : ValueRootBox Q A B c (P ^ k)) : degreeLT K (P ^ k).natDegree :=
      ⟨x.val, x.property.1⟩
    have hf : Function.Injective f := fun _ _ h => Subtype.ext
      (congrArg (fun z : degreeLT K (P ^ k).natDegree => z.val) h)
    have hr := Nat.card_le_card_of_injective f hf
    have hcard : Nat.card (degreeLT K (P ^ k).natDegree) = qK K ^ (k * P.natDegree) := by
      rw [Nat.card_eq_fintype_card, card_degreeLTK, natDegree_pow]
    rw [hcard] at hr
    refine hr.trans (Nat.pow_le_pow_right (by
      change 0 < Fintype.card K
      exact Fintype.card_pos) (Nat.mul_le_mul_right _ hk))
  · obtain ⟨A₀, hA₀⟩ := (pow_dvd_iff_multK_le hPm hP hA a).mpr le_rfl
    have hu : ¬ P ∣ A₀ := by
      intro h
      have hd : P ^ (a + 1) ∣ A := by
        rw [pow_succ, hA₀]
        exact mul_dvd_mul_left _ h
      have hr := (pow_dvd_iff_multK_le hPm hP hA (a+1)).mp hd
      change a+1 ≤ a at hr
      omega
    have ha : a < k-a := by omega
    have hka : (k-a)+a=k := by omega
    have hh := hensel_root_class_card (Q := Q) (B := B) c hPm hP hA₀ hu ha
    rw [hka, ← natDegree_pow] at hh
    exact hh


/-- The bad-prime correction is supported on the fixed linear coefficient A.
Neither the exponents nor the support of the square divisor enter it. -/
noncomputable def badPrimeRootFactor [Fintype K] (A : K[X]) : ℕ :=
  ∏ P ∈ irredSuppK A, qK K ^ ((2 * multK A P + 1) * P.natDegree)

/-- The uniform bound on all square classes, with a fixed multiplicative
correction for primes dividing the linear coefficient. -/
theorem square_rootBox_le [Fintype K] {d : ℕ} {S Q A B : K[X]}
    (c : Fin d → K[X]) (hS : S.Monic) (hA : A ≠ 0) :
    Nat.card (ValueRootBox Q A B c (S^2)) ≤
      (2 ^ d) ^ (irredSuppK S).card * badPrimeRootFactor A := by
  classical
  let U := irredSuppK S
  let M (P : K[X]) := P ^ (multK S P * 2)
  let W (P : K[X]) := qK K ^ ((2 * multK A P + 1) * P.natDegree)
  have hm : ∀ P ∈ U, (M P).Monic := fun P hP => (monic_of_mem_irredSuppK hP).pow _
  have hp (P : K[X]) (hP : P ∈ U) : Prime P := prime_of_mem_irredSuppK hP
  have hpS (P : K[X]) (hP : P ∈ U) : P ∣ S := ((mem_irredSuppK_iff hS.ne_zero).mp hP).2.2
  have hc : ∀ P ∈ U, ∀ R ∈ U, P ≠ R → IsCoprime (M P) (M R) := by
    intro P hP R hR hne
    have h : IsCoprime P R := (hp P hP).irreducible.coprime_iff_not_dvd.mpr (fun hd =>
      hne (eq_of_monic_of_associated (monic_of_mem_irredSuppK hP) (monic_of_mem_irredSuppK hR)
        ((hp P hP).irreducible.associated_of_dvd (hp R hR).irreducible hd)))
    exact h.pow_left.pow_right
  have hprod : S^2 = ∏ P ∈ U, M P := by
    conv_lhs => rw [monic_eq_prod_irredSuppK hS]
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun P _ => (pow_mul P _ 2).symm)
  have hqpos : 0 < qK K := by
    change 0 < Fintype.card K
    exact Fintype.card_pos
  rw [hprod]
  calc
    _ ≤ ∏ P ∈ U, Nat.card (ValueRootBox Q A B c (M P)) :=
      valueRootBox_coprime_prod_le Q A B c U M hm hc
    _ ≤ ∏ P ∈ U, 2^d * (if P ∣ A then W P else 1) := by
      refine Finset.prod_le_prod (fun P hP => ?_)
      by_cases hPA : P ∣ A
      · rw [ite_eq_left hPA]
        exact (valueRootBox_prime_pow_le c (monic_of_mem_irredSuppK hP) (hp P hP) hA).trans
          (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
      · rw [ite_eq_right hPA, mul_one]
        have hpos : 0 < multK S P :=
          (dvd_iff_multK_pos (monic_of_mem_irredSuppK hP) (hp P hP) hS.ne_zero).mp (hpS P hP)
        simpa only [M, ValueRootBox, natDegree_pow] using
          hensel_good_root_class_card c (monic_of_mem_irredSuppK hP) (hp P hP) hPA
            (Nat.mul_pos hpos (by decide : 0 < 2))
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.prod_filter]
      apply Nat.mul_le_mul_left
      apply Finset.prod_le_prod_of_subset_of_one_le
      · intro P hP
        rcases Finset.mem_filter.mp hP with ⟨hpU, hpA⟩
        exact (mem_irredSuppK_iff hA).mpr
          ⟨monic_of_mem_irredSuppK hpU, (hp P hpU).irreducible, hpA⟩
      · intro P _ _
        exact Nat.one_le_pow _ _ hqpos

set_option maxHeartbeats 400000 in
/-- Root bounds in the monic layer for every square divisor, with the
same fixed correction and the exact transition at degree n. -/
theorem monic_square_dvd_card_le [Fintype K] {d n : ℕ} {S Q A B : K[X]}
    (c : Fin d → K[X]) (hS : S.Monic) (hA : A ≠ 0) :
    Nat.card {F : MonicDegK K n // S^2 ∣ linearized Q A B c F.val} ≤
      (2 ^ d) ^ (irredSuppK S).card * badPrimeRootFactor A *
        qK K ^ (n - 2*S.natDegree) := by
  have h := monic_value_dvd_card_le (n := n) Q A B (S^2) c (hS.pow _)
  calc
    _ ≤ Nat.card (ValueRootBox Q A B c (S^2)) *
        qK K ^ (n - (S^2).natDegree) := h
    _ ≤ ((2 ^ d) ^ (irredSuppK S).card * badPrimeRootFactor A) *
        qK K ^ (n - (S^2).natDegree) :=
      Nat.mul_le_mul_right _ (square_rootBox_le (Q := Q) (B := B) c hS hA)
    _ = _ := by rw [natDegree_pow]


/-- Total square-divisor probability contributed by one degree shell.
The Nat subtraction in the exponent is intentional: it accounts for
the boundary beyond which no monic input class has multiple members. -/
noncomputable def squareDivisorShellMass [Fintype K] {d : ℕ}
    (Q A B : K[X]) (c : Fin d → K[X]) (n m : ℕ) : ℝ :=
  letI := fintypeMonicDegK K m
  ∑ S : MonicDegK K m,
    (Nat.card {F : MonicDegK K n // S.val^2 ∣ linearized Q A B c F.val} : ℝ) /
      (qK K : ℝ)^n

/-- A single exponential envelope controls every shell, uniformly in the
coefficient polynomials Q and B. Only the fixed linear coefficient
appears in the bad-prime factor. -/
theorem squareDivisorShellMass_le [Fintype K] {d : ℕ} (r : ℝ) (hr : 1 < r) :
    ∃ C : ℝ, ∀ (Q A B : K[X]) (c : Fin d → K[X]) (n m : ℕ), A ≠ 0 →
      squareDivisorShellMass Q A B c n m ≤
      C * (badPrimeRootFactor A : ℝ) * r^m *
        (qK K : ℝ)^m * (qK K : ℝ)^(n-2*m) / (qK K : ℝ)^n := by
  obtain ⟨C, hC⟩ := factor_weight_le_exp (K := K) (C := (2 : ℝ)^d)
    (by exact one_le_pow₀ (by norm_num)) hr
  refine ⟨C, ?_⟩
  classical
  intro Q A B c n m hA
  let : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  unfold squareDivisorShellMass
  calc
    _ ≤ ∑ _S : MonicDegK K m,
        C * r^m * (badPrimeRootFactor A : ℝ) *
          (qK K : ℝ)^(n-2*m) / (qK K : ℝ)^n := by
      apply Finset.sum_le_sum
      intro S _
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hroot := monic_square_dvd_card_le (Q := Q) (B := B) (n := n) c S.property.1 hA
      rw [S.property.2] at hroot
      have hC' := hC _ S.property.1
      rw [S.property.2] at hC'
      have hroot' : (Nat.card {F : MonicDegK K n // S.val^2 ∣ linearized Q A B c F.val} : ℝ) ≤
          ((2 : ℝ)^d) ^ (irredSuppK S.val).card * (badPrimeRootFactor A : ℝ) *
            (qK K : ℝ)^(n-2*m) := by exact_mod_cast hroot
      exact hroot'.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC' (by positivity)) (by positivity))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, Nat.cast_pow]
      ring

end SuperPolyChar2.Part51LambdaTail
