import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SuperPolyChar2.Part48c2SquareCharacters
import SuperPolyChar2.Part47i2NewtonRoots

/-!
# Quantitative numerical margin in the squarefree 3-4-1 argument

The numerical margin is first isolated, then connected to the genuine
Euler trace and the prime layer through the reciprocal-root expansion.
-/

namespace SuperPolyChar2.Part52RootGapArithmetic

/-- The elementary real inequality upgrades the strict radius bound to a
gap proportional to the inverse conductor degree. Here r is the root
norm divided by q and d is the conductor degree. -/
theorem normalized_gap {d r : ℝ} (hd : 1 ≤ d) (hr1 : r ≤ 1)
    (H : let x := r*(1-1/(16*d)); 4*x/(1-x) ≤ (101/2)*d) :
    r ≤ 1 - 1/(112*d) := by
  let x := r*(1-1/(16*d))
  change 4*x/(1-x) ≤ (101/2)*d at H
  have dp : 0 < d := by linarith
  have vpos : 0 < 1/(16*d) := by positivity
  have vsmall : 1/(16*d) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 16*d)).mpr
    linarith
  have xlt : x < 1 := by
    dsimp [x]
    have hh := mul_le_mul_of_nonneg_right hr1 (sub_nonneg.mpr vsmall)
    linarith
  have p : 0 < 1-x := by linarith
  have h1 := (div_le_iff₀ p).mp H
  have h2 : 4 ≤ ((101/2)*d+4)*(1-x) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right
    (show (101/2)*d+4 ≤ 56*d by linarith) p.le
  have h4 : 1/(14*d) ≤ 1-x := by
    apply (div_le_iff₀ (by positivity : 0 < 14*d)).mpr
    nlinarith [h2.trans h3]
  have h5 : 1-x ≤ 1-r+1/(16*d) := by
    dsimp [x]
    have hh := mul_le_mul_of_nonneg_right hr1 vpos.le
    nlinarith
  have eq : 1/(14*d) - 1/(16*d) = 1/(112*d) := by
    field_simp [dp.ne']; ring
  linarith [h4.trans h5]

open Polynomial Part46l4 Part47c

/-- At a squarefree characteristic-two modulus a nonprincipal character
cannot have principal square. -/
theorem square_nonprincipal {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {m : K[X]} (hm : m.Monic) (hs : Squarefree m)
    (χ : PolynomialCharacter m) (hχ : ¬χ.IsPrincipal) :
    ¬(Part46l.sqChar χ).IsPrincipal := by
  intro hsq
  apply hχ
  intro a ca
  obtain ⟨b, hb⟩ := Part48c2.residue_square_root hm hs a
  have hba := AdjoinRoot.mk_eq_mk.mpr hb
  rw [map_pow] at hba
  have ub : IsUnit (AdjoinRoot.mk m b) := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
    (hba ▸ (unit_mk_iff m a).mpr ca)
  have hsval := hsq b ((unit_mk_iff m b).mp ub)
  change (χ.value b)^2 = 1 at hsval
  simpa only [χ.periodic _ _ hb, map_pow] using
    (show χ.value (b^2) = 1 by rw [map_pow, hsval])

open Finset

private theorem half_re_le {z : ℂ} (hz : ‖z‖ < 1) :
    -(1/2 : ℝ) ≤ (z/(1-z)).re := by
  have hn : 1-z ≠ 0 := sub_ne_zero.mpr (fun hr => by
    rw [← hr, norm_one] at hz
    exact (lt_irrefl _ hz))
  have p := Complex.normSq_pos.mpr hn
  have b : Complex.normSq z ≤ 1 := by
    rw [←Complex.sq_norm]
    nlinarith [norm_nonneg z]
  rw [Complex.div_re, ← add_div, le_div_iff₀ p]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im] at b ⊢
  nlinarith

private theorem hasSum_re_positive_powers {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (z^(n+1)).re) (z/(1-z)).re := by
  simpa only [pow_succ', div_eq_mul_inv] using
    Complex.hasSum_re ((hasSum_geometric_of_norm_lt_one hz).mul_left z)

private theorem hasSum_root_block {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ < 1) :
    HasSum (fun n : ℕ => ∑ i ∈ s, ((z i)^(n+1)).re) (∑ i ∈ s, (z i/(1-z i)).re) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have H := (hasSum_re_positive_powers (hz i (mem_insert_self _ _))).add
      (ih fun j hj => hz j (mem_insert_of_mem hj))
    simpa only [sum_insert hi] using H

/-- Sum coefficientwise positivity inside the unit disc and isolate the
chosen real nonnegative mode. The other modes cost at most one half each. -/
theorem geometric_341_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℂ) (b : κ → ℂ) (ha : ∀ j, ‖a j‖ < 1) (hb : ∀ j, ‖b j‖ < 1)
    {s x : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (i : ι)
    (hi : a i = (x : ℂ))
    (H : ∀ n : ℕ, 0 ≤ 3*s^(n+1) - 4*(∑ j, ((a j)^(n+1)).re) -
        (∑ j, ((b j)^(n+1)).re)) :
    4*x/(1-x) ≤ 3*s/(1-s) + 2*(Fintype.card ι:ℝ) + (Fintype.card κ:ℝ)/2 := by
  classical
  have S : HasSum (fun n : ℕ => 3*s^(n+1)) (3*(s/(1-s))) := by
    simpa only [pow_succ', div_eq_mul_inv] using
      ((hasSum_geometric_of_lt_one hs0 hs1).mul_left s).mul_left 3
  have A := (hasSum_root_block univ a (fun j _ => ha j)).mul_left (4:ℝ)
  have B := hasSum_root_block univ b (fun j _ => hb j)
  have T := (S.sub A).sub B
  have pos : 0 ≤ ∑' n : ℕ, (3*s^(n+1) - 4*(∑ j, ((a j)^(n+1)).re) -
      (∑ j, ((b j)^(n+1)).re)) := tsum_nonneg H
  rw [T.tsum_eq] at pos
  have rsum : (∑ j ∈ univ.erase i, -(1/2:ℝ)) ≤
      ∑ j ∈ univ.erase i, (a j/(1-a j)).re :=
    sum_le_sum fun j _ => half_re_le (ha j)
  have rcount :
      -(Fintype.card ι:ℝ)/2 ≤ ∑ j ∈ univ.erase i, -(1/2:ℝ) := by
    rw [sum_const, nsmul_eq_mul]
    have hc : ((univ.erase i).card:ℝ) ≤ (Fintype.card ι:ℝ) := by
      exact_mod_cast (card_erase_le (s := (univ : Finset ι))).trans_eq card_univ
    linarith
  have a_eq : (a i/(1-a i)).re = x/(1-x) := by
    rw [hi, ←Complex.ofReal_one, ←Complex.ofReal_sub, ←Complex.ofReal_div, Complex.ofReal_re]
  rw [←sum_erase_add univ (fun j => (a j/(1-a j)).re) (mem_univ i), a_eq] at pos
  have bs : -(Fintype.card κ:ℝ)/2 ≤ ∑ j, (b j/(1-b j)).re := by
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_neg, mul_one_div, neg_div] using
      (sum_le_sum (s := (univ : Finset κ)) fun j _ => half_re_le (hb j))
  rw [mul_div_assoc 3 s, mul_div_assoc 4 x]
  linarith [rcount.trans rsum]

open Char2Chowla.Part27a1

/-- Quantitative root gap for reciprocal trace presentations of the
character and its square, each with at most one mode per conductor degree. -/
theorem reciprocal_gap_of_traces {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {m : K[X]} (χ : PolynomialCharacter m) {d e : ℕ} (α : Fin d → ℂ) (β : Fin e → ℂ)
    (mpos : 0 < m.natDegree) (hd : d ≤ m.natDegree) (he : e ≤ m.natDegree)
    (tr : ∀ n : ℕ, 0 < n → χ.eulerTrace n = -(∑ j, (α j)^n))
    (tr2 : ∀ n : ℕ, 0 < n → (Part46l.sqChar χ).eulerTrace n = -(∑ j, (β j)^n))
    (i : Fin d) :
    ‖α i‖ ≤ (qK K:ℝ) * (1 - 1/(112*(m.natDegree:ℝ))) := by
  classical
  let q : ℝ := qK K
  let D : ℝ := m.natDegree
  have qp : 0 < q := qK_cast_pos
  have D1 : 1 ≤ D := by dsimp [D]; exact_mod_cast (show 1 ≤ m.natDegree from mpos)
  have Dp : 0 < D := by linarith
  have one : 1/(112*D) ≤ 1 :=
    (div_le_iff₀ (by positivity : 0 < 112*D)).mpr (by linarith)
  by_cases h0 : α i = 0
  · rw [h0, norm_zero]
    exact mul_nonneg qp.le (sub_nonneg.mpr one)
  let w : ℂ := (‖α i‖:ℂ)/α i
  have hw : ‖w‖ = 1 := by simp [w, norm_pos_iff.mpr h0 |>.ne']
  let s : ℝ := 1-1/(16*D)
  have s0 : 0 ≤ s := by
    dsimp [s]
    exact sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 16*D)).mpr (by linarith))
  have s1 : s < 1 := by
    dsimp [s]
    have : 0 < 1/(16*D) := by positivity
    linarith
  let t : ℝ := s/q
  have t0 : 0 ≤ t := div_nonneg s0 qp.le
  have tq : t*q = s := div_mul_cancel₀ _ qp.ne'
  let a (j : Fin d) : ℂ := (t:ℂ)*(w*α j)
  let b (j : Fin e) : ℂ := (t:ℂ)*(w^2*β j)
  have ha (j) : ‖a j‖ < 1 := by
    rw [show ‖a j‖ = t * ‖α j‖ by simp [a, hw, abs_of_nonneg t0]]
    exact ((mul_le_mul_of_nonneg_left (Part46l.reciprocal_norm_le χ α tr j) t0).trans_eq tq).trans_lt s1
  have hb (j) : ‖b j‖ < 1 := by
    rw [show ‖b j‖ = t * ‖β j‖ by simp [b, norm_pow, hw, abs_of_nonneg t0]]
    exact ((mul_le_mul_of_nonneg_left
      (Part46l.reciprocal_norm_le (Part46l.sqChar χ) β tr2 j) t0).trans_eq tq).trans_lt s1
  let r := ‖α i‖/q
  have ai : a i = ((r*s:ℝ):ℂ) := by
    dsimp [a,w,r,t]
    have hc : (q:ℂ) ≠ 0 := by exact_mod_cast qp.ne'
    push_cast
    field_simp
  have H (n : ℕ) :
      0 ≤ 3*s^(n+1) - 4*(∑ j, (a j^(n+1)).re) - (∑ j, (b j^(n+1)).re) := by
    let k := n+1
    have kp : 0 < k := by omega
    have P := Part46l.euler_trace_three_four_one χ w hw kp
    rw [tr k kp, tr2 k kp] at P
    have AA : (∑ j, (a j^k).re) = t^k * (w^k * (∑ j, (α j)^k)).re := by
      simp only [a,mul_pow, ←Complex.re_sum, ←mul_sum]
      rw [←Complex.ofReal_pow]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have BB : (∑ j, (b j^k).re) = t^k * ((w^k)^2 * (∑ j, (β j)^k)).re := by
      simp only [b,mul_pow, ←Complex.re_sum, ←mul_sum, ←pow_mul, Nat.mul_comm 2 k]
      rw [←Complex.ofReal_pow]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change 0 ≤ 3*s^k - 4*(∑ j, (a j^k).re) - (∑ j, (b j^k).re)
    rw [AA,BB, ←tq, mul_pow]
    simp only [mul_neg, Complex.neg_re] at P
    have T := mul_nonneg (pow_nonneg t0 k) P
    nlinarith only [T]
  have geo := geometric_341_bound a b ha hb s0 s1 i ai H
  simp only [Fintype.card_fin] at geo
  have frac : s/(1-s) = 16*D-1 := by
    dsimp [s]
    ring_nf
    field_simp [Dp.ne']
  have rd : (d:ℝ) ≤ D := by dsimp [D]; exact_mod_cast hd
  have re : (e:ℝ) ≤ D := by dsimp [D]; exact_mod_cast he
  have hmain : 4*(r*s)/(1-r*s) ≤ (101/2)*D := by
    rw [mul_div_assoc 3 s, frac] at geo
    linarith
  have r1 : r ≤ 1 := (div_le_one qp).mpr (Part46l.reciprocal_norm_le χ α tr i)
  have rg := normalized_gap D1 r1 hmain
  exact (div_le_iff₀ qp).mp rg |>.trans_eq (mul_comm ..)

private theorem short_trace {K : Type*} [Field K] [Fintype K]
    {m : K[X]} (hm : m.Monic) (χ : PolynomialCharacter m) (hχ : ¬χ.IsPrincipal) :
    ∃ d : ℕ, d ≤ m.natDegree ∧ ∃ α : Fin d → ℂ,
      ∀ n : ℕ, 0 < n → χ.eulerTrace n = -(∑ j, (α j)^n) := by
  classical
  obtain ⟨k, α, fac, tr⟩ := Part47i.exists_reciprocal_traces hm χ hχ
  let J := {i : Fin k // α i ≠ 0}
  let e := Fintype.equivFin J
  let nonzero := (univ : Finset (Fin k)).filter (fun i => α i ≠ 0)
  have hc (i : Fin k) : i ∈ nonzero ↔ α i ≠ 0 := by simp [nonzero]
  have poly : (∏ i ∈ nonzero, (1-C (α i)*X)) = χ.lPolynomial := by
    apply Eq.trans (Finset.prod_subset (filter_subset ..) ?_) fac.symm
    intro i _ hi
    have hz : α i = 0 := by simpa [hc] using hi
    simp [hz]
  have degree_poly : χ.lPolynomial.natDegree = nonzero.card := by
    rw [←poly, Polynomial.natDegree_prod]
    · calc
        _ = ∑ _i ∈ nonzero, (1:ℕ) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hdeg := natDegree_C_mul_X (α i) ((hc i).mp hi)
          exact (natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_one,hdeg]; decide)).trans hdeg
        _ = nonzero.card := by simp
    · intro i hi
      have hdeg := natDegree_C_mul_X (α i) ((hc i).mp hi)
      have heq : (1:ℂ[X]) ≠ C (α i)*X := fun eq => by
        have h := congrArg natDegree eq
        rw [natDegree_one,hdeg] at h
        omega
      exact sub_ne_zero.mpr heq
  have count : nonzero.card = Fintype.card J := by
    simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one, Finset.card_univ] using
      (Finset.sum_subtype (F := (inferInstance : Fintype J)) nonzero hc (fun _ => (1:ℕ)))
  have hdeg : χ.lPolynomial.natDegree ≤ m.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [Part47i.coeff_lPolynomial hm χ hχ]
    exact Part46l.monic_sum_zero hm χ hχ (by omega)
  refine ⟨Fintype.card J, by omega, fun j => α (e.symm j).1, ?_⟩
  intro n hn
  rw [tr n hn]
  congr 1
  have F := e.symm.sum_comp (fun j : J => (α j.1)^n)
  have S := Finset.sum_subtype (F := (inferInstance : Fintype J)) nonzero hc
    (fun j => (α j)^n)
  calc
    _ = ∑ j ∈ nonzero, (α j)^n := by
      apply (Finset.sum_subset (filter_subset ..) ?_).symm
      intro i _ hi
      have hz : α i = 0 := by simpa [hc] using hi
      simp [hz, hn.ne']
    _ = _ := S.trans F.symm

/-- The trace gap needs both the character and its square to be
nonprincipal, not a squarefree ambient modulus. -/
theorem euler_trace_bound_of_square_nonprincipal {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {m : K[X]} (hm : m.Monic) (mpos : 0 < m.natDegree)
    (χ : PolynomialCharacter m) (hχ : ¬χ.IsPrincipal)
    (hχ2 : ¬(Part46l.sqChar χ).IsPrincipal) {n : ℕ} (hn : 0 < n) :
    ‖χ.eulerTrace n‖ ≤ (m.natDegree:ℝ) *
      ((qK K:ℝ)*(1-1/(112*(m.natDegree:ℝ))))^n := by
  classical
  obtain ⟨d, hd, α, tr⟩ := short_trace hm χ hχ
  obtain ⟨e, he, β, tr2⟩ := short_trace hm (Part46l.sqChar χ) hχ2
  rw [tr n hn, norm_neg]
  let Q := (qK K:ℝ)*(1-1/(112*(m.natDegree:ℝ)))
  have non (i : Fin d) : ‖α i‖ ≤ Q := reciprocal_gap_of_traces χ α β mpos hd he tr tr2 i
  have Q0 : 0 ≤ Q := by
    dsimp [Q]
    have p : (1:ℝ) ≤ m.natDegree := by exact_mod_cast (show 1 ≤ m.natDegree from mpos)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr
      ((div_le_iff₀ (by positivity : 0 < 112*(m.natDegree:ℝ))).mpr (by linarith)))
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _i : Fin d, Q^n := sum_le_sum fun i _ => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (non i) _
    _ = (d:ℝ)*Q^n := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (pow_nonneg Q0 _)

/-- The genuine Euler trace has an explicit geometric saving for every
nonprincipal character of squarefree conductor in characteristic two. -/
theorem squarefree_euler_trace_bound {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {m : K[X]} (hm : m.Monic) (hs : Squarefree m) (mpos : 0 < m.natDegree)
    (χ : PolynomialCharacter m) (hχ : ¬χ.IsPrincipal) {n : ℕ} (hn : 0 < n) :
    ‖χ.eulerTrace n‖ ≤ (m.natDegree:ℝ) *
      ((qK K:ℝ)*(1-1/(112*(m.natDegree:ℝ))))^n :=
  euler_trace_bound_of_square_nonprincipal hm mpos χ hχ (square_nonprincipal hm hs χ hχ) hn

/-- The proper prime powers contribute at most the square-root scale. -/
theorem prime_power_error {K : Type*} [Field K] [Fintype K] [CharP K 2] {m : K[X]} (χ : PolynomialCharacter m)
    {n : ℕ} (hn : 0<n) :
    ‖χ.eulerTrace n - n * ∑ P ∈ monicIrredFinsetK K n, χ.value P‖ ≤
      (n:ℝ)*(Real.sqrt (qK K))^n := by
  classical
  have q0 := (qK_cast_pos (K:=K)).le
  have q1 : (1:ℝ)≤qK K := by linarith [qK_cast_ge_two (K:=K)]
  have root1 := Real.one_le_sqrt.mpr q1
  let row (d : ℕ) := ∑ P ∈ monicIrredFinsetK K d,(d:ℂ)*(χ.value P)^(n/d)
  have er : χ.eulerTrace n - n*∑ P ∈ monicIrredFinsetK K n, χ.value P =
      ∑ d ∈ n.properDivisors, row d := by
    unfold PolynomialCharacter.eulerTrace
    rw [←Nat.insert_self_properDivisors hn.ne',sum_insert Nat.self_notMem_properDivisors]
    simp only [Nat.div_self hn,pow_one,←mul_sum,row]
    ring
  have bound (d : ℕ) (hd : d∈n.properDivisors) : ‖row d‖≤(Real.sqrt (qK K))^n := by
    obtain ⟨hdn,lt⟩ := Nat.mem_properDivisors.mp hd
    have dp := Nat.pos_of_mem_properDivisors hd
    have twice : 2*d≤n := by
      obtain ⟨k,rfl⟩ := hdn
      by_cases hk : 2≤k
      · simpa [mul_comm] using Nat.mul_le_mul_left d hk
      · interval_cases k <;> simp_all
    have rowbd : ‖row d‖ ≤ d * (Iq K d : ℝ) := by
      apply (norm_sum_le ..).trans
      calc
        _ ≤ ∑ _P ∈ monicIrredFinsetK K d,(d:ℝ) := sum_le_sum fun P _ => by
          rw [norm_mul,norm_pow,Complex.norm_natCast]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _)
            (by rw [χ.norm_eq];split_ifs <;>norm_num))
        _ = _ := by simp only [sum_const,nsmul_eq_mul,Iq];ring
    calc ‖row d‖ ≤ d*(Iq K d:ℝ) := rowbd
         _ ≤ (qK K:ℝ)^d := by exact_mod_cast Iq_upper_bound (K:=K) dp
         _ = (Real.sqrt (qK K))^(2*d) := by rw [pow_mul,Real.sq_sqrt q0]
         _ ≤ _ := pow_le_pow_right₀ root1 twice
  rw [er]
  apply (norm_sum_le ..).trans ((sum_le_sum bound).trans ?_)
  have count : n.properDivisors.card ≤ n := by
    simpa using (card_le_card (show n.properDivisors ⊆ range n from
      fun d hd => mem_range.mpr (Nat.mem_properDivisors.mp hd).2))
  simp only [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)

set_option maxHeartbeats 1600000 in
/-- Removing proper prime powers transfers the quantitative
squarefree Euler trace estimate to the actual degree-n prime sum. -/
theorem squarefree_prime_trace_bound {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {m : K[X]} (hm : m.Monic) (hs : Squarefree m) (mpos : 0 < m.natDegree)
    (χ : PolynomialCharacter m) (hχ : ¬χ.IsPrincipal) {n : ℕ} (hn : 0 < n) :
    (n:ℝ) * ‖∑ P ∈ monicIrredFinsetK K n, χ.value P‖ ≤
      (m.natDegree:ℝ) * ((qK K:ℝ)*(1-1/(112*(m.natDegree:ℝ))))^n +
      (n:ℝ)*(Real.sqrt (qK K))^n := by
  let S : ℂ := ∑ P ∈ monicIrredFinsetK K n, χ.value P
  have eq : (n:ℝ)*‖S‖ = ‖(n:ℂ)*S‖ := by rw [norm_mul, Complex.norm_natCast]
  change (n:ℝ)*‖S‖ ≤ _
  rw [eq]
  calc
    _ = ‖χ.eulerTrace n - (χ.eulerTrace n - (n:ℂ)*S)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖χ.eulerTrace n‖ + ‖χ.eulerTrace n - (n:ℂ)*S‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add (squarefree_euler_trace_bound hm hs mpos χ hχ hn)
      (prime_power_error χ hn)

set_option maxHeartbeats 1600000 in
/-- Removing proper prime powers transfers the quantitative
Euler trace estimate for a character with nonprincipal square to the actual degree-n prime sum. -/
theorem prime_trace_bound_of_square_nonprincipal {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {m : K[X]} (hm : m.Monic) (mpos : 0 < m.natDegree)
    (χ : PolynomialCharacter m) (hχ : ¬χ.IsPrincipal)
    (hχ2 : ¬(Part46l.sqChar χ).IsPrincipal) {n : ℕ} (hn : 0 < n) :
    (n:ℝ) * ‖∑ P ∈ monicIrredFinsetK K n, χ.value P‖ ≤
      (m.natDegree:ℝ) * ((qK K:ℝ)*(1-1/(112*(m.natDegree:ℝ))))^n +
      (n:ℝ)*(Real.sqrt (qK K))^n := by
  let S : ℂ := ∑ P ∈ monicIrredFinsetK K n, χ.value P
  have eq : (n:ℝ)*‖S‖ = ‖(n:ℂ)*S‖ := by rw [norm_mul, Complex.norm_natCast]
  change (n:ℝ)*‖S‖ ≤ _
  rw [eq]
  calc
    _ = ‖χ.eulerTrace n - (χ.eulerTrace n - (n:ℂ)*S)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖χ.eulerTrace n‖ + ‖χ.eulerTrace n - (n:ℂ)*S‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add (euler_trace_bound_of_square_nonprincipal hm mpos χ hχ hχ2 hn)
      (prime_power_error χ hn)

end SuperPolyChar2.Part52RootGapArithmetic

#print axioms SuperPolyChar2.Part52RootGapArithmetic.normalized_gap

#print axioms SuperPolyChar2.Part52RootGapArithmetic.square_nonprincipal

#print axioms SuperPolyChar2.Part52RootGapArithmetic.geometric_341_bound
#print axioms SuperPolyChar2.Part52RootGapArithmetic.reciprocal_gap_of_traces
#print axioms SuperPolyChar2.Part52RootGapArithmetic.squarefree_euler_trace_bound
#print axioms SuperPolyChar2.Part52RootGapArithmetic.squarefree_prime_trace_bound
#print axioms SuperPolyChar2.Part52RootGapArithmetic.prime_power_error


#print axioms SuperPolyChar2.Part52RootGapArithmetic.prime_trace_bound_of_square_nonprincipal
