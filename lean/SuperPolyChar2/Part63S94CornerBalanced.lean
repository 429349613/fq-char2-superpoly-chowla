import SuperPolyChar2.Part63EvenPrimePhase
import SuperPolyChar2.Part63FiniteOrthogonality
import SuperPolyChar2.Part36b1bRarePairsAndDivisors
import SuperPolyChar2.Part46l5ResidueCounts
import SuperPolyChar2.Part46h1MarkedSwap

namespace SuperPolyChar2.Part63.S94Corner
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS Part36b1b Part46f Part46h1
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK


/-- The non-monic divisors counted in reciprocal incidence are normalized
with their leading coefficient retained. No squarefreeness on the input. -/
theorem divisor_count_le {p : K[X]} (hp : p ≠ 0) :
    reciprocalDivisorCount p ≤ qK K *
      (monicDivisorsK (p * C p.leadingCoeff⁻¹)).card := by
  have restore (d : K[X]) (hd : d ≠ 0) :
      d * C d.leadingCoeff⁻¹ * C d.leadingCoeff = d := by
    rw [mul_assoc, ← map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hd), map_one, mul_one]
  let code : {d : K[X] // d ∣ p} → K × ↥(monicDivisorsK (p * C p.leadingCoeff⁻¹)) :=
    fun d => (d.val.leadingCoeff, ⟨d.val * C d.val.leadingCoeff⁻¹, by
      have hd := ne_zero_of_dvd_ne_zero hp d.property
      refine (mem_monicDivisorsK (monic_mul_leadingCoeff_inv hp).ne_zero).mpr
        ⟨monic_mul_leadingCoeff_inv hd, dvd_mul_of_dvd_left (dvd_trans ?_ d.property) _⟩
      exact ⟨C d.val.leadingCoeff, (restore d.val hd).symm⟩⟩)
  have inj : Function.Injective code := by
    intro a b h
    have h₁ : a.val.leadingCoeff = b.val.leadingCoeff := congrArg Prod.fst h
    have h₂ : a.val * C a.val.leadingCoeff⁻¹ = b.val * C b.val.leadingCoeff⁻¹ :=
      congrArg (fun t => t.2.val) h
    apply Subtype.ext
    exact (restore a.val (ne_zero_of_dvd_ne_zero hp a.property)).symm.trans
      ((congrArg₂ (· * ·) h₂ (congrArg C h₁)).trans
        (restore b.val (ne_zero_of_dvd_ne_zero hp b.property)))
  simpa only [reciprocalDivisorCount, qK, Fintype.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_coe] using Nat.card_le_card_of_injective code inj

/-- Uniform subexponential incidence divisor loss, including arbitrary
nonzero frequencies of degree comparable with n. -/
theorem divisor_maximum_eventually (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℕ, u ≤ 4*n →
      (reciprocalDivisorMaximum K u : ℝ) ≤ (qK K : ℝ) ^ (ε * n) := by
  obtain ⟨C₀, hC, ht⟩ := tauK_le_const_mul_rpow (K := K) (ε := ε / 8) (by positivity)
  have hq : 1 < (qK K : ℝ) := by linarith [qK_cast_ge_two (K := K)]
  have hq₀ := (zero_lt_one.trans hq).le
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow hq
    (show 0 < ε/2 by positivity))).eventually (eventually_ge_atTop ((qK K : ℝ)*C₀))]
    with n hn
  rw [← Real.rpow_mul_natCast hq₀] at hn
  intro u hu
  apply le_trans _ (Nat.floor_le (Real.rpow_nonneg hq₀ (ε*n)))
  apply Nat.cast_le.mpr
  apply reciprocal_maximum_le_of_forall
  intro p hp hd
  apply Nat.le_floor
  have hd' : ((p * C p.leadingCoeff⁻¹).natDegree : ℝ) ≤ 4*n := by
    exact_mod_cast (natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact hd.trans hu) :
      (p * C p.leadingCoeff⁻¹).natDegree ≤ 4*n)
  have hC' := ht _ (monic_mul_leadingCoeff_inv hp)
  calc
    _ ≤ ((qK K * (monicDivisorsK (p * C p.leadingCoeff⁻¹)).card : ℕ) : ℝ) := by
      exact_mod_cast divisor_count_le hp
    _ ≤ (qK K : ℝ) * (C₀ * (qK K : ℝ) ^ ((ε / 2) * n)) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (hC'.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hq.le (by nlinarith)) hC.le)) hq₀
    _ ≤ (qK K : ℝ) ^ (ε * n) := by
      rw [← mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hq₀ _))
      rw [← Real.rpow_add (zero_lt_one.trans hq)]
      apply le_of_eq
      congr 1
      ring

theorem monics_card (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    (monics K n).card = qK K ^ n := by
  simp only [monics, card_image_of_injective _ Subtype.val_injective, card_univ, card_monicDegK]

section
omit [Fintype K]
/-- A low representative of the reciprocal residue is always available, even
for modulus one (the quotient ring then has one element). -/
private theorem exists_reciprocal (E V : K[X]) (em : E.Monic) (hv : IsCoprime V E) :
    ∃ x : degreeLT K E.natDegree, E ∣ V*x.val - 1 := by
  obtain ⟨a,b,h⟩ := hv
  refine ⟨⟨a %ₘ E, mem_degreeLT.mpr ?_⟩, b * (-1) - V * (a /ₘ E), ?_⟩
  · rw [← degree_eq_natDegree em.ne_zero]
    exact degree_modByMonic_lt _ em
  · change V * (a %ₘ E) - 1 = E * (b*(-1) - V*(a /ₘ E))
    linear_combination V * (modByMonic_add_div a E) + h

private def invRep (E V : K[X]) : degreeLT K E.natDegree :=
  if h : E.Monic ∧ IsCoprime V E then (exists_reciprocal E V h.1 h.2).choose else 0

private theorem invRep_spec {E V : K[X]} (em : E.Monic) (hv : IsCoprime V E) :
    E ∣ V * (invRep E V).val - 1 := by
  rw [invRep, dite_eq_left ⟨em,hv⟩]
  exact (exists_reciprocal E V em hv).choose_spec

private theorem mk_mul_invRep {E V : K[X]} (em : E.Monic) (hv : IsCoprime V E) :
    AdjoinRoot.mk E V * AdjoinRoot.mk E (invRep E V).val = 1 := by
  have H := AdjoinRoot.mk_eq_zero.mpr (invRep_spec em hv)
  rw [map_sub, map_mul, map_one, sub_eq_zero] at H
  exact H

end

variable [CharP K 2]

/-- The actual reciprocal phase, zero off the unit group. The coefficient
can be a nonunit and the modulus need not be squarefree. -/
def rowPhase {E : K[X]} (em : E.Monic) (B : AdjoinRoot E) (D : K[X]) : ℝ :=
  if hDE : IsCoprime D E then
    evenPrimePhase em (B * (↑((Part46l5.unit_mk_iff E D).mpr hDE).unit⁻¹ : AdjoinRoot E))
  else 0

omit [Fintype K] in
private theorem phase_product {E U V : K[X]} (em : E.Monic)
    (hu : IsCoprime U E) (hv : IsCoprime V E) (η : K[X]) :
    letI : Algebra (ZMod 2) K := ZMod.algebra K 2
    rowPhase em (AdjoinRoot.mk E η) (U*V) =
      residueFTPhase (binaryTraceChar ℝ) E (η * (invRep E U).val) (invRep E V).val := by
  have huv := hu.mul_left hv
  have hunit := (Part46l5.unit_mk_iff E (U*V)).mpr huv
  have e : (↑hunit.unit⁻¹ : AdjoinRoot E) =
      AdjoinRoot.mk E (invRep E U).val * AdjoinRoot.mk E (invRep E V).val := by
    apply hunit.mul_left_cancel
    calc
      _ = 1 := hunit.unit.val_inv
      _ = _ := by
        rw [map_mul, mul_mul_mul_comm, mk_mul_invRep em hu, mk_mul_invRep em hv, mul_one]
  rw [rowPhase, dite_eq_left huv, e, ← mul_assoc, ←map_mul]
  exact even_prime_phase_mk em _ _

/-- Single modulus, bilinear reciprocal sum. -/
def rowSum (E η : K[X]) (u v : ℕ) (α W : K[X] → K[X] → ℝ) : ℝ :=
  if em : E.Monic then
    ∑ V ∈ monics K v, α E V * ∑ U ∈ monics K u,
      W E U * rowPhase em (AdjoinRoot.mk E η) (U * V)
  else 0

/-- Mean fourth power over an arbitrary subfamily of the degree-j moduli.
Outer weights may depend on E. Both sides are zero-extended to nonunits. -/
theorem row_fourth (S : Finset K[X]) {η : K[X]} {u v j : ℕ} {C B : ℝ}
    (α W : K[X] → K[X] → ℝ)
    (hS : ∀ E ∈ S, E.Monic ∧ E.natDegree = j)
    (hη : η ≠ 0) (hv : v < j) (hB : 0 ≤ B)
    (hα : ∀ E ∈ S, ∀ V ∈ monics K v, |α E V| ≤ C)
    (hW : ∀ E ∈ S, ∀ U ∈ monics K u, |W E U| ≤ B) :
    let D := reciprocalDivisorMaximum K (max (4*u) (η.natDegree + 3*u))
    (∑ E ∈ S, |rowSum E η u v α W| ^ 4) ≤
      ((qK K : ℝ)^v)^3 * C^4 * ((qK K : ℝ)^j * B^4 *
        ((S.card * (qK K ^ u)^2 * (1 + D) + (qK K ^ u)^4 * D : ℕ) : ℝ)) := by
  let : Algebra (ZMod 2) K := ZMod.algebra K 2
  let V := fun E : K[X] => (monics K v).filter fun y => IsCoprime y E
  let W' := fun E x : K[X] => if IsCoprime x E then W E x else 0
  let ι := fun E x : K[X] => (invRep E x).val
  have eq (E : K[X]) (em : E.Monic) :
      rowSum E η u v α W =
        ∑ y ∈ V E, α E y * ∑ x ∈ monics K u,
          W' E x * residueFTPhase (binaryTraceChar ℝ) E (η * ι E x) (invRep E y).val := by
    rw [rowSum, dite_eq_left em, show V E = (monics K v).filter (fun y => IsCoprime y E) from rfl, sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases hy : IsCoprime y E
    · rw [ite_eq_left hy]
      congr 1
      apply sum_congr rfl
      intro x _
      by_cases hx : IsCoprime x E
      · simp only [W', ite_eq_left hx, phase_product em hx hy, ι]
      · have hx' : ¬ IsCoprime (x*y) E := fun t => hx t.of_mul_left_left
        simp only [W', ite_eq_right hx, rowPhase, dite_eq_right hx', zero_mul, mul_zero]
    · rw [ite_eq_right hy]
      have he (x : K[X]) : ¬ IsCoprime (x*y) E := fun t => hy t.of_mul_left_right
      simp only [rowPhase, dite_eq_right (he _), mul_zero, sum_const_zero]
  have h := reciprocal_bilinear_sum_le (monics K u) S V ι W' α invRep
    (binaryTraceChar ℝ) binary_trace_nontrivial (u := u) (j := j) (T := qK K ^ v)
    (C := C) (B := B) hη
    (fun _ hx => ⟨(mem_monic_layer.mp hx).1.ne_zero, (mem_monic_layer.mp hx).2.le⟩)
    (fun E he => ⟨(hS E he).1,(hS E he).2.le⟩)
    (fun E _ => (card_filter_le _ _).trans (monics_card K v).le)
    (fun E he y hy => hα E he y (mem_filter.mp hy).1)
    (fun E he y hy => by rw [(mem_monic_layer.mp (mem_filter.mp hy).1).2,(hS E he).2]; exact hv)
    (fun E he y hy => invRep_spec (hS E he).1 (mem_filter.mp hy).2)
    (fun E he x hx => by
      by_cases h : IsCoprime x E
      · simpa only [W', ite_eq_left h] using hW E he x hx
      · simpa only [W', ite_eq_right h, abs_zero] using hB)
    (fun E he x _ wh => invRep_spec (hS E he).1 (by
      by_contra h
      exact wh (ite_eq_right h)))
  simp only [monics_card, Nat.cast_pow] at h
  refine le_trans (le_of_eq ?_) h
  exact sum_congr rfl (fun E he => by rw [eq E (hS E he).1])

/-- A uniform envelope for the divisor factor appearing in the fourth
moment. Integer margins are deliberately kept explicit. -/
theorem divisor_budget (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℕ, u ≤ 4*n →
      1 + 2 * (reciprocalDivisorMaximum K u : ℝ) ≤ (qK K : ℝ)^(3*(n/10000)) := by
  filter_upwards [divisor_maximum_eventually K (ε := 1/20000) (by norm_num),
    eventually_ge_atTop 20000] with n hn n₀
  intro u hu
  have hq := qK_cast_ge_two (K := K)
  have hq₁ : 1 ≤ (qK K : ℝ) := by linarith
  let m := n/10000
  have hm : 1 ≤ m := by unfold m; omega
  have hnm : (1/20000:ℝ) * n ≤ m := by
    have : (n:ℝ) ≤ 20000 * m := by exact_mod_cast (show n ≤ 20000*m by unfold m; omega)
    linarith
  have hd : (reciprocalDivisorMaximum K u : ℝ) ≤ (qK K : ℝ)^m :=
    (hn u hu).trans (by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hq₁ hnm)
  have h₁ : 1 ≤ (qK K : ℝ)^m := one_le_pow₀ hq₁
  calc
    _ ≤ (qK K : ℝ)^m * 3 := by linarith
    _ ≤ (qK K : ℝ)^m * (qK K : ℝ)^2 := mul_le_mul_of_nonneg_left
      (by nlinarith) (by positivity)
    _ ≤ _ := by
      rw [←pow_add]
      exact pow_le_pow_right₀ hq₁ (show m + 2 ≤ 3*m by omega)

/-- This algebraic step records both energy terms separately, before
absorbing their common factor. -/
private theorem row_cost {Q B C A D : ℝ} (hq : 1 ≤ Q) (hA : 0 ≤ A) (hD : 0 ≤ D)
    {j u v m : ℕ} (ha : A ≤ Q^j)
    (hd : 1+2*D ≤ Q^(3*m)) (hd₁ : j+1227*m ≤ v+2*u) (hd₂ : 1227*m ≤ v) :
    A^3 * ((Q^v)^3 * C^4 * (Q^j * B^4 *
      (A * (Q^u)^2 * (1+D) + (Q^u)^4 * D))) ≤
      (C * B * Q^(u+v+j-306*m))^4 := by
  have q₀ : 0 < Q := by linarith
  let R := 4*(u+v+j)-1227*m
  have e₁ : 5*j+3*v+2*u ≤ R := by unfold R; omega
  have e₂ : 4*j+3*v+4*u ≤ R := by unfold R; omega
  calc
    _ ≤ (Q^j)^3 * ((Q^v)^3 * C^4 * (Q^j * B^4 *
          (Q^j * (Q^u)^2 * (1+D) + (Q^u)^4 * D))) := by
      gcongr
    _ = (C * B)^4 * (Q^(5*j+3*v+2*u) * (1+D) + Q^(4*j+3*v+4*u) * D) := by
      simp only [pow_add, show 5*j = j*5 by omega, show 3*v = v*3 by omega,
        show 2*u = u*2 by omega, show 4*j = j*4 by omega, show 4*u = u*4 by omega]
      simp only [pow_mul]
      ring
    _ ≤ (C * B)^4 * (Q^R * (1+D) + Q^R * D) := by gcongr
    _ = (C*B)^4 * (Q^R * (1+2*D)) := by ring
    _ ≤ (C*B)^4 * (Q^R * Q^(3*m)) := by gcongr
    _ = _ := by
      rw [←pow_add, mul_pow (C*B) _, ←pow_mul, show R+3*m = (u+v+j-306*m)*4 by unfold R; omega]

/-- Uniform joint saving for the balanced C_h row. In particular the
numerator η can contain h/C; its degree is bounded, not its gcd with E.
Weights may depend freely on E and the inner and outer monic variables
are complete, without a primeness or squarefreeness restriction. -/
theorem balanced_case (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    ∀ᶠ n : ℕ in atTop, ∀ {u v j : ℕ} {η : K[X]} {B C : ℝ}
      (S : Finset K[X]) (α W : K[X] → K[X] → ℝ),
    (∀ E ∈ S, E.Monic ∧ E.natDegree = j) →
    η ≠ 0 → η.natDegree ≤ 2*n →
    499*n ≤ 1000*(u+v) → 1000*(u+v) ≤ 501*n →
    499*n ≤ 1000*j → 1000*j ≤ 501*n →
    u+v ≤ 4*u → u+v ≤ 4*v → 0 ≤ B → 0 ≤ C →
    (∀ E ∈ S, ∀ y ∈ monics K v, |α E y| ≤ C) →
    (∀ E ∈ S, ∀ x ∈ monics K u, |W E x| ≤ B) →
    (∑ E ∈ S, |rowSum E η u v α W|) ≤ C * B * (qK K : ℝ)^(u+v+j-306*(n/10000)) := by
  filter_upwards [divisor_budget K, eventually_ge_atTop 100] with n hn h₀
  intro u v j η B C S α W hS hη hdeg hi hi' hj hj' hu hv hB hC hα hW
  have hcard : (S.card:ℝ) ≤ (qK K:ℝ)^j := by
    exact_mod_cast (card_le_card (show S ⊆ monics K j from fun _ h =>
      mem_monic_layer.mpr (hS _ h))).trans (monics_card K j).le
  have hq : 1 ≤ (qK K:ℝ) := by linarith [qK_cast_ge_two (K := K)]
  have hD := hn (max (4*u) (η.natDegree+3*u)) (by omega)
  have h₄ := row_fourth (u:=u) (v:=v) S α W hS hη (by omega) hB hα hW
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] at h₄
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul, ← pow_mul]
  exact (sum_fourth_le_card_cube_mul_sum_fourth S (fun E => |rowSum E η u v α W|)).trans
    ((mul_le_mul_of_nonneg_left h₄ (by positivity)).trans
      (row_cost (u:=u) (v:=v) hq (by positivity) (by positivity) hcard hD (by omega) (by omega)))
end
end SuperPolyChar2.Part63.S94Corner
