import SuperPolyChar2.Part43bCorrelationBit
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Transcendence of the binary correlation series

The coefficients of the third bit detect two copies of the squarefree
indicator outside a finite prefix. The Chinese remainder theorem and
Dirichlet's theorem isolate one term in a putative relation between
Frobenius iterates. Reduction of a primitive relation then transfers
transcendence to the original integer series.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SuperPolyChar2.ExtensionSeries

open Polynomial PowerSeries SuperPolyChar2.Part43b SuperPolyChar2.Part43e
open scoped Classical

noncomputable section

/-- One progression of primes kills every unwanted offset by a different odd square. -/
private theorem progression (o c : ℕ) (hc : 0 < c) (s : Finset ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : ZMod m, IsUnit a ∧ ∀ p : ℕ, (p : ZMod m) = a →
      ∀ b ∈ s, b ≠ o → ∀ k t : ℕ, Squarefree t → o + c*p ≠ b + 4^k*t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by decide, 1, isUnit_one, by simp⟩
  | @insert b s _ ih =>
    obtain ⟨m, hm, a, ha, old⟩ := ih
    by_cases eq : b = o
    · refine ⟨m, hm, a, ha, ?_⟩
      intro p hp v hv hne
      exact old p hp v ((Finset.mem_insert.mp hv).resolve_left (by grind)) hne
    obtain ⟨r, hr, pr⟩ := Nat.exists_infinite_primes (m + b + o + c + 5)
    have hr0 : 0 < r := pr.pos
    have hlarge (x : ℕ) (hx : 0 < x) (hx' : x < r) : ¬ r ∣ x :=
      fun h => (Nat.le_of_dvd hx h).not_gt hx'
    have co : m.Coprime (r^2) :=
      ((pr.coprime_iff_not_dvd.mpr (hlarge _ hm (by omega))).symm).pow_right _
    have hu (x : ℕ) (hx : 0 < x) (hx' : x < r) : IsUnit (x : ZMod (r^2)) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow pr (by decide : 0 < 2)).mpr (hlarge _ hx hx')
    have hdiff : IsUnit ((b : ZMod (r^2)) - ↑o) := by
      rcases lt_or_gt_of_ne eq with h | h
      · rw [← neg_sub, ← Nat.cast_sub h.le]
        exact (hu _ (by omega) (by omega)).neg
      · rw [← Nat.cast_sub h.le]
        exact hu _ (by omega) (by omega)
    have cu := hu c hc (by omega)
    let v : ZMod (r^2) := (↑(cu.unit⁻¹)) * ((b : ZMod (r^2)) - ↑o)
    have hv : IsUnit v := (cu.unit⁻¹).isUnit.mul hdiff
    let e := ZMod.chineseRemainder co
    refine ⟨m*r^2, by positivity, e.symm (a,v),
      IsUnit.map e.symm (Prod.isUnit_iff.mpr ⟨ha,hv⟩), ?_⟩
    intro p hp w hw hne k t hsf
    have pair := congrArg e hp
    rw [map_natCast, RingEquiv.apply_symm_apply] at pair
    rcases Finset.mem_insert.mp hw with hwb | hw
    · subst w
      have hpv : (p : ZMod (r^2)) = v := congrArg Prod.snd pair
      have hpo : ((o+c*p : ℕ) : ZMod (r^2)) = (b : ZMod (r^2)) := by
        rw [Nat.cast_add, Nat.cast_mul,hpv]
        dsimp [v]
        rw [← mul_assoc, cu.mul_val_inv, one_mul, add_sub_cancel]
      intro ht
      rw [ht, Nat.cast_add, add_eq_left] at hpo
      have hd := (ZMod.natCast_eq_zero_iff _ _).mp hpo
      have hc4 : (r^2).Coprime (4^k) :=
        ((pr.coprime_iff_not_dvd.mpr (hlarge 4 (by decide) (by omega))).pow_left _).pow_right _
      exact Nat.squarefree_iff_prime_squarefree.mp hsf r pr
        (by simpa only [sq] using hc4.dvd_of_dvd_mul_left hd)
    · exact old p (congrArg Prod.fst pair) w hw hne k t hsf

private theorem bit_iff {n : ℕ} (hn : 5 ≤ n) :
    PowerSeries.coeff n correlationBitSeries ≠ 0 ↔
      ∃ r t : ℕ, (r = 1 ∨ r = 2) ∧ Squarefree t ∧ n = r + 4*t := by
  rw [correlationBitSeries_coeff hn, Ne, ZMod.natCast_eq_zero_iff,
    ← even_iff_two_dvd, Nat.not_even_iff_odd, odd_Iq_iff_twice_squarefree (by omega)]
  constructor
  · rintro ⟨t, ht, he⟩
    exact ⟨n-4*t,t,by omega,ht,by omega⟩
  · rintro ⟨r,t,hr,ht,he⟩
    exact ⟨t,ht,by omega⟩

private theorem four_coeff (i n : ℕ) :
    PowerSeries.coeff n (correlationBitSeries ^ (4^i)) =
      if 4^i ∣ n then PowerSeries.coeff (n/4^i) correlationBitSeries else 0 := by
  have he : iterateFrobenius (ZMod 2) 2 (2*i) = RingHom.id _ := by
    ext x
    rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]
  rw [show 4^i = 2^(2*i) by rw [pow_mul]; rfl,
    ← PowerSeries.map_iterateFrobenius_expand 2 (by decide) _ (2*i), he]
  simp [PowerSeries.coeff_expand]

/-- In any finite family of shifted fourth-power dilates one can isolate
the largest dilation and its largest shift. -/
private theorem isolation (I J B : ℕ) (hJB : J ≤ B) :
    ∃ n : ℕ, J ≤ n ∧ PowerSeries.coeff (n-J) (correlationBitSeries^(4^I)) ≠ 0 ∧
       ∀ i j : ℕ, i ≤ I → j ≤ B → (i = I → j ≤ J) →
          PowerSeries.coeff (n-j) (correlationBitSeries^(4^i)) ≠ 0 → i=I ∧ j=J := by
  let o := J + 2*4^I
  let c := 4^(I+1)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨m,hm,a,ha,h⟩ := progression o c hc (Finset.range (B + 2*4^I + 1))
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨p,hp,pr,hpa⟩ := Nat.forall_exists_prime_gt_and_eq_mod ha (B + 5*4^I)
  let n := o+c*p
  have hpn : p ≤ n := by
    have := Nat.le_mul_of_pos_left p hc
    dsimp [n]; omega
  refine ⟨n, by omega, ?_, ?_⟩
  · have he : n-J = 4^I*(2+4*p) := by
      dsimp [n,o,c]
      rw [Nat.add_assoc, Nat.add_sub_cancel_left, pow_succ]
      ring
    rw [four_coeff, he, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by positivity),
      bit_iff (by omega)]
    exact ⟨2,p,Or.inr rfl,pr.squarefree,rfl⟩
  intro i j hi hj hij hn
  rw [four_coeff] at hn
  split_ifs at hn with hd
  · obtain ⟨x,hx⟩ := hd
    have hi4 : 4^i ≤ 4^I := Nat.pow_le_pow_right (by decide) hi
    have hx5 : 5 ≤ x := by
      by_contra! hv
      have := Nat.mul_le_mul hi4 (show x ≤ 5 by omega)
      rw [mul_comm _ 5] at this
      omega
    rw [hx, Nat.mul_div_cancel_left _ (by positivity), bit_iff hx5] at hn
    obtain ⟨r,t,hr,hs,ht⟩ := hn
    have he : n = (j + r*4^i) + 4^(i+1)*t := by
      calc n = j + 4^i*x := by omega
           _ = _ := by rw [ht,pow_succ]; ring
    have hb : j + r*4^i = o := by
      by_contra hne
      apply h p hpa (j + r*4^i) (Finset.mem_range.mpr (by rcases hr with rfl|rfl <;> omega))
        hne (i+1) t hs
      exact he
    rw [hb] at he
    have hct : 4^(i+1)*t = 4^(I+1)*p := by
      exact (Nat.add_left_cancel he).symm
    have hi' : i = I := by
      by_contra hne
      have hdt : 4^(i+1)*4 ∣ 4^(i+1)*t := by
        rw [hct, ← pow_succ]
        exact dvd_mul_of_dvd_left (pow_dvd_pow 4 (by omega)) _
      have h4 : 4 ∣ t := Nat.dvd_of_mul_dvd_mul_left (by positivity) hdt
      exact Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two h4
    specialize hij hi'
    subst i
    dsimp [o] at hb
    have : 0 < 4^I := by positivity
    exact ⟨rfl,by rcases hr with rfl|rfl <;> omega⟩
  · contradiction

/-- There is no additive-polynomial relation even between just the
fourth-power iterates of the extracted series. -/
theorem correlationBitSeries_independent :
    LinearIndependent (ZMod 2)[X] (fun i : ℕ => correlationBitSeries ^ (4^i)) := by
  rw [linearIndependent_iff']
  intro s a ha j hj
  by_contra hne
  let t := s.filter (fun i => a i ≠ 0)
  have ht : t.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,hne⟩⟩
  let I := t.max' ht
  have hI : I ∈ t := Finset.max'_mem _ _
  have haI := Finset.mem_filter.mp hI
  let J := (a I).natDegree
  let B := s.sup (fun i => (a i).natDegree)
  have hB (i : ℕ) (hi : i ∈ s) : (a i).natDegree ≤ B := Finset.le_sup (f := fun i => (a i).natDegree) hi
  obtain ⟨n,hJn,hgn,hu⟩ := isolation I J B (hB I haI.1)
  let g (i k : ℕ) := (a i).coeff k *
    PowerSeries.coeff (n-k) (correlationBitSeries^(4^i))
  have hzero (i : ℕ) (hi : i ∈ s) (k : ℕ) (hg : g i k ≠ 0) : i = I ∧ k = J := by
    obtain ⟨hk,hc⟩ := not_or.mp (mt mul_eq_zero.mpr hg)
    have hd : k ≤ (a i).natDegree := le_of_not_gt (fun h => hk (coeff_eq_zero_of_natDegree_lt h))
    have hit : i ∈ t := Finset.mem_filter.mpr ⟨hi, fun h => hk (by rw [h]; simp)⟩
    exact hu i k (Finset.le_max' _ i hit) (hd.trans (hB i hi))
      (fun h => by rw [h] at hd; exact hd) hc
  have he (i : ℕ) :
      PowerSeries.coeff n ((a i) • correlationBitSeries^(4^i)) =
        ∑ k ∈ Finset.range (n+1), g i k := by
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply', Algebra.algebraMap_self,
      PowerSeries.map_id,id_eq,PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k l => PowerSeries.coeff k (a i : PowerSeries (ZMod 2)) *
          PowerSeries.coeff l (correlationBitSeries^(4^i)))]
    simp only [g,Polynomial.coeff_coe]
  have h := congrArg (PowerSeries.coeff n) ha
  simp only [map_sum,map_zero,he] at h
  rw [Finset.sum_eq_single_of_mem I haI.1 (fun i hi hne =>
    Finset.sum_eq_zero fun k _ => Classical.byContradiction fun hg => hne (hzero i hi k hg).1),
    Finset.sum_eq_single_of_mem J (Finset.mem_range.mpr (by omega))
      (fun k _ hne => Classical.byContradiction fun hg => hne (hzero I haI.1 k hg).2)] at h
  exact mul_ne_zero (show (a I).coeff J ≠ 0 from Polynomial.leadingCoeff_ne_zero.mpr haI.2) hgn h

/-- No appeal to an automata criterion is needed: any algebraic
element becomes integral after multiplication by a nonzero polynomial. -/
theorem correlationBitSeries_transcendental :
    Transcendental (ZMod 2)[X] correlationBitSeries := by
  intro h
  obtain ⟨r,hr,hi⟩ := h.exists_integral_multiple
  let A := Algebra.adjoin (ZMod 2)[X] {r • correlationBitSeries}
  let x : A := ⟨r • correlationBitSeries, Algebra.subset_adjoin (by simp)⟩
  have : Module.Finite (ZMod 2)[X] A :=
    Module.Finite.iff_fg.mpr hi.fg_adjoin_singleton
  apply Module.Finite.not_linearIndependent_of_infinite (R := (ZMod 2)[X])
    (fun i : ℕ => x^(4^i))
  rw [linearIndependent_iff']
  intro s f hf i hit
  have he := congrArg A.val hf
  simp only [map_sum, map_smul, map_pow, map_zero] at he
  change ∑ j ∈ s, f j • (r • correlationBitSeries)^(4^j) = 0 at he
  simp only [_root_.smul_pow,smul_smul] at he
  have hz := (linearIndependent_iff'.mp correlationBitSeries_independent) s
    (fun j => f j * r^(4^j)) he i hit
  exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hr)

private abbrev red : ℤ →+* ZMod 2 := algebraMap ℤ (ZMod 2)
private abbrev redPoly : ℤ[X] →+* (ZMod 2)[X] := Polynomial.mapRingHom red

private theorem red_dvd (P : Polynomial ℤ[X]) (h : P.map redPoly = 0) :
    Polynomial.C (Polynomial.C (2:ℤ)) ∣ P := by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  intro i
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  intro j
  have hi := congrArg (fun Q : Polynomial (ZMod 2)[X] => Q.coeff i) h
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hi
  change (P.coeff i).map red = 0 at hi
  have hj := congrArg (fun q : (ZMod 2)[X] => q.coeff j) hi
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hj
  change (((P.coeff i).coeff j : ℤ) : ZMod 2) = 0 at hj
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hj

/-- Divide out the common power of two using a single nonzero integer coefficient. -/
private theorem primitive_relation (F : PowerSeries ℤ)
    (P : Polynomial ℤ[X]) (i j : ℕ) (hne : (P.coeff i).coeff j ≠ 0)
    (hP : Polynomial.aeval F P = 0) :
    ∃ Q : Polynomial ℤ[X], Q.map redPoly ≠ 0 ∧ Polynomial.aeval F Q = 0 := by
  by_cases h : P.map redPoly = 0
  · obtain ⟨Q, eq⟩ := red_dvd P h
    have hc : (P.coeff i).coeff j = 2 * (Q.coeff i).coeff j := by
      rw [eq,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul]
    have hq : (Q.coeff i).coeff j ≠ 0 := by omega
    have hQ : Polynomial.aeval F Q = 0 := by
      rw [eq,map_mul, Polynomial.aeval_C] at hP
      exact (mul_eq_zero.mp hP).resolve_left (by
        rw [PowerSeries.algebraMap_apply',Algebra.algebraMap_self,PowerSeries.map_id,id_eq]
        norm_num)
    exact primitive_relation F Q i j hq hQ
  · exact ⟨P,h,hP⟩
termination_by ((P.coeff i).coeff j).natAbs
decreasing_by omega

/-- Algebraicity of an integral-coefficient series passes to its reduction. -/
theorem algebraic_mod_two {F : PowerSeries ℤ} (h : IsAlgebraic ℤ[X] F) :
    IsAlgebraic (ZMod 2)[X] (PowerSeries.map (algebraMap ℤ (ZMod 2)) F) := by
  obtain ⟨P,hne,hP⟩ := h
  obtain ⟨i,hi⟩ : ∃ i, P.coeff i ≠ 0 := by
    by_contra! ha
    exact hne (by ext n k; simp [ha])
  obtain ⟨j,hj⟩ : ∃ j, (P.coeff i).coeff j ≠ 0 := by
    by_contra! ha
    exact hi (by ext n; simpa using ha n)
  obtain ⟨Q,hQ,he⟩ := primitive_relation F P i j hj hP
  refine ⟨Q.map redPoly,hQ,?_⟩
  have comm : (algebraMap (ZMod 2)[X] (PowerSeries (ZMod 2))).comp redPoly =
      (PowerSeries.map red).comp (algebraMap ℤ[X] (PowerSeries ℤ)) := by
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply,PowerSeries.algebraMap_apply',Algebra.algebraMap_self,
      PowerSeries.map_id,id_eq]
    exact Polynomial.polynomial_map_coe
  rw [← Polynomial.map_aeval_eq_aeval_map comm,he,map_zero]

/-- Original signed sums, with no normalization. -/
def correlationSeries : PowerSeries ℤ :=
  PowerSeries.mk correlationSum

private def dividedSeries : PowerSeries ℤ :=
  PowerSeries.mk (fun n => correlationSum n / 4)

private theorem four_divided_series :
    (4 : ℤ[X]) • dividedSeries =
      correlationSeries - (PowerSeries.trunc 5 (correlationSeries - (4 : ℤ[X]) • dividedSeries) :
        PowerSeries ℤ) := by
  have hcoeff (n : ℕ) :
      PowerSeries.coeff n ((4 : ℤ[X]) • dividedSeries) = 4 * (correlationSum n / 4) := by
    rw [show (4 : ℤ[X]) = Polynomial.C (4:ℤ) by norm_num, Algebra.smul_def,
        PowerSeries.algebraMap_apply',Algebra.algebraMap_self, PowerSeries.map_id,id_eq,
        Polynomial.coe_C,PowerSeries.coeff_C_mul,dividedSeries,PowerSeries.coeff_mk]
  ext n
  rw [map_sub,Polynomial.coeff_coe,PowerSeries.coeff_trunc,map_sub,hcoeff,
      correlationSeries,PowerSeries.coeff_mk]
  split_ifs with h
  · ring
  · have := correlation_Iq_mod_eight (show 5 ≤ n by omega)
    omega

/-- Transcendence over the polynomial ring is equivalently the
absence of any nonzero bivariate polynomial relation. -/
theorem correlationSeries_transcendental :
    Transcendental ℤ[X] correlationSeries := by
  intro h
  have hdiv : IsAlgebraic ℤ[X] dividedSeries := by
    apply IsAlgebraic.of_smul (y := (4 : ℤ[X]))
      (mem_nonZeroDivisors_iff_ne_zero.mpr (by norm_num))
    rw [four_divided_series]
    apply h.sub
    let P := PowerSeries.trunc 5 (correlationSeries - (4 : ℤ[X]) • dividedSeries)
    simpa only [PowerSeries.algebraMap_apply',Algebra.algebraMap_self,PowerSeries.map_id,id_eq]
      using (isAlgebraic_algebraMap (A := PowerSeries ℤ) P)
  have he : PowerSeries.map red dividedSeries = correlationBitSeries := by
    ext n
    rw [PowerSeries.coeff_map,dividedSeries,correlationBitSeries,PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    rfl
  apply correlationBitSeries_transcendental
  rw [← he]
  exact algebraic_mod_two hdiv

attribute [local instance] Polynomial.algebra

/-- Clearing rational polynomial coefficients through the localization
of the integral polynomial ring. -/
theorem rationalCorrelationSeries_transcendental :
    Transcendental ℚ[X] (PowerSeries.map (algebraMap ℤ ℚ) correlationSeries) := by
  let : IsScalarTower ℤ[X] ℚ[X] (PowerSeries ℚ) := by
    apply IsScalarTower.of_algebraMap_eq
    intro p
    rw [PowerSeries.algebraMap_apply', PowerSeries.algebraMap_apply',
      Algebra.algebraMap_self,PowerSeries.map_id,id_eq,Polynomial.algebraMap_def]
    exact Polynomial.polynomial_map_coe.symm
  let : IsLocalization ((nonZeroDivisors ℤ).map Polynomial.C) ℚ[X] :=
    Polynomial.isLocalization (nonZeroDivisors ℤ) ℚ
  let : Algebra.IsAlgebraic ℤ[X] ℚ[X] :=
    IsLocalization.isAlgebraic ℚ[X] ((nonZeroDivisors ℤ).map Polynomial.C)
  intro h
  have h' := h.restrictScalars ℤ[X]
  apply correlationSeries_transcendental
  apply h'.of_ringHom_of_comp_eq (RingHom.id ℤ[X]) (PowerSeries.map (algebraMap ℤ ℚ))
    Function.surjective_id (PowerSeries.map_injective _ (by exact Int.cast_injective))
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply,PowerSeries.algebraMap_apply',
    Algebra.algebraMap_self,PowerSeries.map_id,id_eq]
  rfl

open scoped RatFunc

private theorem transcendental_over_ratFunc {K : Type} [Field K] {F : PowerSeries K}
    (h : Transcendental K[X] F) :
    Transcendental (RatFunc K) (F : LaurentSeries K) := by
  let : Algebra.IsAlgebraic K[X] (RatFunc K) :=
    IsLocalization.isAlgebraic (RatFunc K) (nonZeroDivisors K[X])
  intro hF
  apply h
  have h' := hF.restrictScalars K[X]
  apply h'.of_ringHom_of_comp_eq (RingHom.id K[X]) (HahnSeries.ofPowerSeries ℤ K)
    Function.surjective_id HahnSeries.ofPowerSeries_injective
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply]
  change algebraMap K[X] (LaurentSeries K) p =
    (HahnSeries.ofPowerSeries ℤ K) (algebraMap K[X] (PowerSeries K) p)
  rw [PowerSeries.algebraMap_apply',Algebra.algebraMap_self, PowerSeries.map_id,id_eq]
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (LaurentSeries K)]
  exact (RatFunc.coe_coe p).symm

/-- The extracted binary series is transcendental over the binary rational function field. -/
theorem bit_transcendental_over_ratFunc :
    Transcendental (RatFunc (ZMod 2)) (correlationBitSeries : LaurentSeries (ZMod 2)) :=
  transcendental_over_ratFunc correlationBitSeries_transcendental

/-- The actual signed correlation series is transcendental over the rational function field. -/
theorem correlation_transcendental_over_ratFunc :
    Transcendental (RatFunc ℚ)
      (PowerSeries.map (algebraMap ℤ ℚ) correlationSeries : LaurentSeries ℚ) :=
  transcendental_over_ratFunc rationalCorrelationSeries_transcendental

end
end SuperPolyChar2.ExtensionSeries
