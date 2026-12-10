import SuperPolyChar2.Part32b1GenLamLocalFactors
import Char2Chowla.Part22a2PowerSumsAndPostShear

/-!
# Uniform target coordinates and complete cubic sums

Reduction at a simple prime identifies the square of the odd Frobenius coordinate
with a unit times the input residue. The cubic estimate uses additive character
orthogonality and the fact that the polar radical has at most four elements.
-/

namespace SuperPolyChar2.Part41c

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a3A SuperPolyChar2.Part32a
open scoped Classical

noncomputable local instance coordBoxFintype {K : Type*} [Field K] [Fintype K] (n : ℕ) :
    Fintype (degreeLT K n) := fintypeDegreeLTK K n

section Residue

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The product rule at a zero of the multiplier, in odd Frobenius coordinates. -/
theorem split1_product_residue_sq {P M : K[X]} [Fact (Irreducible P)] (h : P ∣ M)
    (u : K[X]) :
    (AdjoinRoot.mk P (split1K (M * u))) ^ 2 =
      (AdjoinRoot.mk P (split1K M)) ^ 2 * AdjoinRoot.mk P u := by
  have hzero := (AdjoinRoot.mk_eq_zero (f := P)).mpr h
  rw [← map_pow, ← derivative_eq_split1K_sq, Polynomial.derivative_mul, map_add,
    map_mul, map_mul, hzero, zero_mul, add_zero, derivative_eq_split1K_sq, map_pow]

/-- Every target residue occurs with its exact multiplicity, including an affine offset. -/
theorem card_target_coordinate {P M : K[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (h : P ∣ M) (hsimple : ¬ P ^ 2 ∣ M) {L : ℕ} (hL : P.natDegree ≤ L)
    (offset y : AdjoinRoot P) :
    (univ.filter fun u : degreeLT K L =>
      offset + AdjoinRoot.mk P (split1K (M * u.1)) = y).card =
        qK K ^ (L - P.natDegree) := by
  classical
  let d := AdjoinRoot.mk P (split1K M)
  have hd : d ≠ 0 := dLocalK_ne_zero h hsimple
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective ((y - offset)^2 / d^2)
  let r : degreeLT K P.natDegree := ⟨p %ₘ P, modByMonic_mem_degreeLTK hPm p⟩
  have hset : (univ.filter fun u : degreeLT K L =>
      offset + AdjoinRoot.mk P (split1K (M * u.1)) = y) =
      (univ.filter fun u : degreeLT K L => u.1 %ₘ P = r.1) := by
    ext u
    simp only [mem_filter, mem_univ, true_and]
    have hs := split1_product_residue_sq h u.1
    change _ = d ^ 2 * _ at hs
    constructor
    · intro he
      have he' : AdjoinRoot.mk P (split1K (M * u.1)) = y-offset := by linear_combination he
      rw [he'] at hs
      have hu : AdjoinRoot.mk P u.1 = AdjoinRoot.mk P p := by
        rw [hp, eq_div_iff (pow_ne_zero 2 hd), mul_comm]; exact hs.symm
      exact congrArg (AdjoinRoot.modByMonicHom hPm) hu |> (by
        simpa only [AdjoinRoot.modByMonicHom_mk] using ·)
    · intro he
      have hu : AdjoinRoot.mk P u.1 = ((y-offset)^2 / d^2) := by
        rw [← hp, ← mk_modByMonic_K hPm u.1, ← mk_modByMonic_K hPm p]; exact congrArg _ he
      rw [hu] at hs
      have he' : (AdjoinRoot.mk P (split1K (M * u.1)))^2 = (y-offset)^2 := by
        rw [hs]; field_simp
      have hval := congrArg (sqrtK (K := AdjoinRoot P)) he'
      simp only [sqrtK_sq] at hval
      linear_combination hval
  rw [hset]
  exact card_degreeLTK_modByMonic_eq hPm hL r

/-- A target-box sum is the complete residue-field sum times the cardinality of a fibre. -/
theorem sum_target_coordinate {P M : K[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) (h : P ∣ M) (hsimple : ¬ P ^ 2 ∣ M) {L : ℕ} (hL : P.natDegree ≤ L)
    (offset : AdjoinRoot P) (f : AdjoinRoot P → ℤ) :
    (∑ u : degreeLT K L, f (offset + AdjoinRoot.mk P (split1K (M * u.1)))) =
      (qK K ^ (L - P.natDegree) : ℕ) * ∑ w, f w := by
  classical
  let g (u : degreeLT K L) := offset + AdjoinRoot.mk P (split1K (M * u.1))
  change (∑ u, f (g u)) = _
  rw [← Finset.sum_fiberwise_of_maps_to (t := univ) (g := g) (fun _ _ => mem_univ _)
    (fun u => f (g u)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = ∑ _u ∈ univ.filter (fun u => g u = y), f y := Finset.sum_congr rfl fun u hu =>
      congrArg f (mem_filter.mp hu).2
    _ = _ := by simp [g, card_target_coordinate hPm h hsimple hL offset y]


end Residue

section Cubic

open Char2Chowla.Part22a1 Char2Chowla.Part22a2

/-- The cubic coefficient on a non-pole target coset is a unit. -/
theorem target_cubic_coefficient_ne_zero {E : Type*} [Field E] [Fintype E]
    [CharP E 2] [Module (ZMod 2) E] (V : Submodule (ZMod 2) E)
    {x d : E} (hx : x ∉ V) (hd : d ≠ 0) :
    (∑ v ∈ subspaceFinset V, (x + v)⁻¹) / d ^ 2 ≠ 0 := by
  rw [sum_inv_subspace_coset V hx]
  exact div_ne_zero (div_ne_zero (subspaceCoeffs_zero_ne_zero V)
    (fun h => hx ((subspacePoly_eval_eq_zero_iff V x).mp h))) (pow_ne_zero 2 hd)

/-- The radical of the trace cubic is contained in zero and the roots of a cubic. -/
theorem card_cubic_radical_le_four {E : Type*} [Field E] [Fintype E] [CharP E 2]
    {a : E} (ha : a ≠ 0) :
    (univ.filter fun u : E => a * u ^ 2 + sqrtK (a * u) = 0).card ≤ 4 := by
  classical
  let roots := univ.filter (fun u : E => a * u^3 + 0 * u^2 = 1)
  have hs : (univ.filter fun u : E => a * u ^ 2 + sqrtK (a * u) = 0) ⊆
      insert 0 roots := by
    intro u hu
    by_cases hu0 : u = 0
    · simp [hu0]
    have he := add_eq_zero_iff_eq_K.mp (mem_filter.mp hu).2
    have h2 := congrArg (fun z : E => z^2) he
    change (a * u^2)^2 = (sqrtK (a*u))^2 at h2
    rw [sq_sqrtK] at h2
    apply mem_insert_of_mem
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    simp only [zero_mul, add_zero]
    apply mul_left_cancel₀ (mul_ne_zero ha hu0)
    rw [mul_one]
    linear_combination h2
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by
    have hr := Char2Chowla.Part2.card_cubic_roots_le_three a 0 1 ha
    change roots.card ≤ 3 at hr
    omega))

/-- One exact Weyl square followed by finite-field character orthogonality.
The quadratic and linear lower-order coefficients are unrestricted. -/
theorem complete_cubic_sum_sq_le {E : Type*} [Field E] [Fintype E] [CharP E 2]
    (tr : E →+ ZMod 2) (htrace : ∃ z, tr z ≠ 0) (hFrob : ∀ z, tr (z ^ 2) = tr z)
    {a : E} (ha : a ≠ 0) (b c e : E) :
    (∑ w : E, Char2Chowla.Part2.signZ2 (tr (a*w^3+b*w^2+c*w+e))) ^ 2 ≤
      4 * (Fintype.card E : ℤ) := by
  classical
  let p (w : E) := a*w^3+b*w^2+c*w+e
  let f (w : E) := Char2Chowla.Part2.signZ2 (tr (p w))
  let g (u : E) := a*u^3+b*u^2+c*u
  let l (u : E) := a*u^2+sqrtK (a*u)
  have hdiff (w u : E) : p (w+u) + p w = g u + (a*u^2)*w+(a*u)*w^2 := by
    dsimp [p,g]
    linear_combination (a*w^3+b*w^2+c*w+e+a*w^2*u+a*w*u^2+b*w*u) * two_eq_zero_K (K := E)
  have hlin (u w : E) : tr ((a*u)*w^2) = tr (sqrtK (a*u)*w) := by
    rw [← hFrob (sqrtK (a*u)*w),mul_pow,sq_sqrtK]
  have hchar (w u : E) : f (w+u)*f w =
      Char2Chowla.Part2.signZ2 (tr (g u)) * Char2Chowla.Part2.signZ2 (tr (l u*w)) := by
    dsimp only [f,l]
    rw [← Char2Chowla.Part2.signZ2_add, ← map_add, hdiff,
      ← Char2Chowla.Part2.signZ2_add, add_mul, map_add, map_add, map_add, hlin, map_add]
    congr 1
    simp only [map_add]
    abel
  have hcorr : (∑ x, f x)^2 = ∑ u, ∑ w, f (w+u)*f w := by
    rw [Finset.sum_comm, sq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [← Finset.sum_mul]
    congr 1
    exact (Fintype.sum_equiv (Equiv.addLeft w) (fun u => f (w+u)) f (fun _ => rfl)).symm
  change (∑ x, f x)^2 ≤ _
  rw [hcorr]
  calc
    ∑ u, ∑ w, f (w+u)*f w ≤
        ∑ u : E, (if l u = 0 then (Fintype.card E : ℤ) else 0) := by
      apply Finset.sum_le_sum
      intro u _
      simp only [hchar, ← Finset.mul_sum, Char2Chowla.Part2.sum_signZ2_mul tr htrace]
      by_cases hu : l u = 0
      · simp only [hu, ite_true]
        apply mul_le_of_le_one_left (by positivity)
        exact le_trans (le_abs_self _) (Char2Chowla.Part2.abs_signZ2 _).le
      · simp [hu]
    _ = ((univ.filter fun u : E => l u = 0).card : ℤ) * Fintype.card E := by
      rw [← Finset.sum_filter]; simp
    _ ≤ 4 * (Fintype.card E : ℤ) := by
      gcongr
      exact_mod_cast card_cubic_radical_le_four ha

/-- The target residue field with the trace used by the local Möbius formula. -/
theorem target_trace_cubic_sum_sq_le {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {P : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hPm : P.Monic) {a : AdjoinRoot P} (ha : a ≠ 0) (b c e : AdjoinRoot P) :
    (∑ w : AdjoinRoot P, Char2Chowla.Part1.signZ2 (trEF2 P (a*w^3+b*w^2+c*w+e))) ^ 2 ≤
      4 * (Fintype.card (AdjoinRoot P) : ℤ) :=
  complete_cubic_sum_sq_le (trEF2 P) (trEF2_ne_zero P hPm) (trEF2_sq P hPm) ha b c e


/-- A product of translated local cubic numerators on one non-pole coset.
The numerator shifts need not be linear in the pole labels. -/
theorem translated_target_product_sq_le {E : Type*} [Field E] [Fintype E]
    [CharP E 2] [Module (ZMod 2) E] (tr : E →+ ZMod 2)
    (htrace : ∃ z, tr z ≠ 0) (hFrob : ∀ z, tr (z^2) = tr z)
    (V : Submodule (ZMod 2) E) {η d : E} (hη : η ∉ V) (hd : d ≠ 0)
    (offset : E → E) :
    (∑ w : E, ∏ v ∈ subspaceFinset V, Char2Chowla.Part1.signZ2
      (tr ((w + offset v)^3 / (d^2 * (η+v)))))^2 ≤ 4 * (Fintype.card E : ℤ) := by
  classical
  let s := subspaceFinset V
  let c (v : E) := (η+v)⁻¹ / d^2
  have hc : (∑ v ∈ s, c v) ≠ 0 := by
    dsimp only [c,s]
    rw [← Finset.sum_div]
    exact target_cubic_coefficient_ne_zero V hη hd
  have hphase (w : E) : (∏ v ∈ s, Char2Chowla.Part1.signZ2
      (tr ((w + offset v)^3 / (d^2 * (η+v))))) =
      Char2Chowla.Part2.signZ2 (tr ((∑ v ∈ s, c v)*w^3 +
        (∑ v ∈ s, 3*c v*offset v)*w^2 + (∑ v ∈ s, 3*c v*(offset v)^2)*w +
        ∑ v ∈ s, c v*(offset v)^3)) := by
    rw [prod_signZ2_K, ← map_sum]
    change Char2Chowla.Part1.signZ2 _ = Char2Chowla.Part1.signZ2 _
    congr 2
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    dsimp only [c]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  change (∑ w : E, ∏ v ∈ s, _) ^ 2 ≤ _
  simp_rw [hphase]
  exact complete_cubic_sum_sq_le tr htrace hFrob hc _ _ _


/-- Full polynomial-box closure. On pole cosets the local product vanishes;
off the poles the complete cubic estimate applies after an exactly uniform change of variable.
The denominator is the simple-prime coordinate of the conductor D. -/
theorem polynomial_box_target_sq_le {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {P M D : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    [Module (ZMod 2) (AdjoinRoot P)] (hPm : P.Monic)
    (hM : P ∣ M) (hM2 : ¬ P^2 ∣ M) (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D)
    {L : ℕ} (hL : P.natDegree ≤ L) (V : Submodule (ZMod 2) (AdjoinRoot P))
    (η offset : AdjoinRoot P) (b : AdjoinRoot P → AdjoinRoot P) :
    (∑ u : degreeLT K L,
      ∏ v ∈ subspaceFinset V, if η + v = 0 then 0 else Char2Chowla.Part1.signZ2
        (trEF2 P ((offset + AdjoinRoot.mk P (split1K (M * u.1)) + b v)^3 /
          (dLocalK P D ^ 2 * (η+v))))) ^ 2 ≤
      (qK K ^ (L-P.natDegree) : ℕ)^2 * (4 * (qK K ^ P.natDegree : ℕ) : ℤ) := by
  classical
  let d := dLocalK P D
  let f (w : AdjoinRoot P) : ℤ := ∏ v ∈ subspaceFinset V, if η+v=0 then 0 else
    Char2Chowla.Part1.signZ2 (trEF2 P ((w+b v)^3 / (d^2*(η+v))))
  change (∑ u : degreeLT K L, f (offset + AdjoinRoot.mk P (split1K (M*u.1))))^2 ≤ _
  rw [sum_target_coordinate hPm hM hM2 hL offset f, mul_pow]
  by_cases hη : η ∈ V
  · have hf : ∀ w, f w = 0 := by
      intro w
      apply Finset.prod_eq_zero ((mem_subspaceFinset V η).mpr hη)
      simp only [add_self_K, ite_true]
    simp only [hf, Finset.sum_const_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity
  · have hf (w : AdjoinRoot P) : f w = ∏ v ∈ subspaceFinset V,
        Char2Chowla.Part1.signZ2 (trEF2 P ((w+b v)^3 / (d^2*(η+v)))) := by
      apply Finset.prod_congr rfl
      intro v hv
      have hne : η + v ≠ 0 := fun he =>
        hη (add_eq_zero_iff_eq_K.mp he ▸ (mem_subspaceFinset V v).mp hv)
      simp only [hne, ite_false]
    simp_rw [hf]
    have H := translated_target_product_sq_le (trEF2 P) (trEF2_ne_zero P hPm)
      (trEF2_sq P hPm) V hη (dLocalK_ne_zero hD hD2) b
    rw [card_adjoinRootK] at H
    exact mul_le_mul_of_nonneg_left H (sq_nonneg _)


/-- Independent binary cube directions reindex the product by their image subspace.
The second coordinate of each corner may be arbitrary. -/
theorem prod_independent_poles {H E A : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Fintype H] [Field E] [CharP E 2] [Fintype E] [Module (ZMod 2) E] [CommMonoid A]
    (l : H →ₗ[ZMod 2] E) (hl : Function.Injective l) (b : H → E) (f : E → E → A) :
    ∏ h : H, f (l h) (b h) =
      ∏ v ∈ subspaceFinset l.range, f v (Function.extend l b (fun _ => 0) v) := by
  classical
  apply Finset.prod_bij (fun h _ => l h)
  · intro h _
    exact (mem_subspaceFinset l.range _).mpr ⟨h, rfl⟩
  · intro x _ y _ hxy
    exact hl hxy
  · intro v hv
    obtain ⟨h,rfl⟩ := (mem_subspaceFinset l.range v).mp hv
    exact ⟨h, mem_univ _, rfl⟩
  · intro h _
    rw [hl.extend_apply]

/-- Probability normalization of the exact target-box square bound. -/
theorem normalized_target_bound {q L T : ℕ} (hq : 0 < q) (hT : T ≤ L) {s : ℤ}
    (h : s^2 ≤ (q^(L-T) : ℕ)^2 * (4 * (q^T : ℕ) : ℤ)) :
    |(s : ℝ) / (q:ℝ)^L| ≤ 2 / Real.sqrt ((q:ℝ)^T) := by
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hpow : (0:ℝ) < (q:ℝ)^T := pow_pos hqr _
  have hsqrt := Real.sq_sqrt (le_of_lt hpow)
  have hsqrtpos := Real.sqrt_pos_of_pos hpow
  have hreal : (s:ℝ)^2 ≤ ((q:ℝ)^(L-T))^2*(4*(q:ℝ)^T) := by exact_mod_cast h
  have hleaf : |(s:ℝ)| ≤ (q:ℝ)^(L-T)*2*Real.sqrt ((q:ℝ)^T) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_abs]
    calc
      _ ≤ _ := hreal
      _ = _ := by rw [mul_pow, hsqrt]; ring
  rw [abs_div, abs_of_pos (pow_pos hqr _), div_le_div_iff₀ (pow_pos hqr _) hsqrtpos]
  calc
    _ ≤ ((q:ℝ)^(L-T)*2*Real.sqrt ((q:ℝ)^T))*Real.sqrt ((q:ℝ)^T) :=
      mul_le_mul_of_nonneg_right hleaf hsqrtpos.le
    _ = _ := by
      have hp : (q:ℝ)^L = (q:ℝ)^(L-T)*(q:ℝ)^T := by
        rw [← pow_add, Nat.sub_add_cancel hT]
      rw [mul_assoc (a := (q:ℝ)^(L-T)*2), ← sq, hsqrt, hp]
      ring


/-- The original simple-prime phase on a polynomial coset: the denominator is frozen
and the numerator changes by the common odd coordinate at every corner. -/
theorem target_local_factor_on_coset {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {P M : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hM : P ∣ M) (D C u : K[X]) :
    (if P ∣ C+M*u then (0:ℤ) else Char2Chowla.Part1.signZ2
        (localPhiSimpleK P D (split0K (C+M*u)) (split1K (C+M*u)))) =
      if etaLocalK P C = 0 then 0 else Char2Chowla.Part1.signZ2
        (trEF2 P ((sigmaRootK P * dLocalK P D + AdjoinRoot.mk P (split1K (M*u)) +
          AdjoinRoot.mk P (split1K C))^3 / (dLocalK P D ^ 2 * etaLocalK P C))) := by
  have hzero := (AdjoinRoot.mk_eq_zero (f := P)).mpr hM
  have hres : AdjoinRoot.mk P (C+M*u) = AdjoinRoot.mk P C := by
    rw [map_add, map_mul, hzero, zero_mul, add_zero]
  have hη : etaLocalK P (C+M*u) = etaLocalK P C := by
    have hh : (etaLocalK P (C+M*u))^2 = (etaLocalK P C)^2 := by
      simpa only [etaLocalK_sq] using hres
    simpa only [sqrtK_sq] using congrArg (sqrtK (K := AdjoinRoot P)) hh
  have hm : P ∣ C+M*u ↔ etaLocalK P C = 0 := by
    rw [← AdjoinRoot.mk_eq_zero, hres, ← etaLocalK_sq, sq_eq_zero_iff]
  simp only [hm]
  split_ifs with he
  · rfl
  · unfold localPhiSimpleK
    change Char2Chowla.Part1.signZ2 (trEF2 P
      ((_ + _)^3/(dLocalK P D^2*etaLocalK P (C+M*u)))) = _
    rw [hη, split1K_add, map_add]
    congr 4
    ring

/-- The complete bound for actual translated local Möbius phases whenever their pole
directions form an injective binary linear image. -/
theorem local_phase_box_sq_le {K H : Type*} [Field K] [Fintype K] [CharP K 2]
    [AddCommGroup H] [Module (ZMod 2) H] [Fintype H]
    {P M D : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    [Module (ZMod 2) (AdjoinRoot P)] (hPm : P.Monic)
    (hM : P ∣ M) (hM2 : ¬ P^2 ∣ M) (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D)
    {L : ℕ} (hL : P.natDegree ≤ L) (C : H → K[X]) (η : AdjoinRoot P)
    (l : H →ₗ[ZMod 2] AdjoinRoot P) (hl : Function.Injective l)
    (hpoles : ∀ v, etaLocalK P (C v) = η+l v) :
    (∑ u : degreeLT K L, ∏ v : H,
      if P ∣ C v + M*u.1 then 0 else Char2Chowla.Part1.signZ2
        (localPhiSimpleK P D (split0K (C v + M*u.1)) (split1K (C v + M*u.1))))^2 ≤
      (qK K ^ (L-P.natDegree) : ℕ)^2 * (4 * (qK K ^ P.natDegree : ℕ) : ℤ) := by
  classical
  let b (v : H) := AdjoinRoot.mk P (split1K (C v))
  let off := sigmaRootK P * dLocalK P D
  let phase (u : degreeLT K L) (v z : AdjoinRoot P) : ℤ :=
    if η+v=0 then 0 else Char2Chowla.Part1.signZ2
      (trEF2 P ((off+AdjoinRoot.mk P (split1K (M*u.1))+z)^3 / (dLocalK P D^2*(η+v))))
  simp_rw [target_local_factor_on_coset hM, hpoles]
  change (∑ u, ∏ v, phase u (l v) (b v)) ^ 2 ≤ _
  simp_rw [prod_independent_poles l hl b (phase _)]
  exact polynomial_box_target_sq_le hPm hM hM2 hD hD2 hL l.range η off _


private theorem cubeBitCases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl

private def cubeBitEquiv : ZMod 2 ≃ Bool where
  toFun z := decide (z ≠ 0)
  invFun b := if b then 1 else 0
  left_inv z := by rcases cubeBitCases z with rfl | rfl <;> simp
  right_inv b := by cases b <;> simp

private theorem poleBitSum {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {P : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    [Module (ZMod 2) (AdjoinRoot P)] (ds : List (K[X] × K[X]))
    (z : Fin ds.length → ZMod 2) :
    poleCoordK P (bitShiftSum ds (fun i => cubeBitEquiv (z i))) =
      Fintype.linearCombination (ZMod 2) (fun i : Fin ds.length => poleCoordK P ds[i]) z := by
  classical
  let A : (K[X] × K[X]) →+ AdjoinRoot P := {
    toFun := poleCoordK P
    map_zero' := by simp [poleCoordK]
    map_add' := poleCoordK_add P }
  change A (∑ i : Fin ds.length, if cubeBitEquiv (z i) then ds[i] else 0) = _
  rw [map_sum, Fintype.linearCombination_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases cubeBitCases (z i) with hz | hz
  · simp [hz, cubeBitEquiv]
  · simp [hz, cubeBitEquiv, A]

/-- The archived local character with any singleton shift agrees with its true
pole mask and its translated local cubic. -/
theorem chiMultiPK_singleton_poly {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {P : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [fE : Fintype (AdjoinRoot P)]
    (D s : K[X]) (x : K[X] × K[X]) :
    chiMultiPK D {s} P x =
      if P ∣ frobNormMapK x + s then 0 else
        Char2Chowla.Part1.signZ2 (localPhiSimpleK P D
          (split0K (frobNormMapK x + s)) (split1K (frobNormMapK x + s))) := by
  classical
  have he := Subsingleton.elim fE (fintypeAdjoinRootK P)
  cases he
  simp only [chiMultiPK, dite_eq_left (Fact.out : Irreducible P), chiMultiPKaux,
    poleCoordK_mem_poleSetK_iff, Finset.mem_singleton, exists_eq_left,
    Finset.sum_singleton, split0K_add, split1K_add]
  have h0 := congrArg Prod.fst (splitPairK_frobNormMapK x)
  have h1 := congrArg Prod.snd (splitPairK_frobNormMapK x)
  change split0K (frobNormMapK x) = x.1 at h0
  change split1K (frobNormMapK x) = x.2 at h1
  rw [h0,h1]

/-- The upstream physical iterated difference itself on a polynomial target box.
Independent local pole steps are the only nondegeneracy needed. -/
theorem deltaList_chiMultiPK_singleton_box_sq_le {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {P M D : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    [Module (ZMod 2) (AdjoinRoot P)] (hPm : P.Monic)
    (hM : P ∣ M) (hM2 : ¬ P^2 ∣ M) (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D)
    {L : ℕ} (hL : P.natDegree ≤ L) (ds : List (K[X] × K[X])) (W s : K[X])
    (hind : LinearIndependent (ZMod 2) (fun i : Fin ds.length => poleCoordK P ds[i])) :
    (∑ u : degreeLT K L, deltaList ds (chiMultiPK D {s} P) (splitPairK (W+M*u.1)))^2 ≤
      (qK K ^ (L-P.natDegree) : ℕ)^2 * (4 * (qK K ^ P.natDegree : ℕ) : ℤ) := by
  classical
  let e : (Fin ds.length → ZMod 2) ≃ (Fin ds.length → Bool) := Equiv.piCongrRight (fun _ => cubeBitEquiv)
  let v (i : Fin ds.length) := poleCoordK P ds[i]
  let l := Fintype.linearCombination (ZMod 2) v
  let C (z : Fin ds.length → ZMod 2) := W+s+frobNormMapK (bitShiftSum ds (e z))
  let η := etaLocalK P (W+s)
  have hpoles z : etaLocalK P (C z) = η + l z := by
    change poleCoordK P (splitPairK ((W+s)+frobNormMapK (bitShiftSum ds (e z)))) = _
    rw [splitPairK_add, splitPairK_frobNormMapK, poleCoordK_add]
    rw [show poleCoordK P (bitShiftSum ds (e z)) = l z from poleBitSum ds z]
    rfl
  have hpoint (u : degreeLT K L) : deltaList ds (chiMultiPK D {s} P) (splitPairK (W+M*u.1)) =
      ∏ z, if P ∣ C z + M*u.1 then 0 else Char2Chowla.Part1.signZ2 (localPhiSimpleK P D
        (split0K (C z + M*u.1)) (split1K (C z + M*u.1))) := by
    rw [deltaList_eq_prod_bits]
    symm
    apply Fintype.prod_equiv e
    intro z
    rw [chiMultiPK_singleton_poly, frobNormMapK_add, frobNormMapK_splitPairK]
    rw [show W+M*u.1+frobNormMapK (bitShiftSum ds (e z))+s = C z + M*u.1 by dsimp [C]; ring]
  simp_rw [hpoint]
  exact local_phase_box_sq_le hPm hM hM2 hD hD2 hL C η l hind.fintypeLinearCombination_injective hpoles


/-- The physical general-slope target from the upstream fibre engine, already
normalized over the residual polynomial box. -/
theorem deltaList_genLam_singleton_target_bound {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {P D : K[X]} [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    [Module (ZMod 2) (AdjoinRoot P)] (hPm : P.Monic) (Λ R : K[X]) (hunit : ¬ P ∣ Λ*R)
    (hD : P ∣ D) (hD2 : ¬ P^2 ∣ D) {L : ℕ} (hL : P.natDegree ≤ L)
    (ds : List (K[X] × K[X])) (c_aff : K[X] × K[X]) (W s : K[X])
    (hind : LinearIndependent (ZMod 2)
      (fun i : Fin ds.length => SuperPolyChar2.Part32b.genLamPoleCoordK P Λ ds[i])) :
    |((∑ u : degreeLT K L, deltaList ds (SuperPolyChar2.Part32b.chiMultiPK_genLam Λ c_aff D {s} P)
      (splitPairK (W + (R*P)*u.1)) : ℤ) : ℝ) / (qK K:ℝ)^L| ≤
      2 / Real.sqrt ((qK K:ℝ)^P.natDegree) := by
  classical
  let m := (Λ*R)*P
  let ds' := ds.map (SuperPolyChar2.Part32b.genLamLinearK Λ)
  have hm : P ∣ m := dvd_mul_left _ _
  have hm2 : ¬ P^2 ∣ m := by
    intro hd
    apply hunit
    exact (mul_dvd_mul_iff_left hPm.ne_zero).mp (by simpa [m,pow_two,mul_comm] using hd)
  have hdir : LinearIndependent (ZMod 2)
      (fun i : Fin ds'.length => poleCoordK P ds'[i]) := by
    have hs : ds'.length = ds.length := List.length_map _
    let e := finCongr hs
    have hh := hind.comp e e.injective
    convert hh using 1
    funext i
    simp [ds',e,SuperPolyChar2.Part32b.genLamPoleCoordK]
  have hbox (u : degreeLT K L) : SuperPolyChar2.Part32b.genLamAffineK Λ c_aff
        (splitPairK (W+(R*P)*u.1)) = splitPairK ((Λ*W+frobNormMapK c_aff)+m*u.1) := by
    apply frobNormMapK_injective
    rw [SuperPolyChar2.Part32b.frobNormMapK_genLamAffineK, frobNormMapK_splitPairK,
      frobNormMapK_splitPairK]
    dsimp [m]
    ring
  have hpoint (u : degreeLT K L) : deltaList ds
        (SuperPolyChar2.Part32b.chiMultiPK_genLam Λ c_aff D {s} P) (splitPairK (W+(R*P)*u.1)) =
        deltaList ds' (chiMultiPK D {s} P) (splitPairK ((Λ*W+frobNormMapK c_aff)+m*u.1)) := by
    change deltaList ds (fun y => chiMultiPK D {s} P (SuperPolyChar2.Part32b.genLamAffineK Λ c_aff y)) _ = _
    rw [SuperPolyChar2.Part32b.deltaList_comp_genLamAffineK,hbox]
  apply normalized_target_bound (q := qK K) Fintype.card_pos hL
  simp_rw [hpoint]
  exact deltaList_chiMultiPK_singleton_box_sq_le hPm hm hm2 hD hD2 hL ds' _ s hdir


end Cubic

end SuperPolyChar2.Part41c
