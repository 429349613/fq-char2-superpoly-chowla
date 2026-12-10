import SuperPolyChar2.Part32d1bAxisVdCMaster
import SuperPolyChar2.Part39bWitnessCRT

/-! # Single-axis estimates with a divisor witness -/

namespace SuperPolyChar2.Part39c

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A Char2Chowla.Part27b1A Char2Chowla.Part27b1
open Char2Chowla.Part27b2A Char2Chowla.Part27b2C Char2Chowla.Part27b2D
open Char2Chowla.Part29c1
open SuperPolyChar2.Part32a SuperPolyChar2.Part32b SuperPolyChar2.Part32c
open SuperPolyChar2.Part32d
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (degreeLT F n) := fintypeDegreeLTK F n

/-- A prime above the cofactor budget and below the roughness threshold rules out
the tiny-cofactor rough event. -/
theorem not_rough_of_marker {F : Type*} [Field F] {D P : F[X]} {W y : ℕ}
    (hD : D ≠ 0) (hPm : P.Monic) (hPi : Irreducible P) (hPD : P ∣ D)
    (hlo : W < P.natDegree) (hhi : P.natDegree < y) :
    ¬ isRoughEventK W y D := by
  intro ⟨A, hAm, hAD, hAW, hrough⟩
  have hprod : A * (D /ₘ A) = D := by
    have he := Polynomial.modByMonic_add_div D A
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hAm).mpr hAD, zero_add] at he
  have hq0 : D /ₘ A ≠ 0 := fun hz => hD (by rw [← hprod, hz, mul_zero])
  have hp : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi
  have hPA : ¬ P ∣ A := fun hd => (not_le_of_gt hlo)
    ((Polynomial.natDegree_le_of_dvd hd hAm.ne_zero).trans hAW)
  have hpq := (hp.dvd_or_dvd (hprod.symm ▸ hPD)).resolve_left hPA
  exact (not_le_of_gt hhi) (hrough P ((mem_irredSuppK_iff hq0).mpr ⟨hPm, hPi, hpq⟩))

/-- A function of the axis conductors is constant on its axis. -/
theorem conductor_weight_invariant {k n m : ℕ} (π : K[X])
    (hdeg : π.natDegree + 2 * m ≤ n + 1) (h : Fin k → K[X])
    (W : (Fin k → K[X]) → ℝ) (x v : degreeLT K n) (hv : v ∈ axisSubgroupK π hdeg) :
    W (fun i => axisD π ((monicOfDegLT (K := K) n (x + v)).1 + h i)) =
      W (fun i => axisD π ((monicOfDegLT (K := K) n x).1 + h i)) := by
  obtain ⟨z, rfl⟩ := hv
  apply congrArg W
  funext i
  rw [monicOfDegLT_add]
  change axisD π ((monicOfDegLT (K := K) n x).1 + π * z.1 ^ 2 + h i) = _
  rw [add_right_comm, axisD_add_pi_mul_sq]

/-- Degree separation of the shifts excludes a large shared prime on an undifferenced axis. -/
theorem no_cross_empty {k n J H : ℕ} {π : K[X]} (hπm : π.Monic) (hπi : Irreducible π)
    (h : Fin k → K[X]) (hinj : Function.Injective h) (hh : ∀ i, (h i).natDegree ≤ H)
    (hH : H < π.natDegree) (hJ : π.natDegree + H ≤ J) (x : degreeLT K n) :
    ¬ hasCrossCollK (j := 0) π h J [] rfl x := by
  rintro ⟨r, s, hne, P, _, _, hPJ, hPr, hPs⟩
  have hi : r.2 ≠ s.2 := fun he => hne (Prod.ext (Subsingleton.elim _ _) he)
  simp only [bitShiftSum, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hPr hPs
  let g := h r.2 + h s.2
  have hg : g ≠ 0 := fun hz => hi (hinj (add_eq_zero_iff_eq_polyK.mp hz))
  have hgH : g.natDegree ≤ H := (Polynomial.natDegree_add_le _ _).trans (max_le (hh _) (hh _))
  have hg0 : axisD π g ≠ 0 := by
    intro hz
    have hs := axis_frob_identity π g
    rw [hz] at hs
    have he : π * g = (axisE π g) ^ 2 := by simpa using hs
    have hp : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπi
    obtain ⟨z, hZ⟩ := hp.dvd_of_dvd_pow ⟨g, he.symm⟩
    have hdiv : π ∣ g := ⟨z^2, mul_left_cancel₀ hπm.ne_zero (by rw [he, hZ]; ring)⟩
    exact (not_le_of_gt hH) ((Polynomial.natDegree_le_of_dvd hdiv hg).trans hgH)
  have hPg : P ∣ axisD π g := by
    have he : axisD π g = axisD π ((monicOfDegLT (K := K) n x).1 + h r.2) +
        axisD π ((monicOfDegLT (K := K) n x).1 + h s.2) := by
      rw [← axisD_add]
      congr 1
      dsimp [g]
      rw [show (monicOfDegLT (K := K) n x).1 + h r.2 + ((monicOfDegLT (K := K) n x).1 + h s.2) =
        ((monicOfDegLT (K := K) n x).1 + (monicOfDegLT (K := K) n x).1) + (h r.2 + h s.2) by ring,
        add_self_polyK, zero_add]
    rw [he]
    exact dvd_add hPr hPs
  exact (not_le_of_gt hPJ) ((Polynomial.natDegree_le_of_dvd hPg hg0).trans
    ((axisD_natDegree_le (le_refl π.natDegree) hgH).trans hJ))

/-- Normalized average over a translate of a finite subgroup. -/
noncomputable def fibreMean {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : AddSubgroup G) (f : G → ℝ) (x : G) : ℝ :=
  (1 / (subgroupCard S : ℝ)) * ∑ v ∈ univ.filter (· ∈ S), f (x + v)

/-- An invariant weight can be pulled through the conditional average. -/
theorem sum_weighted_fibreMean {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : AddSubgroup G) (f W : G → ℝ)
    (hinv : ∀ x v, v ∈ S → W (x + v) = W x) :
    (∑ x, W x * fibreMean S f x) = ∑ x, W x * f x := by
  classical
  have hs : (0 : ℝ) < (subgroupCard S : ℝ) := by exact_mod_cast subgroupCard_pos S
  unfold fibreMean
  calc
    _ = (1 / (subgroupCard S : ℝ)) *
        ∑ x, ∑ v ∈ univ.filter (· ∈ S), W x * f (x + v) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [← Finset.mul_sum]; ring
    _ = (1 / (subgroupCard S : ℝ)) *
        ∑ v ∈ univ.filter (· ∈ S), ∑ x, W (x + v) * f (x + v) := by
          rw [Finset.sum_comm]; congr 1
          exact Finset.sum_congr rfl (fun v hv => Finset.sum_congr rfl
            (fun x _ => by rw [hinv x v (Finset.mem_filter.mp hv).2]))
    _ = _ := by
      simp_rw [show ∀ v : G, (∑ x, W (x + v) * f (x + v)) = ∑ x, W x * f x from
        fun v => Equiv.sum_comp (Equiv.addRight v) (fun x => W x * f x)]
      rw [Finset.sum_const, nsmul_eq_mul]
      change (1 / (subgroupCard S : ℝ)) * ((subgroupCard S : ℝ) * _) = _
      rw [← mul_assoc, one_div_mul_cancel hs.ne', one_mul]

/-- The absolute value of a subgroup average of a 1-bounded integrand is at most one. -/
theorem abs_fibreMean_le_one {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : AddSubgroup G) (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) (x : G) :
    |fibreMean S f x| ≤ 1 := by
  have hs : (0 : ℝ) < (subgroupCard S : ℝ) := by exact_mod_cast subgroupCard_pos S
  unfold fibreMean
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hs)]
  calc _ ≤ (1 / (subgroupCard S : ℝ)) * ∑ _v ∈ univ.filter (· ∈ S), (1 : ℝ) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun _ _ => hf _))) (by positivity)
    _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact one_div_mul_cancel hs.ne'

/-- The explicit budgets needed by the existing good-fibre theorem at depth zero. -/
structure FibreBudget (K : Type*) [Fintype K] (k n r d m H J D W y a e : ℕ) : Prop where
  k_pos : 1 ≤ k
  odd : n + r = 2*d + 1
  split : d + m = n
  m_large : 48 ≤ m
  J_pos : 1 ≤ J
  r_le : r ≤ J
  remainder : (m+1)/2 + H + D + 1 ≤ m
  slack : 2*d + 6*J < 3*m
  quarter : J ≤ m/4
  cofactor : r+J ≤ W
  y_le : y ≤ m/2 - J
  y_hi : y ≤ m-J
  bad_modulus : r + k*(H+D) ≤ m/2
  packing : 2*k*d < (4*k+1)*(m-J+1)
  d_le : d ≤ 2*m
  threshold : vdcExpThreshold (4*k) a ≤ e
  gap : 16*(3*(4*k)+3) ≤ J
  J_err : (qK K : ℝ)^(-(J : ℤ)) ≤ (m : ℝ)^(-(e : ℤ))
  R_err : (qK K : ℝ)^(-((m-2*(r+k*(H+D)) : ℕ) : ℤ)) ≤ (m : ℝ)^(-(e : ℤ))
  box_err : (qK K : ℝ)^(-((m/16 : ℕ) : ℤ)) ≤ (m : ℝ)^(-(e : ℤ))

/-- Finite union bound for the two exceptional conductor tails. -/
theorem tail_union_le {k n : ℕ} (U V : Fin k → K[X] → Prop) (s t : ℝ)
    (hu : ∀ i, probMonicDegK K n (U i) ≤ s) (hv : ∀ i, probMonicDegK K n (V i) ≤ t) :
    probMonicDegK K n (fun F => ∃ i, U i F ∨ V i F) ≤ k*(s+t) := by
  classical
  let I (P : Prop) : ℝ := if P then 1 else 0
  have hI (P : Prop) : 0 ≤ I P := by simp only [I]; split_ifs <;> norm_num
  have hpt (F : K[X]) : I (∃ i, U i F ∨ V i F) ≤ ∑ i, (I (U i F) + I (V i F)) := by
    by_cases he : ∃ i, U i F ∨ V i F
    · obtain ⟨i,hi⟩ := he
      have h1 : I (∃ j, U j F ∨ V j F) ≤ I (U i F) + I (V i F) := by
        simp only [I]; split_ifs <;> simp_all
      exact h1.trans (Finset.single_le_sum (f := fun j => I (U j F) + I (V j F))
        (fun j _ => add_nonneg (hI _) (hI _)) (Finset.mem_univ i))
    · rw [show I (∃ i, U i F ∨ V i F) = 0 from ite_eq_right he]
      exact Finset.sum_nonneg (fun _ _ => add_nonneg (hI _) (hI _))
  have hprob : probMonicDegK K n (fun F => ∃ i, U i F ∨ V i F) ≤
      ∑ i, (probMonicDegK K n (U i) + probMonicDegK K n (V i)) := by
    simp_rw [probMonicDegK_eq_avg_degLT, ← add_div, ← Finset.sum_add_distrib]
    rw [← Finset.sum_div]
    rw [Finset.sum_comm (s := (univ : Finset (Fin k)))]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => hpt _)) (by positivity)
  refine hprob.trans ((Finset.sum_le_sum (fun i _ => add_le_add (hu i) (hv i))).trans_eq ?_)
  simp [nsmul_eq_mul, mul_add]

/-- Local-to-global weighted correlation bound with the two explicit tail probabilities.
The weight may be any function of the conductors whose nonzero values witness a medium
prime on each component. -/
theorem weighted_corr_single_axis_le {k n r d m H J D W y a e Hmax : ℕ}
    (b : FibreBudget K k n r d m H J D W y a e)
    (π : K[X]) (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree = r)
    (h : Fin k → K[X]) (hinj : Function.Injective h) (hh : ∀ i, (h i).natDegree ≤ Hmax)
    (hhlt : ∀ i, (h i).natDegree < n) (hH : Hmax < r) (hJ : r + Hmax ≤ J)
    (weight : (Fin k → K[X]) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ F : MonicDegK K n, |weight (fun i => axisD π (F.1 + h i))| ≤ M)
    (hwit : ∀ F : MonicDegK K n, weight (fun i => axisD π (F.1 + h i)) ≠ 0 →
      ∀ i, ∃ P : K[X], P.Monic ∧ Irreducible P ∧ P ∣ axisD π (F.1 + h i) ∧
        W < P.natDegree ∧ P.natDegree < y) :
    |(∑ x : degreeLT K n,
      weight (fun i => axisD π ((monicOfDegLT (K := K) n x).1 + h i)) * corrIntegrandK h n x) /
      (Fintype.card (degreeLT K n) : ℝ)| ≤
      M * (vdcPowConst (4*k) 1 (2*k) / (m : ℝ)^a +
        k * (12*(qK K : ℝ)^(-(H : ℝ)/2) +
          (qK K : ℝ)^(-(D : ℝ)/(J : ℝ))*Real.exp ((J : ℝ)*(qK K : ℝ)))) := by
  classical
  have hdeg : π.natDegree + 2*m ≤ n+1 := by have := b.odd; have := b.split; omega
  let S := axisSubgroupK π hdeg
  let f := corrIntegrandK h n
  let w := fun x : degreeLT K n => weight (fun i => axisD π ((monicOfDegLT (K := K) n x).1 + h i))
  let U := fun (i : Fin k) (F : K[X]) => H < (sqfullPartK (axisD π (F+h i))).natDegree
  let V := fun (i : Fin k) (F : K[X]) => D < (j0SmoothSqfK J (axisD π (F+h i))).natDegree
  let Bad := fun F => ∃ i, U i F ∨ V i F
  let err := vdcPowConst (4*k) 1 (2*k) / (m : ℝ)^a
  have herr : 0 ≤ err := by
    unfold err vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hG : 0 < (Fintype.card (degreeLT K n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have htail := tail_union_le (n := n) U V _ _
    (fun i => prob_axisD_sqfull_tail hπm hπi hπd b.odd b.split (hhlt i))
    (fun i => prob_axisD_smooth_tail b.J_pos hπm hπi hπd b.odd b.split (hhlt i))
  have hpt (x : degreeLT K n) : |w x * fibreMean S f x| ≤
      M * (err + (if Bad (monicOfDegLT (K := K) n x).1 then (1 : ℝ) else 0)) := by
    let F := monicOfDegLT (K := K) n x
    rw [abs_mul]
    by_cases hbad : Bad F.1
    · rw [ite_eq_left hbad]
      exact (mul_le_mul (hw F) (abs_fibreMean_le_one S f (abs_corrIntegrandK_le_one h n) x)
        (abs_nonneg _) hM).trans (mul_le_mul_of_nonneg_left (by linarith) hM)
    rw [ite_eq_right hbad, add_zero]
    by_cases hw0 : w x = 0
    · rw [hw0, abs_zero, zero_mul]; exact mul_nonneg hM herr
    have hgood : ¬ isAxisBadK π h H J D W y F.1 := by
      rintro ⟨i, hs | hs | hr⟩
      · exact hbad ⟨i, Or.inl hs⟩
      · exact hbad ⟨i, Or.inr hs⟩
      · obtain ⟨P, hPm, hPi, hpD, hlo, hhi⟩ := hwit F hw0 i
        obtain ⟨hm, hd⟩ := monic_add_shift_of_lt F.2.1 F.2.2 (hhlt i)
        have hpd : (π * (F.1 + h i)).natDegree = 2*d + 1 := by
          rw [Polynomial.natDegree_mul hπm.ne_zero hm.ne_zero, hπd, hd]
          have := b.odd
          omega
        exact not_rough_of_marker (axisD_monic_and_deg_of_odd_prod hπm hm hpd).1.ne_zero
          hPm hPi hpD hlo hhi hr
    have hloc := good_fibre_avg_le_genLam (j := 0) b.k_pos b.odd b.split b.m_large b.J_pos b.r_le
      b.remainder b.slack b.quarter b.cofactor b.y_le b.y_hi
      (by simpa using b.bad_modulus) (by simpa using b.packing) b.d_le
      (by simpa using b.threshold) (by simpa using b.gap) b.J_err
      (by simpa using b.R_err) b.box_err π hπm hπi hπd h hhlt [] rfl x
      (fun _ _ => by simpa [bitShiftSum, F] using hgood)
      (no_cross_empty hπm hπi h hinj hh (hπd ▸ hH) (hπd ▸ hJ) x)
    exact mul_le_mul (hw F) (by simpa [S,f,fibreMean,err,deltaListR] using hloc)
      (abs_nonneg _) hM
  change |(∑ x, w x * f x) / _| ≤ _
  rw [← sum_weighted_fibreMean S f w (conductor_weight_invariant π hdeg h weight),
    abs_div, abs_of_pos hG]
  have hraw := ((Finset.abs_sum_le_sum_abs _ (univ : Finset (degreeLT K n))).trans
    (Finset.sum_le_sum (fun x _ => hpt x)))
  refine (div_le_div_of_nonneg_right hraw hG.le).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show M * ((Fintype.card (degreeLT K n) : ℝ) * err +
      (∑ x : degreeLT K n, if Bad (monicOfDegLT (K := K) n x).1 then (1 : ℝ) else 0)) /
      (Fintype.card (degreeLT K n) : ℝ) = M*(err + probMonicDegK K n Bad) by
        rw [probMonicDegK_eq_avg_degLT]
        rw [mul_div_assoc, add_div, mul_div_cancel_left₀ _ hG.ne']
        congr!]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_refl err) htail) hM

/-- Apply the one-axis estimate to the concrete finite tuple count used by the CRT moments. -/
theorem weighted_corr_witnessCount_le {k n r d m H J D W y a e Hmax : ℕ}
    (b : FibreBudget K k n r d m H J D W y a e)
    (π : K[X]) (hπm : π.Monic) (hπi : Irreducible π) (hπd : π.natDegree = r)
    (h : Fin k → K[X]) (hinj : Function.Injective h) (hh : ∀ i, (h i).natDegree ≤ Hmax)
    (hhlt : ∀ i, (h i).natDegree < n) (hH : Hmax < r) (hJ : r + Hmax ≤ J)
    (tuples : Finset (Fin k → K[X])) (M : ℝ) (hM : 0 ≤ M)
    (hmark : ∀ P ∈ tuples, ∀ i, (P i).Monic ∧ Irreducible (P i) ∧
      W < (P i).natDegree ∧ (P i).natDegree < y)
    (hw : ∀ F : MonicDegK K n, |Part39b.witnessCount tuples π h F.1| ≤ M) :
    |Part39a.wAvg (fun x : degreeLT K n =>
      Part39b.witnessCount tuples π h ((monicOfDegLT (K := K) n x).1) * corrIntegrandK h n x)| ≤
      M * (vdcPowConst (4*k) 1 (2*k) / (m : ℝ)^a +
        k * (12*(qK K : ℝ)^(-(H : ℝ)/2) +
          (qK K : ℝ)^(-(D : ℝ)/(J : ℝ))*Real.exp ((J : ℝ)*(qK K : ℝ)))) := by
  classical
  let weight := fun Z : Fin k → K[X] => ∑ P ∈ tuples, if ∀ i, P i ∣ Z i then (1 : ℝ) else 0
  apply weighted_corr_single_axis_le b π hπm hπi hπd h hinj hh hhlt hH hJ weight M hM hw
  intro F hn i
  by_contra hnone
  apply hn
  apply Finset.sum_eq_zero
  intro P hP
  apply ite_eq_right
  intro hall
  have hm := hmark P hP i
  exact hnone ⟨P i, hm.1, hm.2.1, hall i, hm.2.2⟩

end SuperPolyChar2.Part39c
