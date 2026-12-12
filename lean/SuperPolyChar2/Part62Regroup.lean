import SuperPolyChar2.Part62Cells
import SuperPolyChar2.Part62CRTClass

/-! # Grouping the residual congruence error by the common divisor

The signed sum over the first modulus is preserved on each class.
After taking its absolute value the second modulus ranges over all
monic multiples of the common divisor in its prescribed degree.
-/

namespace SuperPolyChar2.Part62

open Polynomial Finset Part46f Part46h1 Part36b1b
open scoped Classical Topology
noncomputable section

private theorem regroup_bad_pair {N : ℕ} {D E P Q : Pol}
    (hiD : Irreducible D) (hiE : Irreducible E)
    (hd : 2 < D.natDegree) (he : 2 < E.natDegree)
    (bad : ¬ ((¬D ∣ P) ∧ (¬E ∣ Q) ∧ gcd P Q ∣ shift*(D+E))) :
    joint N D E P Q - zPair N D E P Q = 0 := by
  rw [joint_zero_of_bad hiD hiE hd he bad, zPair, ite_eq_right bad, sub_zero]

/-- A common factor meeting the first prime, or a second modulus meeting
the second prime, makes every summand in the group vanish. -/
theorem group_error_empty {N b : ℕ} {D E Z Y g : Pol}
    (hiD : Irreducible D) (hiE : Irreducible E)
    (hd : 2 < D.natDegree) (he : 2 < E.natDegree)
    (hbad : ¬(IsCoprime D g ∧ IsCoprime E (g*Y))) :
    groupError N b D E Z (g*Y) g = 0 := by
  unfold groupError
  apply sum_eq_zero
  intro B _
  by_cases hg : gcd (Z*B) (g*Y) = g
  · rw [ite_eq_left hg]
    apply regroup_bad_pair hiD hiE hd he
    rintro ⟨hnD,hnE,_⟩
    have dvd : g ∣ Z*B := hg ▸ gcd_dvd_left (Z*B) (g*Y)
    exact hbad ⟨hiD.coprime_iff_not_dvd.mpr (fun h => hnD (h.trans dvd)),
      hiE.coprime_iff_not_dvd.mpr hnE⟩
  · exact ite_eq_right hg

private theorem regroup_support {N b : ℕ} {D E Z Q g : Pol} (hn : ¬g ∣ Q) :
    groupError N b D E Z Q g = 0 := by
  unfold groupError
  apply sum_eq_zero
  intro B _
  apply ite_eq_right
  exact fun e => hn (e ▸ gcd_dvd_right (Z*B) Q)

private theorem regroup_row {N b : ℕ} {D E Z : Pol} (Q : Pol)
    (hiD : Irreducible D) (hiE : Irreducible E)
    (hd : 2 < D.natDegree) (he : 2 < E.natDegree)
    (hJ : shift*(D+E) ≠ 0) (hZ : Z.Monic) :
    (∑ B ∈ monics K b, (joint N D E (Z*B) Q - zPair N D E (Z*B) Q)) =
      ∑ g ∈ monicDivisorsK (shift*(D+E)), groupError N b D E Z Q g := by
  unfold groupError
  rw [sum_comm]
  apply sum_congr rfl
  intro B hB
  have hn := gcd_ne_zero_of_left (b:=Q) (hZ.mul (mem_monic_layer.mp hB).1).ne_zero
  have hm : (gcd (Z*B) Q).Monic :=
    (normalize_eq_self_iff_monic hn).mp (_root_.normalize_gcd _ _)
  rw [sum_ite_eq]
  by_cases h : gcd (Z*B) Q ∣ shift*(D+E)
  · rw [ite_eq_left ((mem_monicDivisorsK hJ).mpr ⟨hm,h⟩)]
  · rw [ite_eq_right (show gcd (Z*B) Q ∉ monicDivisorsK (shift*(D+E)) from
      fun hv => h ((mem_monicDivisorsK hJ).mp hv).2)]
    exact regroup_bad_pair hiD hiE hd he (fun good => h good.2.2)

/-- Exact partition of a cell difference. It retains every sign in the
sum over the first polynomial, even for repeated sieve factors. -/
theorem regroup_identity {N i j : ℕ} {D E U V R S : Pol}
    (hD : Irreducible D) (hE : Irreducible E)
    (hd : 2 < D.natDegree) (he : 2 < E.natDegree) (hne : D ≠ E)
    (hU : U.Monic) (hV : V.Monic) :
    fullCell N i j D E U V R S - zCell N i j D E U V R S =
      ∑ g ∈ monicDivisorsK (shift*(D+E)), ∑ C ∈ monics K (j-R.natDegree),
        groupError N (i-U.natDegree) D E (U*V) (R*S*C) g := by
  have hs : shift ≠ 0 := by
    intro hz
    have hd' := crt_shift_degree
    rw [hz, natDegree_zero] at hd'
    omega
  have hJ : shift*(D+E) ≠ 0 :=
    mul_ne_zero hs (by rw [←CharTwo.sub_eq_add]; exact sub_ne_zero.mpr hne)
  unfold fullCell zCell
  simp_rw [←sum_sub_distrib]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun C _ => regroup_row (R*S*C) hD hE hd he hJ (hU.mul hV)

private theorem regroup_second {N b j : ℕ} {D E Z R S g : Pol}
    (hR : R.Monic) (hS : S.Monic) (hr : R.natDegree ≤ j) (hg : g.Monic) :
    (∑ C ∈ monics K (j-R.natDegree), |groupError N b D E Z (R*S*C) g|) ≤
      ∑ Y ∈ monics K (j+S.natDegree-g.natDegree), |groupError N b D E Z (g*Y) g| := by
  let I := (monics K (j-R.natDegree)).image (fun C => R*S*C)
  let T := (monics K (j+S.natDegree-g.natDegree)).image (fun Y => g*Y)
  let f (Q : Pol) := |groupError N b D E Z Q g|
  have sub : I.filter (fun Q => g ∣ Q) ⊆ T := by
    intro Q hQ
    obtain ⟨hq,hdiv⟩ := mem_filter.mp hQ
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hq
    obtain ⟨cm,cd⟩ := mem_monic_layer.mp hc
    obtain ⟨Y,hY⟩ := hdiv
    have ym : Y.Monic := hg.of_mul_monic_left (hY ▸ (hR.mul hS).mul cm)
    have deg := congrArg Polynomial.natDegree hY
    rw [(hR.mul hS).natDegree_mul cm, hR.natDegree_mul hS, hg.natDegree_mul ym] at deg
    exact mem_image.mpr ⟨Y, mem_monic_layer.mpr ⟨ym,by omega⟩, hY.symm⟩
  calc
    _ = ∑ Q ∈ I, f Q := (sum_image (fun _ _ _ _ h => mul_left_cancel₀ (hR.mul hS).ne_zero h)).symm
    _ = ∑ Q ∈ I.filter (fun Q => g ∣ Q), f Q := by
      symm
      refine sum_subset (filter_subset _ _) fun Q hQ hn => ?_
      have nd : ¬ g ∣ Q := fun h => hn (mem_filter.mpr ⟨hQ,h⟩)
      unfold f
      rw [regroup_support nd, abs_zero]
    _ ≤ ∑ Q ∈ T, f Q := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)
    _ = _ := sum_image (fun _ _ _ _ h => mul_left_cancel₀ hg.ne_zero h)

/-- The second cofactor may now vary over the entire monic layer.
No coprimality with the common factor is required. -/
theorem regroup_error {N i j : ℕ} {D E U V R S : Pol}
    (hD : Irreducible D) (hE : Irreducible E)
    (hd : 2 < D.natDegree) (he : 2 < E.natDegree) (hne : D ≠ E)
    (hU : U.Monic) (hV : V.Monic) (hR : R.Monic) (hS : S.Monic) (hr : R.natDegree ≤ j) :
    |fullCell N i j D E U V R S - zCell N i j D E U V R S| ≤
      ∑ g ∈ monicDivisorsK (shift*(D+E)), ∑ Y ∈ monics K (j+S.natDegree-g.natDegree),
        |groupError N (i-U.natDegree) D E (U*V) (g*Y) g| := by
  rw [regroup_identity hD hE hd he hne hU hV]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro g hmem
  have hg : g.Monic := (mem_monicDegLeFinsetK.mp (mem_filter.mp hmem).1).1
  exact (abs_sum_le_sum_abs ..).trans (regroup_second hR hS hr hg)

end
end SuperPolyChar2.Part62
