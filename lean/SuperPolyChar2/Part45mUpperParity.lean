import Char2Chowla.Part27a1FrobSplitAndMobiusFq

/-! # Axis parity at upper moving height

For a target of degree A+B+1 the top term comes entirely from the target.
The transformed row has the opposite parity to A+r, independently of the
leading coefficient of the target and the square factor of the short input.
-/

namespace SuperPolyChar2.Part45m

open Polynomial Char2Chowla.Part27a1

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private theorem even_coordinates {F : K[X]} (hF : F ≠ 0) {m : ℕ} (hd : F.natDegree = 2*(m+1)) :
    (split0K F).natDegree = m+1 ∧ (split1K F).natDegree ≤ m := by
  have hupper : (split0K F).natDegree ≤ m+1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_split0K, coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
  have htop : (split0K F).coeff (m+1) ≠ 0 := by
    rw [coeff_split0K, ← hd, coeff_natDegree]
    exact fun h => (leadingCoeff_ne_zero.mpr hF) ((sqrtK_eq_zero_iff _).mp h)
  refine ⟨le_antisymm hupper (le_natDegree_of_ne_zero htop), ?_⟩
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_split1K, coeff_eq_zero_of_natDegree_lt (by omega),map_zero]

private theorem odd_coordinates {F : K[X]} (hF : F ≠ 0) {m : ℕ} (hd : F.natDegree = 2*m+1) :
    (split1K F).natDegree = m ∧ (split0K F).natDegree ≤ m := by
  have hupper : (split1K F).natDegree ≤ m := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_split1K, coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
  have htop : (split1K F).coeff m ≠ 0 := by
    rw [coeff_split1K, ← hd, coeff_natDegree]
    exact fun h => (leadingCoeff_ne_zero.mpr hF) ((sqrtK_eq_zero_iff _).mp h)
  refine ⟨le_antisymm hupper (le_natDegree_of_ne_zero htop), ?_⟩
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_split0K, coeff_eq_zero_of_natDegree_lt (by omega),map_zero]

omit [Fintype K] [CharP K 2] in
private theorem upper_transformed_degree {a s Q π h : K[X]}
    (ha : a.Monic) (hs : s.Monic) (hQ : Q.Monic) (hπ : π ≠ 0)
    (hh : h.natDegree = a.natDegree + (s^2*Q).natDegree + 1) :
    π*Q*(a*(s^2*Q)+h) ≠ 0 ∧
    (π*Q*(a*(s^2*Q)+h)).natDegree =
      a.natDegree + π.natDegree + 2*(s.natDegree+Q.natDegree)+1 := by
  have hshort : (s^2*Q).Monic := (hs.pow 2).mul hQ
  have hlt : (a*(s^2*Q)).natDegree < h.natDegree := by
    rw [Polynomial.natDegree_mul ha.ne_zero hshort.ne_zero, hh]; omega
  have he := Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt
  have hpos : 0 < (a*(s^2*Q)+h).natDegree := by omega
  have hrow : a*(s^2*Q)+h ≠ 0 := by
    intro heq
    simp [heq] at hpos
  refine ⟨mul_ne_zero (mul_ne_zero hπ hQ.ne_zero) hrow, ?_⟩
  rw [Polynomial.natDegree_mul (mul_ne_zero hπ hQ.ne_zero) hrow,
    Polynomial.natDegree_mul hπ hQ.ne_zero,he,hh,Polynomial.natDegree_mul (hs.pow 2).ne_zero hQ.ne_zero,
    Polynomial.natDegree_pow]
  omega

/-- For an upper target the odd-axis schedule forces the even coordinate to
exceed the odd conductor, for every monic short input and every monic long
input. In particular the odd-row height condition fails pointwise. -/
theorem odd_axis_upper_height_failure {a s Q π h : K[X]} {d : ℕ}
    (ha : a.Monic) (hs : s.Monic) (hQ : Q.Monic) (hπ : π ≠ 0)
    (hh : h.natDegree = a.natDegree + (s^2*Q).natDegree + 1)
    (hodd : a.natDegree + π.natDegree = 2*d+1) :
    let F := π*Q*(a*(s^2*Q)+h)
    (split0K F).natDegree = d+s.natDegree+Q.natDegree+1 ∧
      (split1K F).natDegree ≤ d+s.natDegree+Q.natDegree ∧
      (split1K F).natDegree < (split0K F).natDegree := by
  obtain ⟨hne,hdeg⟩ := upper_transformed_degree ha hs hQ hπ hh
  obtain ⟨h0,h1⟩ := even_coordinates hne (m := d+s.natDegree+Q.natDegree) (by omega)
  exact ⟨h0,h1,by omega⟩

/-- Choosing the even axis yields the odd conductor degree and the height
inequality needed to freeze the sign at infinity. -/
theorem even_axis_upper_height {a s Q π h : K[X]} {d : ℕ}
    (ha : a.Monic) (hs : s.Monic) (hQ : Q.Monic) (hπ : π ≠ 0)
    (hh : h.natDegree = a.natDegree + (s^2*Q).natDegree + 1)
    (heven : a.natDegree + π.natDegree = 2*d) :
    let F := π*Q*(a*(s^2*Q)+h)
    (split1K F).natDegree = d+s.natDegree+Q.natDegree ∧
      (split0K F).natDegree ≤ (split1K F).natDegree := by
  obtain ⟨hne,hdeg⟩ := upper_transformed_degree ha hs hQ hπ hh
  obtain ⟨h1,h0⟩ := odd_coordinates hne (m := d+s.natDegree+Q.natDegree) (by omega)
  exact ⟨h1,h1.symm ▸ h0⟩

end SuperPolyChar2.Part45m
