import SuperPolyChar2.Part51GoodParameters
import SuperPolyChar2.Part51Schedule

/-! # The actual leading anchor on a fixed-high-coordinate box -/

namespace SuperPolyChar2.Part51Anchor

open Polynomial
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part51 SuperPolyChar2.Part51VdC
open SuperPolyChar2.Part51GoodParameters
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- The additive inclusion used by the affine fixed-coordinate box. -/
noncomputable def boxIncl (m : ℕ) : degreeLT K m →+ K[X] :=
  (degreeLT K m).subtype.toAddMonoidHom

omit [Fintype K] [CharP K 2] in
private theorem natDegree_lt_of_mem_box {m : ℕ} (hm : 0 < m)
    {W : K[X]} (hW : W ∈ degreeLT K m) : W.natDegree < m := by
  by_cases hz : W = 0
  · simpa [hz] using hm
  have hh := mem_degreeLT.mp hW
  rw [degree_eq_natDegree hz] at hh
  exact_mod_cast hh

omit [Fintype K] [CharP K 2] in
/-- Adding a square from the lower input box preserves monicity and degree. -/
theorem monic_anchor_of_box {F Q U : K[X]} {n t : ℕ}
    (hF : F.Monic) (hFn : F.natDegree = n) (ht : 0 < t) (hbox : Q.natDegree+2*t ≤ n+1)
    (hU : U ∈ degreeLT K t) :
    (F+Q*U^2).Monic ∧ (F+Q*U^2).natDegree = n := by
  have hu := natDegree_lt_of_mem_box ht hU
  have hd : (Q*U^2).natDegree < F.natDegree := by
    have h := natDegree_mul_le (p := Q) (q := U^2)
    rw [hFn]
    rw [natDegree_pow] at h
    omega
  have hp : (Q*U^2).degree < F.degree := by
    rw [degree_eq_natDegree hF.ne_zero]
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast hd)
  exact ⟨hF.add_of_left hp, (natDegree_add_eq_left_of_natDegree_lt hd).trans hFn⟩

/-- The odd coordinate of the fixed square-direction box does not depend on the free input. -/
theorem fixed_odd_coordinate {d : ℕ} (S Q B F W : K[X]) (c : Fin d → K[X]) :
    split1K (linearized 1 (S^2*Q) B c (F+Q*W^2)) =
      split1K (S^2*Q*F+B) := by
  rw [odd_linearized, mul_add, add_assoc, split1K_add]
  rw [show S^2*Q*(Q*W^2) = (S*Q*W)^2 by ring, split1K_add, split1_sq, zero_add,
    ← split1K_add]

/-- A nonzero odd split must have an occupied odd coefficient in its source. -/
theorem odd_coordinate_degree {G : K[X]} (hD : split1K G ≠ 0) :
    2*(split1K G).natDegree+1 ≤ G.natDegree := by
  by_contra! h
  have hz := coeff_eq_zero_of_natDegree_lt h
  have hh : (split1K G).coeff (split1K G).natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hD
  rw [coeff_split1K, hz, map_zero] at hh
  exact hh rfl

/-- On the actual fixed-high-coordinate box, all even coordinates have the
same top degree, the odd degree is strictly smaller, and the low increments
carry the full gap (2^{d+1} L). -/
theorem fixed_box_degrees {d n t m L : ℕ} (S Q B F U R D : K[X])
    (c : Fin (d+1) → K[X]) (hc : c (Fin.last d) ≠ 0)
    (hF : F.Monic) (hFn : F.natDegree = n) (hU : U ∈ degreeLT K t)
    (hbox : Q.natDegree+2*t ≤ n+1) (hRm : R.natDegree+m+L ≤ t)
    (hm : 0 < m) (hL : 0 < L)
    (hS : 2*S.natDegree+Q.natDegree+2*L ≤ n)
    (hB : B.natDegree < 2*n) (hC : ∀ j, (c j).natDegree ≤ n-2*L)
    (hD : D ≠ 0) (hDo : D = split1K (S^2*Q*F+B)) :
    let E := evenDriver (boxIncl m) S Q B F U R c
    (E 0).natDegree = (c (Fin.last d)).natDegree + 2^d*n ∧
    (∀ x, D.natDegree < (E x).natDegree) ∧
    (∀ x, (E x-E 0).natDegree + 2^(d+1)*L ≤ (E 0).natDegree) := by
  dsimp only
  have ht : 0<t := by omega
  have hA' : (S^2*Q).natDegree ≤ 2*S.natDegree+Q.natDegree := by
    have hh := natDegree_mul_le (p := S^2) (q := Q)
    rwa [natDegree_pow] at hh
  have hA : (S^2*Q).natDegree < n := by omega
  have hCn (j : Fin (d+1)) : (c j).natDegree < n := by have := hC j; omega
  have hW (x : degreeLT K m) : (R*boxIncl m x).natDegree + L < t := by
    have h := natDegree_lt_of_mem_box hm x.2
    change (R*x.1).natDegree+L<t
    have hRx := natDegree_mul_le (p := R) (q := x.1)
    omega
  have hlin (x : degreeLT K m) :
      S.natDegree+Q.natDegree+(R*boxIncl m x).natDegree ≤ 2^d*(n-2*L) := by
    have h' := hW x
    have hz : 1 ≤ (2:ℕ)^d := Nat.one_le_pow d 2 (by decide)
    have hle := Nat.mul_le_mul_right (n-2*L) hz
    omega
  have hanchor := (monic_anchor_of_box hF hFn ht hbox hU).2
  obtain ⟨hdeg,hgap⟩ := actual_evenDriver_top_gap (boxIncl m) S Q B F U R c hc hanchor
    hA hB hCn hC hbox hW hlin
  refine ⟨hdeg, ?_, hgap⟩
  have hDlt : D.natDegree < n := by
    have htD := odd_coordinate_degree (show split1K (S^2*Q*F+B) ≠ 0 by rwa [←hDo])
    rw [←hDo] at htD
    have hT : (S^2*Q*F+B).natDegree < 2*n := by
      refine (natDegree_add_le _ _).trans_lt (max_lt_iff.mpr ⟨?_,hB⟩)
      have h := natDegree_mul_le (p := S^2*Q) (q := F)
      omega
    omega
  intro x
  have hRx : R*boxIncl m x ∈ degreeLT K t := by
    apply mem_degreeLT.mpr
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show (R*boxIncl m x).natDegree < t by
      have h := hW x; omega))
  have hUx := (degreeLT K t).add_mem hU hRx
  have hFx := (monic_anchor_of_box hF hFn ht hbox hUx).2
  have htop := leading_split0_linearized_of_threshold (S^2*Q) B (F+Q*(U+R*boxIncl m x)^2)
    c hc (by rwa [hFx]) (by rwa [hFx]) (fun j => by rw [hFx]; exact hCn j)
  change D.natDegree < (split0K (linearized 1 (S^2*Q) B c (F+Q*(U+R*boxIncl m x)^2))).natDegree
  rw [htop,hFx]
  have hp : 1 ≤ (2:ℕ)^d := Nat.one_le_pow d 2 (by decide)
  have hh := Nat.mul_le_mul_right n hp
  omega

/-- Two bins use six differences. Only the necessary excess is added to
eliminate infinity, with a true integer-floor vertex bound. -/
theorem two_bin_anchor_budget {d n L a b e : ℕ}
    (hL : 0 < L) (h4 : 4*L ≤ n)
    (he : a+(2:ℕ)^d*n = b+e+1) (hab : a ≤ b+1) :
    let v := (2:ℕ)^(d+1)*L
    ∃ k : ℕ, 0 < v ∧ Nat.log2 ((2*e-1)/v)+3 < 6+k ∧
      (2:ℕ)^(6+k) ≤ 16*(n/L) ∧ (2:ℝ)^(6+k) ≤ 16*(n:ℝ)/L := by
  dsimp only
  let v := (2:ℕ)^(d+1)*L
  let r := (2*e-1)/v
  let a₀ := max 6 (r.log2+4)
  let k := a₀-6
  have h6 : 6 ≤ a₀ := le_max_left _ _
  have hK : 6+k = a₀ := by dsimp [k]; omega
  have hsz : 4 ≤ n/L := (Nat.le_div_iff_mul_le hL).mpr (by simpa [Nat.mul_comm] using h4)
  have hratio : r ≤ n/L := infinity_ratio_le (d:=d) (L:=L) he hab
  have hK' : (2:ℕ)^(6+k) ≤ 16*(n/L) := by
    rw [hK]
    exact vdC_vertex_budget (t:=2) hratio le_rfl hsz
  refine ⟨k, Nat.mul_pos (pow_pos (by decide) _) hL, ?_, hK', ?_⟩
  · change r.log2+3 < 6+k
    rw [hK]
    exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  · have hLn : (0:ℝ)<L := by exact_mod_cast hL
    have hnL : ((n/L:ℕ):ℝ) ≤ (n:ℝ)/L := by
      apply (le_div_iff₀ hLn).mpr
      exact_mod_cast Nat.div_mul_le_self n L
    have hh : (2:ℝ)^(6+k) ≤ 16*((n/L:ℕ):ℝ) := by exact_mod_cast hK'
    exact hh.trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hnL (by norm_num))

omit [Fintype K] [CharP K 2] in
/-- The high-coordinate anchor has the right ambient degree, including
the unit freeze-modulus case. -/
theorem frozen_anchor_mem_box {R : K[X]} {m L t : ℕ}
    (hRm : R.natDegree+m+L ≤ t) (hL : 0 < L)
    (r : degreeLT K R.natDegree) (b : degreeLT K L) :
    r.1 + R*(X^m*b.1) ∈ degreeLT K t := by
  apply (degreeLT K t).add_mem
  · apply mem_degreeLT.mpr
    exact (mem_degreeLT.mp r.2).trans_le (by exact_mod_cast (show R.natDegree ≤ t by omega))
  · apply mem_degreeLT.mpr
    apply degree_le_natDegree.trans_lt
    have h := natDegree_lt_of_mem_box hL b.2
    have h₁ := natDegree_mul_le (p := (X:K[X])^m) (q := b.1)
    have h₂ := natDegree_mul_le (p := R) (q := X^m*b.1)
    rw [natDegree_X_pow] at h₁
    exact_mod_cast (show (R*(X^m*b.1)).natDegree < t by omega)

/-- Package the exact geometry and the logarithmic cube budget for the
genuine high-coordinate anchor. The odd polynomial is the unnormalized
actual split, so its leading coefficient is not replaced by one. -/
theorem frozen_anchor_weyl_parameters {d n t m L : ℕ} (S Q B F R D : K[X])
    (c : Fin (d+1) → K[X]) (hc : c (Fin.last d) ≠ 0)
    (hF : F.Monic) (hFn : F.natDegree = n)
    (r : degreeLT K R.natDegree) (b : degreeLT K L)
    (hbox : Q.natDegree+2*t ≤ n+1) (hRm : R.natDegree+m+L ≤ t)
    (hm : 0 < m) (hL : 0 < L) (h4 : 4*L ≤ n)
    (hS : 2*S.natDegree+Q.natDegree+2*L ≤ n)
    (hB : B.natDegree < 2*n) (hC : ∀ j, (c j).natDegree ≤ n-2*L)
    (hD : D ≠ 0) (hDo : D = split1K (S^2*Q*F+B))
    (haD : (c (Fin.last d)).natDegree ≤ D.natDegree+1) :
    let U := r.1 + R*(X^m*b.1)
    let E := evenDriver (boxIncl m) S Q B F U R c
    let v := (2:ℕ)^(d+1)*L
    ∃ e k : ℕ, 0 < v ∧
      (∀ x, D.natDegree < (E x).natDegree) ∧
      (E 0).natDegree = D.natDegree+e+1 ∧
      (∀ x, (E x-E 0).natDegree+v ≤ (E 0).natDegree) ∧
      Nat.log2 ((2*e-1)/v)+3 < 6+k ∧ (2:ℝ)^(6+k) ≤ 16*(n:ℝ)/L := by
  dsimp only
  let U := r.1 + R*(X^m*b.1)
  let E := evenDriver (boxIncl m) S Q B F U R c
  have hU : U ∈ degreeLT K t := frozen_anchor_mem_box hRm hL r b
  obtain ⟨hdeg,hlt,hgap⟩ := fixed_box_degrees S Q B F U R D c hc hF hFn hU hbox
    hRm hm hL hS hB hC hD hDo
  let e := (E 0).natDegree - D.natDegree - 1
  have hrel : (E 0).natDegree = D.natDegree+e+1 := by
    have hh := hlt 0
    dsimp [e]
    change D.natDegree < (E 0).natDegree at hh
    omega
  have he : (c (Fin.last d)).natDegree+2^d*n = D.natDegree+e+1 := hdeg.symm.trans hrel
  obtain ⟨k,hv,hlen,_,hk⟩ := two_bin_anchor_budget hL h4 he haD
  exact ⟨e,k,hv,hlt,hrel,hgap,hlen,hk⟩

/-- Convert the actual pivot cap at good-parameter cutoff `2L` to the
frozen box geometry, with `L` high bits and at least `L` free low bits. -/
theorem pivot_cap_box_dimensions {n qdeg rdeg L plen : ℕ}
    (hqdeg : qdeg ≤ n) (hL : 0 < L) (hplen : 2*L < plen)
    (hcap : plen ≤ (n+1-qdeg)/2-rdeg-2*L) :
    let t := (n+1-qdeg)/2
    let m := t-rdeg-L
    qdeg+2*t ≤ n+1 ∧ rdeg+m+L = t ∧ L ≤ m ∧ 4*L ≤ n := by
  dsimp only
  omega

/-- The specialized arithmetic needed after the actual pivot is selected.
Only coefficient degree thresholds and the good-fibre pivot cap enter. -/
theorem actual_pivot_anchor_parameters {d n L plen : ℕ} (S Q B F R D : K[X])
    (c : Fin (d+1) → K[X]) (hc : c (Fin.last d) ≠ 0)
    (hF : F.Monic) (hFn : F.natDegree = n) (hL : 0 < L)
    (hS : 2*S.natDegree+Q.natDegree+2*L ≤ n)
    (hB : B.natDegree < 2*n) (hC : ∀ j, (c j).natDegree ≤ n-2*L)
    (hD : D ≠ 0) (hDo : D = split1K (S^2*Q*F+B))
    (hClast : (c (Fin.last d)).natDegree ≤ 2*L) (hplen : 2*L < plen)
    (hpD : plen ≤ D.natDegree)
    (hpCap : plen ≤ (n+1-Q.natDegree)/2-R.natDegree-2*L)
    (r : degreeLT K R.natDegree) (b : degreeLT K L) :
    let t := (n+1-Q.natDegree)/2
    let m := t-R.natDegree-L
    let U := r.1+R*(X^m*b.1)
    let E := evenDriver (boxIncl m) S Q B F U R c
    let v := (2:ℕ)^(d+1)*L
    ∃ e k : ℕ, 0 < v ∧
      (∀ x, D.natDegree < (E x).natDegree) ∧
      (E 0).natDegree = D.natDegree+e+1 ∧
      (∀ x, (E x-E 0).natDegree+v ≤ (E 0).natDegree) ∧
      Nat.log2 ((2*e-1)/v)+3 < 6+k ∧ (2:ℝ)^(6+k) ≤ 16*(n:ℝ)/L := by
  dsimp only
  have hQ : Q.natDegree ≤ n := by omega
  obtain ⟨hbox,hRm,hm,h4⟩ := pivot_cap_box_dimensions hQ hL hplen hpCap
  exact frozen_anchor_weyl_parameters S Q B F R D c hc hF hFn r b hbox hRm.le
    (hL.trans_le hm) hL h4 hS hB hC hD hDo (by omega)

end SuperPolyChar2.Part51Anchor
