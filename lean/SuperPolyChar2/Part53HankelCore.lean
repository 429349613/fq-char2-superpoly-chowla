import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace SuperPolyChar2.Part53HankelCore

variable {K : Type*} [Field K]

/-- Hankel matrix from an arbitrary coefficient sequence. -/
def hankel (a : ℕ → K) (j m : ℕ) : Matrix (Fin j) (Fin m) K :=
  fun i k => a (i.val + k.val)

/-- Reverse the last columns of a southeast corner to make its first
    nonzero antidiagonal a diagonal. -/
private def cornerRow {j s : ℕ} (h : s ≤ j) (i : Fin s) : Fin j :=
  ⟨j-s+i.val, by omega⟩

private def cornerCol {m s : ℕ} (h : s ≤ m) (i : Fin s) : Fin m :=
  ⟨m-1-i.val, by omega⟩

/-- A first nonzero late coefficient forces a full-rank southeast
    square corner, without any assumptions on later coefficients. -/
theorem corner_rank_le (a : ℕ → K) {j m s p : ℕ}
    (hj : s ≤ j) (hm : s ≤ m) (hp : p+s+1=j+m)
    (zero : ∀ k < p, a k = 0) (hit : a p ≠ 0) :
    s ≤ (hankel a j m).rank := by
  let C := (hankel a j m).submatrix (cornerRow hj) (cornerCol hm)
  have tri : C.IsLowerTriangular := by
    intro i k hk
    apply zero
    change i.val < k.val at hk
    change j-s+i.val+(m-1-k.val) < p
    omega
  have dia (i : Fin s) : C.diag i ≠ 0 := by
    change a (j-s+i.val+(m-1-i.val)) ≠ 0
    have e : j-s+i.val+(m-1-i.val)=p := by omega
    rwa [e]
  have full : C.rank = s := by
    simpa only [Matrix.mul_one, Matrix.rank_one, Fintype.card_fin] using
      (Matrix.rank_mul_eq_right_of_isLowerTriangular C (1 : Matrix (Fin s) (Fin s) K) tri dia)
  rw [← full]
  exact Matrix.rank_submatrix_le (hankel a j m) (cornerRow hj) (cornerCol hm)

/-- A monic recurrence for the first `m` column offsets. -/
def RecursOn {t : ℕ} (a : ℕ → K) (c : Fin t → K) (m : ℕ) : Prop :=
  ∀ k < m, a (t+k) = ∑ i, c i * a (i.val+k)

/-- A monic recurrence with no restriction on the column offset. -/
def Recurs {t : ℕ} (a : ℕ → K) (c : Fin t → K) : Prop :=
  ∀ k, a (t+k) = ∑ i, c i * a (i.val+k)

/-- Extend an arbitrary initial segment by a monic row recurrence. -/
noncomputable def extend {t : ℕ} (a : ℕ → K) (c : Fin t → K) (n : ℕ) : K :=
  if _h : n < t then a n
  else ∑ i, c i * extend a c (i.val + (n - t))
termination_by n
decreasing_by
  have hi := i.isLt
  omega

theorem extend_of_lt {t : ℕ} (a : ℕ → K) (c : Fin t → K) {n : ℕ}
    (hn : n < t) : extend a c n = a n := by
  rw [extend, dite_eq_left hn]

theorem extend_recurs {t : ℕ} (a : ℕ → K) (c : Fin t → K) :
    Recurs (extend a c) c := by
  intro k
  rw [extend, dite_eq_right (by omega : ¬ t+k < t)]
  simp only [Nat.add_sub_cancel_left]

/-- Finite row data agree with the infinite extension all the way
through the final tested column, including the initial values. -/
theorem extend_agrees {t m : ℕ} {a : ℕ → K} {c : Fin t → K}
    (h : RecursOn a c m) (n : ℕ) (hn : n < t+m) : extend a c n = a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases lt : n < t
    · exact extend_of_lt a c lt
    · let k := n-t
      have e : n = t+k := by omega
      have klt : k < m := by omega
      rw [e, extend_recurs a c k, h k klt]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih (i.val+k) (by have := i.isLt; omega) (by have := i.isLt; omega)]

/-- The zero initial segment determines the zero recurrent sequence. -/
theorem recurs_zero {t : ℕ} {a : ℕ → K} {c : Fin t → K}
    (h : Recurs a c) (init : ∀ n < t, a n = 0) : ∀ n, a n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases lt : n < t
    · exact init n lt
    · let k := n-t
      have e : n = t+k := by omega
      calc
        a n = ∑ i, c i * a (i.val+k) := by rw [e, h k]
        _ = 0 := Finset.sum_eq_zero (fun i _ => by
          rw [ih (i.val+k) (by have := i.isLt; omega), mul_zero])

/-- Combining shifted rows of a recurrent Hankel sequence preserves
the recurrence, including when some row coefficients are zero. -/
theorem recurs_row_combination {t s : ℕ} {a : ℕ → K} {c : Fin t → K}
    (h : Recurs a c) (u : Fin s → K) :
    Recurs (fun k => ∑ i, u i * a (i.val+k)) c := by
  intro k
  calc
    (∑ i, u i * a (i.val+(t+k))) =
        ∑ i : Fin s, u i * ∑ j : Fin t, c j * a (j.val+(i.val+k)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show i.val+(t+k)=t+(i.val+k) by omega, h (i.val+k)]
    _ = ∑ j : Fin t, c j * ∑ i : Fin s, u i * a (i.val+(j.val+k)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [show j.val+(i.val+k)=i.val+(j.val+k) by omega]
      ring


open scoped Matrix

/-- Any nonzero relation among the first `s` rows gives a monic row
    recurrence of length strictly less than `s`. -/
theorem recursOn_of_relation (a : ℕ → K) {s m : ℕ} (u : Fin s → K)
    (hu : u ≠ 0) (rel : ∀ k < m, ∑ i, u i * a (i.val+k) = 0) :
    ∃ t < s, ∃ c : Fin t → K, RecursOn a c m := by
  induction s with
  | zero =>
    exact (hu (funext fun i => Fin.elim0 i)).elim
  | succ s ih =>
    by_cases hlast : u (Fin.last s) = 0
    · let v : Fin s → K := fun j => u j.castSucc
      have hv : v ≠ 0 := by
        intro hv
        apply hu
        funext j
        refine Fin.lastCases hlast (fun i => ?_) j
        exact congrFun hv i
      have hrel : ∀ k < m, ∑ i, v i * a (i.val+k) = 0 := by
        intro k hk
        have hh := rel k hk
        rw [Fin.sum_univ_castSucc, hlast, zero_mul, add_zero] at hh
        exact hh
      obtain ⟨t, ht, c, hc⟩ := ih v hv hrel
      exact ⟨t, by omega, c, hc⟩
    · let z := u (Fin.last s)
      refine ⟨s, Nat.lt_succ_self _, fun i => (-z⁻¹) * u i.castSucc, ?_⟩
      intro k hk
      have hh := rel k hk
      rw [Fin.sum_univ_castSucc] at hh
      change (∑ i : Fin s, u i.castSucc * a (i.val+k)) + z*a (s+k) = 0 at hh
      have hz : z ≠ 0 := hlast
      have eq := eq_neg_of_add_eq_zero_right hh
      calc
        a (s+k) = z⁻¹ * (z * a (s+k)) := by rw [←mul_assoc, inv_mul_cancel₀ hz, one_mul]
        _ = ∑ i : Fin s, (-z⁻¹ * u i.castSucc) * a (i.val+k) := by
          rw [eq, mul_neg, Finset.mul_sum, ←Finset.sum_neg_distrib]
          simp only [neg_mul, mul_assoc]

/-- Rank deficiency already supplies a recurrence of degree at most
the rank: restrict to the first rank-plus-one rows. -/
theorem exists_short_recurrence (a : ℕ → K) {j m : ℕ}
    (h : (hankel a j m).rank < j) :
    ∃ t ≤ (hankel a j m).rank, ∃ c : Fin t → K, RecursOn a c m := by
  let r := (hankel a j m).rank
  let M := hankel a (r+1) m
  have hM : M.rank ≤ r := by
    have hsub : M = (hankel a j m).submatrix (Fin.castLE (Nat.succ_le_of_lt h)) id := rfl
    exact hsub ▸ (Matrix.rank_submatrix_le (hankel a j m) (Fin.castLE (Nat.succ_le_of_lt h)) id)
  have hnull := LinearMap.finrank_range_add_finrank_ker M.vecMulLinear
  have hrange : Module.finrank K (LinearMap.range M.vecMulLinear) = M.rank := by
    rw [← Matrix.mulVecLin_transpose, ← Matrix.rank, Matrix.rank_transpose]
  rw [hrange, Module.finrank_pi, Fintype.card_fin] at hnull
  have hk : LinearMap.ker M.vecMulLinear ≠ ⊥ := by
    intro e
    rw [e, finrank_bot] at hnull
    omega
  obtain ⟨u, hu, hne⟩ := (Submodule.ne_bot_iff _).mp hk
  obtain ⟨t, ht, c, hc⟩ := recursOn_of_relation a u hne (fun k hk => by
    have hv := congrFun ((LinearMap.mem_ker.mp hu) : M.vecMulLinear u = 0) ⟨k,hk⟩
    exact hv)
  exact ⟨t, Nat.le_of_lt_succ ht, c, hc⟩

/-- Minimality on the original `m` columns certifies that the leading
    block of the infinite extension is actually invertible. -/
theorem lead_det_ne_zero_of_shortest {a : ℕ → K} {t m : ℕ} {c : Fin t → K}
    (h : RecursOn a c m)
    (minimal : ∀ s < t, ∀ d : Fin s → K, ¬ RecursOn a d m) :
    (hankel (extend a c) t t).det ≠ 0 := by
  intro det
  obtain ⟨u, hu, hkernel⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr det
  have init : ∀ k < t, ∑ i, u i * extend a c (i.val+k) = 0 := by
    intro k hk
    exact congrFun hkernel ⟨k,hk⟩
  have extzero := recurs_zero (recurs_row_combination (extend_recurs a c) u) init
  have rel : ∀ k < m, ∑ i, u i * a (i.val+k) = 0 := by
    intro k hk
    rw [← extzero k]
    apply Finset.sum_congr rfl
    intro i _
    rw [extend_agrees h (i.val+k) (by have := i.isLt; omega)]
  obtain ⟨s, hs, d, hd⟩ := recursOn_of_relation a u hu rel
  exact minimal s hs d hd


/-- The rank of a rectangular block diagonal matrix is additive. -/
theorem rank_diagonal_blocks {I J L M : Type*}
    [Fintype I] [Fintype J] [Fintype L] [Fintype M]
    (A : Matrix I J K) (D : Matrix L M K) :
    (Matrix.fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  let e : (I ⊕ L → K) ≃ₗ[K] (I → K) × (L → K) :=
    LinearEquiv.sumPiEquivProdPi K I L (fun _ => K)
  let B : Matrix (I ⊕ L) (J ⊕ M) K := Matrix.fromBlocks A 0 0 D
  have applyBlock (x : J ⊕ M → K) :
      e (B.mulVecLin x) = (A.mulVecLin (fun j => x (.inl j)), D.mulVecLin (fun j => x (.inr j))) := by
    apply Prod.ext
    · funext i
      change (B.mulVecLin x) (.inl i) = (A.mulVecLin _) i
      simp [B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · funext i
      change (B.mulVecLin x) (.inr i) = (D.mulVecLin _) i
      simp [B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have erange : Submodule.map e.toLinearMap B.mulVecLin.range =
      A.mulVecLin.range.prod D.mulVecLin.range := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      rw [LinearEquiv.coe_coe, applyBlock]
      exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      refine ⟨B.mulVecLin (Sum.elim x y), ⟨_, rfl⟩, ?_⟩
      rw [LinearEquiv.coe_coe, applyBlock]
      exact Prod.ext hx hy
  change B.rank = A.rank + D.rank
  unfold Matrix.rank
  rw [← e.finrank_map_eq B.mulVecLin.range, erange,
    (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]

/-- Block elimination with an invertible leading block. All other blocks
are allowed to be rectangular. -/
theorem rank_eliminate_lead {I L M : Type*}
    [Fintype I] [Fintype L] [Fintype M]
    [DecidableEq I] [DecidableEq L] [DecidableEq M]
    (A : Matrix I I K) (B : Matrix I M K) (C : Matrix L I K) (D : Matrix L M K)
    [Invertible A] :
    (Matrix.fromBlocks A B C D).rank = Fintype.card I + (D-C*⅟A*B).rank := by
  rw [Matrix.fromBlocks_eq_of_invertible₁₁]
  let : Invertible (1 : Matrix I I K) := invertibleOne
  let : Invertible (1 : Matrix L L K) := invertibleOne
  let : Invertible (1 : Matrix M M K) := invertibleOne
  let := Matrix.fromBlocksZero₁₂Invertible (1 : Matrix I I K) (C * ⅟A) (1 : Matrix L L K)
  let := Matrix.fromBlocksZero₂₁Invertible (1 : Matrix I I K) (⅟A * B) (1 : Matrix M M K)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_det_of_invertible _),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_det_of_invertible _),
      rank_diagonal_blocks, Matrix.rank_of_det_ne_zero (Matrix.isUnit_det_of_invertible A).ne_zero]


/-- A recurrent Hankel sequence has rank at most its recurrence length, in
every finite rectangular truncation. -/
theorem rank_le_of_recurs {a : ℕ → K} {t : ℕ} {c : Fin t → K}
    (h : Recurs a c) (j m : ℕ) : (hankel a j m).rank ≤ t := by
  classical
  let row (i : ℕ) : Fin m → K := fun k => a (i+k.val)
  let v : Fin t → Fin m → K := fun i => row i.val
  let V := Submodule.span K (Set.range v)
  have mem (n : ℕ) : row n ∈ V := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases ht : n < t
      · exact Submodule.subset_span ⟨⟨n,ht⟩, rfl⟩
      · let k := n-t
        have en : n = t+k := by omega
        have rel : row n = ∑ i : Fin t, c i • row (i.val+k) := by
          funext x
          simp only [row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [show n+x.val=t+(k+x.val) by omega, h (k+x.val)]
          apply Finset.sum_congr rfl
          intro i _
          rw [Nat.add_assoc]
        rw [rel]
        exact V.sum_mem fun i _ => V.smul_mem (c i) (ih _ (by have := i.isLt; omega))
  rw [Matrix.rank_eq_finrank_span_row]
  have inc : Submodule.span K (Set.range (hankel a j m).row) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem i.val
  refine (Submodule.finrank_mono inc).trans ((finrank_span_le_card _).trans ?_)
  rw [Set.toFinset_card]
  exact (Fintype.card_range_le v).trans_eq (Fintype.card_fin t)

private theorem matrix_eq_zero_of_rank_zero {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J K) (h : A.rank=0) : A=0 := by
  classical
  have e := Submodule.finrank_eq_zero.mp h
  have z := LinearMap.range_eq_bot.mp e
  ext i j
  have eq := congrFun (LinearMap.congr_fun z (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one, Matrix.col_apply] using eq

/-- Rank of two matrices with the same first row/column blocks, when one
of them has the minimum rank allowed by its invertible leading block. -/
theorem rank_add_of_recurrent_base {I L M : Type*}
    [Fintype I] [Fintype L] [Fintype M]
    [DecidableEq I] [DecidableEq L] [DecidableEq M]
    (A : Matrix I I K) (B : Matrix I M K) (C : Matrix L I K)
    (D Dstar : Matrix L M K) [Invertible A]
    (hbase : (Matrix.fromBlocks A B C Dstar).rank ≤ Fintype.card I) :
    (Matrix.fromBlocks A B C D).rank =
      Fintype.card I + (D-Dstar).rank := by
  rw [rank_eliminate_lead] at hbase ⊢
  have z : (Dstar-C*⅟A*B).rank = 0 := by omega
  have e := sub_eq_zero.mp (matrix_eq_zero_of_rank_zero _ z)
  rw [e]


private def shifted (a : ℕ → K) (t : ℕ) : ℕ → K := fun n => a (t+n)

private def cut (a : ℕ → K) (t j m : ℕ) : Matrix (Fin t ⊕ Fin j) (Fin t ⊕ Fin m) K :=
  Matrix.fromBlocks (hankel a t t) (hankel (shifted a t) t m)
    (hankel (shifted a t) j t) (hankel (shifted a (t+t)) j m)

private theorem cut_rank (a : ℕ → K) (t j m : ℕ) :
    (cut a t j m).rank = (hankel a (t+j) (t+m)).rank := by
  have e : cut a t j m = Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
      (hankel a (t+j) (t+m)) := by
    ext i k
    rcases i with i|i <;> rcases k with k|k <;>
      simp [cut, Matrix.reindex_apply, hankel, shifted, Nat.add_comm,
        Nat.add_left_comm]
  rw [e, Matrix.rank_reindex]

/-- If a recurrent reference agrees on all the leading rows and columns,
its entire rank contribution separates from the error. -/
theorem rank_add_of_prefix (a star : ℕ → K) {t j m : ℕ}
    (hdet : (hankel star t t).det ≠ 0)
    (hbase : (hankel star (t+j) (t+m)).rank ≤ t)
    (hprefix : ∀ k < t + max (t+j) (t+m), a k = star k) :
    (hankel a (t+j) (t+m)).rank =
      t + (hankel (fun k => a k-star k) (t+j) (t+m)).rank := by
  let A := hankel star t t
  let B := hankel (shifted star t) t m
  let C := hankel (shifted star t) j t
  let D := hankel (shifted a (t+t)) j m
  let Dstar := hankel (shifted star (t+t)) j m
  have lead (i k : Fin t) : a (i.val+k.val) = star (i.val+k.val) := by
    apply hprefix
    have := le_max_left (t+j) (t+m)
    omega
  have top (i : Fin t) (k : Fin m) : a (t+(i.val+k.val)) = star (t+(i.val+k.val)) := by
    apply hprefix
    have := le_max_right (t+j) (t+m)
    omega
  have left (i : Fin j) (k : Fin t) : a (t+(i.val+k.val)) = star (t+(i.val+k.val)) := by
    apply hprefix
    have := le_max_left (t+j) (t+m)
    omega
  have eqcut : cut a t j m = Matrix.fromBlocks A B C D := by
    ext i k
    rcases i with i|i <;> rcases k with k|k
    · exact lead i k
    · exact top i k
    · exact left i k
    · rfl
  have errorcut : cut (fun k => a k-star k) t j m =
      Matrix.fromBlocks (0 : Matrix (Fin t) (Fin t) K) 0 0 (D-Dstar) := by
    ext i k
    rcases i with i|i <;> rcases k with k|k
    · change a (i.val+k.val) - star (i.val+k.val) = 0
      rw [lead i k, sub_self]
    · change a (t+(i.val+k.val)) - star (t+(i.val+k.val)) = 0
      rw [top i k, sub_self]
    · change a (t+(i.val+k.val)) - star (t+(i.val+k.val)) = 0
      rw [left i k, sub_self]
    · rfl
  let : Invertible A := Matrix.invertibleOfIsUnitDet A hdet.isUnit
  rw [← cut_rank a t j m, ← cut_rank (fun k => a k-star k) t j m, eqcut, errorcut]
  rw [rank_diagonal_blocks, Matrix.rank_zero, zero_add]
  have hr : (Matrix.fromBlocks A B C Dstar).rank ≤ Fintype.card (Fin t) := by
    rw [Fintype.card_fin]
    exact (cut_rank star t j m).le.trans hbase
  simpa only [Fintype.card_fin] using rank_add_of_recurrent_base A B C D Dstar hr


/-- Exact core of the low-rank classification: a finite Hankel minor
of deficient rank splits into a recurrent hprefix and a terminal error.
For all `j+m` coefficients of a frequency, the untested last coefficient
is included in the terminal bound `rank+1-t`. -/
theorem deficient_hankel_prefix (a : ℕ → K) {j m : ℕ}
    (hj : j ≤ m) (hr : (hankel a j m).rank < j) :
    ∃ t ≤ (hankel a j m).rank, ∃ c : Fin t → K,
      RecursOn a c m ∧
      ∀ k < j+m-1-((hankel a j m).rank-t), a k = extend a c k := by
  classical
  obtain ⟨s, hs, cs, hrs⟩ := exists_short_recurrence a hr
  have ex : ∃ s, ∃ c : Fin s → K, RecursOn a c m := ⟨s,cs,hrs⟩
  let t := Nat.find ex
  have ht : t ≤ (hankel a j m).rank := (Nat.find_min' ex ⟨cs,hrs⟩).trans hs
  obtain ⟨c, hc⟩ := Nat.find_spec ex
  have minimal : ∀ s < t, ∀ d : Fin s → K, ¬ RecursOn a d m :=
    fun s hs d hd => Nat.find_min ex hs ⟨d,hd⟩
  let star := extend a c
  let err := fun n => a n - star n
  have lead := lead_det_ne_zero_of_shortest hc minimal
  have base : (hankel star j m).rank ≤ t := rank_le_of_recurs (extend_recurs a c) j m
  have hprefix : ∀ k < t + max j m, a k = star k := by
    rw [max_eq_right hj]
    intro k hk
    exact (extend_agrees hc k hk).symm
  have tx : t ≤ j := by omega
  have ty : t ≤ m := tx.trans hj
  have rankAdd : (hankel a j m).rank = t + (hankel err j m).rank := by
    obtain ⟨jj, hJ⟩ := Nat.exists_eq_add_of_le tx
    obtain ⟨mm, hM⟩ := Nat.exists_eq_add_of_le ty
    rw [hJ, hM] at base hprefix ⊢
    exact rank_add_of_prefix a star lead base hprefix
  refine ⟨t, ht, c, hc, fun k hk => ?_⟩
  by_contra bad
  have exerr : ∃ p, err p ≠ 0 := ⟨k, sub_ne_zero.mpr bad⟩
  let p := Nat.find exerr
  have ep : err p ≠ 0 := Nat.find_spec exerr
  have sz : p ≤ k := Nat.find_min' exerr (sub_ne_zero.mpr bad)
  have zero (i : ℕ) (hi : i < p) : err i = 0 := by
    by_contra nz
    exact Nat.find_min exerr hi nz
  have late : t+m ≤ p := by
    by_contra! earlier
    exact ep (sub_eq_zero.mpr (hprefix p (by rw [max_eq_right hj]; exact earlier)))
  let side := j+m-1-p
  have corner : side ≤ (hankel err j m).rank :=
    corner_rank_le err (by omega) (by omega) (by omega) zero ep
  omega


end SuperPolyChar2.Part53HankelCore

#print axioms SuperPolyChar2.Part53HankelCore.corner_rank_le


#print axioms SuperPolyChar2.Part53HankelCore.extend_agrees
#print axioms SuperPolyChar2.Part53HankelCore.recurs_row_combination


#print axioms SuperPolyChar2.Part53HankelCore.exists_short_recurrence
#print axioms SuperPolyChar2.Part53HankelCore.lead_det_ne_zero_of_shortest

#print axioms SuperPolyChar2.Part53HankelCore.rank_eliminate_lead

#print axioms SuperPolyChar2.Part53HankelCore.rank_add_of_recurrent_base
#print axioms SuperPolyChar2.Part53HankelCore.rank_le_of_recurs


#print axioms SuperPolyChar2.Part53HankelCore.rank_add_of_prefix

#print axioms SuperPolyChar2.Part53HankelCore.deficient_hankel_prefix

