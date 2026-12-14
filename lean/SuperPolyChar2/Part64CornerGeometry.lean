import SuperPolyChar2.Part63S94SpliceSupport
import SuperPolyChar2.Part63S94CornerActual

/-!
# Unequal-degree smooth-splice windows and exact finite-class geometry

The averaging degree is n-1 on the unreflected side. A reflected
short interval keeps n-1 free coefficients, including for full-degree
targets H. No reduction with a drop-two or smaller target is used here.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open SuperPolyChar2.Part63 SuperPolyChar2.Part63.S94Splice
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

omit [Fintype K] in
/-- Translate the entire lower-degree monic box by the genuine
full-degree target. -/
theorem monic_add_full {n : ℕ} {H F : K[X]}
    (hH : H.Monic) (dH : H.natDegree = n) (dF : F.natDegree < n) :
    (F+H).Monic ∧ (F+H).natDegree = n := by
  have hd : F.natDegree < H.natDegree := by rwa [dH]
  have hdeg : F.degree < H.degree := degree_le_natDegree.trans_lt (by
    rw [degree_eq_natDegree hH.ne_zero]; exact_mod_cast hd)
  refine ⟨?_, ?_⟩
  · rw [add_comm]
    exact hH.add_of_left hdeg
  · rw [natDegree_add_eq_right_of_natDegree_lt hd, dH]

omit [Fintype K] in
theorem equal_coprime_reflection (H F : K[X]) :
    IsCoprime H (F+H) ↔ IsCoprime H F := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a+b,b,by linear_combination h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a-b,b,by linear_combination h⟩

/-- Every translated lower-degree class has precisely q^(m-deg M)
points including the equality endpoint deg M = m. -/
theorem affine_class_card (m : ℕ) {M : K[X]} (H R : K[X]) (mm : M.Monic)
    (md : M.natDegree ≤ m) :
    ((univ : Finset (MonicDegK K m)).filter fun F => M ∣ F.val+H-R).card =
      qK K^(m-M.natDegree) := by
  have c := Part33a.card_monicDegK_ap_dvd (N:=m) (Q:=(1:K[X])) (C:=H-R) mm
    isCoprime_one_left md
  simpa only [sub_eq_add_neg,add_assoc,one_mul] using c

/-- The degree-n gate tag never divides the degree-(n-1) input. In
particular there is no assumption suppressing full-degree H. -/
theorem high_tag_empty {m : ℕ} {C : K[X]} (hc : m < C.natDegree) :
    ((univ : Finset (MonicDegK K m)).filter fun F => C ∣ F.val) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro F hf
  have hd := natDegree_le_of_dvd (mem_filter.mp hf).2 F.prop.1.ne_zero
  rw [F.prop.2] at hd
  omega

/-- P4: 4991 is the sharp real support threshold; eventual geometry
uses 5000 to keep both CRT margins and common corner windows. -/
theorem corner_scale_transfer {n k d : ℕ} (hn : 5000 ≤ n)
    (hk : n-1 ≤ k ∧ k ≤ n)
    (lo : (4991:ℝ)/10000 < (d:ℝ)/k) (hi : (d:ℝ)/k < 5009/10000) :
    InCorner n d := by
  have kr : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have nr : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have kl : (n:ℝ) - 1 ≤ k := by
    have p : n ≤ k+1 := by omega
    have pp : (n:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast p
    linarith
  have ku : (k:ℝ) ≤ n := by exact_mod_cast hk.2
  have nl : (5000:ℝ) ≤ n := by exact_mod_cast hn
  have L := (lt_div_iff₀ kr).mp lo
  have U := (div_lt_iff₀ kr).mp hi
  exact ⟨(le_div_iff₀ nr).mpr (by linarith), (div_le_iff₀ nr).mpr (by linarith)⟩

theorem collar_in_corner {n k d : ℕ} {x : ℝ} (hx : 20000 < x) (hn : 5000 ≤ n)
    (hk : n-1 ≤ k ∧ k ≤ n) (hd : d ≤ k) (h : hWeight x k d ≠ 0) :
    InCorner n d := by
  have z := hWeight_support hx (show 0<k by omega) hd h
  exact corner_scale_transfer hn hk (by linarith only [z.1]) (by linarith only [z.2])

theorem remainder_in_corner {n k d : ℕ} {x : ℝ} (hx : 20000 < x) (hn : 5000 ≤ n)
    (hk : n-1 ≤ k ∧ k ≤ n) (h : uWeight x k d ≠ 0) :
    InCorner n d := by
  have z := uWeight_support hx (show 0<k by omega) h
  exact corner_scale_transfer hn hk z.1 (by linarith only [z.2])

theorem reversed_remainder_in_corner {n k d : ℕ} {x : ℝ}
    (hx : 20000 < x) (hn : 5000 ≤ n)
    (hk : n-1 ≤ k ∧ k ≤ n) (hd : d ≤ k) (h : reverseWeight k (uWeight x k) d ≠ 0) :
    InCorner n d := by
  have z := reverse_uWeight_support hx (show 0<k by omega) hd h
  exact corner_scale_transfer hn hk (by linarith only [z.1]) z.2

/-- P4 in both orientations: Hδ(k) against the fixed smooth splice g(l)
is entirely in the pure CRT chamber on the m=n−1 grid. -/
theorem collar_splice_pure {n k l i j : ℕ} {x : ℝ}
    (hx : 20000 < x) (hn : 5000 ≤ n)
    (hk : n-1 ≤ k ∧ k ≤ n) (hl : n-1 ≤ l ∧ l ≤ n)
    (hi : i ≤ k) (hI : hWeight x k i ≠ 0) (hJ : gWeight l j ≠ 0) :
    i+j+n/2500 ≤ n-1 := by
  have kr : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have lr : 0 < (l:ℝ) := by exact_mod_cast (show 0<l by omega)
  have ku : (k:ℝ) ≤ n := by exact_mod_cast hk.2
  have lu : (l:ℝ) ≤ n := by exact_mod_cast hl.2
  have I := (div_lt_iff₀ kr).mp (hWeight_support hx (show 0<k by omega) hi hI).2
  have J := (div_lt_iff₀ lr).mp (gWeight_support hJ)
  have T : (2500:ℝ)*(n/2500:ℕ)≤n := by exact_mod_cast (show 2500*(n/2500)≤n by omega)
  have N : (5000:ℝ) ≤ n := by exact_mod_cast hn
  have z : (i:ℝ)+j+(n/2500:ℕ)+1 ≤ n := by linarith
  have zn : i+j+n/2500+1 ≤ n := by exact_mod_cast z
  omega

theorem unequal_corner_chamber {n i j r : ℕ} (hn : 5000 ≤ n)
    (_li : 499*n ≤ 1000*i) (ui : 1000*i ≤ 501*n)
    (lj : 499*n ≤ 1000*j) (uj : 1000*j ≤ 501*n)
    (sr : r ≤ n/2500) (cross : n-1 < i+j+r) :
    let s := n-1-i-r
    let b := j-s
    i+r ≤ n-1 ∧ 0 < s ∧ s < j ∧ 0 < b ∧ n-1+b = i+j+r ∧
      1250*b ≤ 3*n+1250 ∧ 400*b ≤ n+800 ∧ b ≤ n := by
  dsimp only
  omega

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.monic_add_full
#print axioms SuperPolyChar2.Part64.equal_coprime_reflection
#print axioms SuperPolyChar2.Part64.affine_class_card
#print axioms SuperPolyChar2.Part64.high_tag_empty
#print axioms SuperPolyChar2.Part64.corner_scale_transfer
#print axioms SuperPolyChar2.Part64.collar_in_corner
#print axioms SuperPolyChar2.Part64.remainder_in_corner
#print axioms SuperPolyChar2.Part64.reversed_remainder_in_corner
#print axioms SuperPolyChar2.Part64.collar_splice_pure
#print axioms SuperPolyChar2.Part64.unequal_corner_chamber
