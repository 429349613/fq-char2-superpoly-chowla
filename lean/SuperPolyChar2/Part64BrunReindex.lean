import SuperPolyChar2.Part64Definitions
import SuperPolyChar2.Part63CompactAxisBrunTags
import SuperPolyChar2.Part63CompactBrunExceptional

/-!
# Exact unequal-layer Brun reindexing (S101 §6, S104 §1.4)

The four moves are made on the original short row F and its long
complement, in this order. No symmetry of the two layers is used.
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part36b1b
open scoped Classical Topology
noncomputable section
attribute [local instance] fintypeMonicDegK

variable {K : Type*} [Field K] [Fintype K]
  {n d e u y z k : ℕ} {H : K[X]} {I : Finset K[X]}

/-- The left row is a full degree-(n−1) monic, not a depth-one slice
of the left row. The right row is its degree-n affine complement. -/
abbrev goldbachGatedBracket (n : ℕ) (H : K[X]) (A B : K[X] → ℝ) : ℝ :=
  movingGatedBracket (n-1) H A B

def goldbachCofactorCell (n : ℕ) (H : K[X]) (d e : ℕ) : ℝ :=
  goldbachGatedBracket n H (movingMuRow (n-1-d)) (movingMuRow (n-e))

omit [Fintype K] in
theorem brun_short_complement (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n) :
    ∀ F : MonicDegK K (n-1), (F.val+H).Monic ∧ (F.val+H).natDegree=n := by
  intro F
  have hd : F.val.degree < H.degree := by
    rw [degree_eq_natDegree F.property.1.ne_zero,degree_eq_natDegree hm.ne_zero,F.property.2,hH]
    exact (WithBot.coe_lt_coe (α:=ℕ)).mpr (by omega : n-1 < n)
  refine ⟨by rw [add_comm]; exact hm.add_of_left hd,?_⟩
  rw [add_comm,natDegree_add_eq_left_of_degree_lt hd,hH]

/-- The true raw cofactor cell in the original row order. -/
theorem goldbach_cofactor_plain (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (hd : d ≤ n-1) (he : e ≤ n) :
    goldbachCofactorCell n H d e =
      goldbachGatedBracket n H (compactBrunPlain d) (compactBrunPlain e) := by
  unfold goldbachCofactorCell goldbachGatedBracket movingGatedBracket
  refine sum_congr rfl fun F _ => ?_
  obtain ⟨hgm,hgd⟩ := brun_short_complement hn hm hH F
  rw [compactBrunRow_mu F.property.1 F.property.2 hd,compactBrunRow_mu hgm hgd he]

/-- The four moved terms, without using shift symmetry. In particular,
the first and last term are in the original, not reflected, order. -/
def goldbachBrunFour (n d e u y z : ℕ) (H : K[X]) : ℝ :=
  let I := compactBrunBand K y z
  ∑ k ∈ range (24*u*z+1),
    (goldbachGatedBracket n H (compactBrunDown I (24*u) d k) (compactBrunPlain e) +
     goldbachGatedBracket n H (compactBrunShort I (24*u) d) (compactBrunDown I (24*u) e k) +
     goldbachGatedBracket n H (compactBrunUp I (24*u) d k) (compactBrunShort I (24*u) e) +
     goldbachGatedBracket n H (compactBrunDouble I (24*u) d) (compactBrunUp I (24*u) e k))

def goldbachBrunRestoration (n d e u y z : ℕ) (H : K[X]) : ℝ :=
  ∑ F : MonicDegK K (n-1), if IsCoprime H F.val then
    compactBrunCorrection (compactBrunBand K y z) (24*u) z d e F.val (F.val+H) else 0

private theorem gb_brun_ite_sum {ι : Type*} (S : Finset ι) (p : Prop) [Decidable p]
    (a : ι → ℝ) : (if p then ∑ x ∈ S,a x else 0) = ∑ x ∈ S, if p then a x else 0 := by
  by_cases hp : p <;> simp [hp]

theorem goldbachBrunFour_eq (n d e u y z : ℕ) (H : K[X]) :
    goldbachBrunFour n d e u y z H =
      ∑ F : MonicDegK K (n-1), if IsCoprime H F.val then
        compactBrunFourAt (compactBrunBand K y z) (24*u) z d e F.val (F.val+H) else 0 := by
  unfold goldbachBrunFour compactBrunFourAt goldbachGatedBracket movingGatedBracket
  simp only [gb_brun_ite_sum,sum_comm (s := (univ : Finset (MonicDegK K (n-1))))]
  apply sum_congr rfl
  intro k _
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun F _ => ?_
  by_cases h : IsCoprime H F.val <;> simp only [h,ite_true,ite_false,add_zero]

/-- Branch five is precisely the original finite CRT-layer sum at N=n−1,
with the degree-n target unchanged. All four local prime cases persist. -/
theorem goldbach_brun_reindex (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (hd : d ≤ n-1) (he : e ≤ n) (hfit : 24*u*z ≤ min d e) :
    goldbachCofactorCell n H d e =
      compactBrunFifth (n-1) d e u y z H -
        goldbachBrunFour n d e u y z H + goldbachBrunRestoration n d e u y z H := by
  let I := compactBrunBand K y z
  rw [goldbach_cofactor_plain hn hm hH hd he,compactBrun_fifth_eq_bracket,goldbachBrunFour_eq,
    goldbachBrunRestoration]
  simp only [goldbachGatedBracket,movingGatedBracket,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun F _ => ?_
  obtain ⟨hg,_⟩ := brun_short_complement hn hm hH F
  have hI (P : K[X]) (hp : P ∈ I) : P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z := by
    obtain ⟨hm,hi,_,hz⟩ := mem_compactBrunBand.mp hp
    exact ⟨hm,hi,hz⟩
  by_cases hc : IsCoprime H F.val
  · simp only [hc,ite_true]
    exact compactBrun_pointwise hI F.property.1 hg
      ((le_min_iff.mp hfit).1) ((le_min_iff.mp hfit).2)
  · simp [hc]

/-- The exact thin seam uses different upper cutoffs, even in the finite
definition (not merely up to O(1)). -/
def goldbachThinSeam (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range n) ×ˢ (range (n+1))).filter fun p =>
    n ≤ 10*p.1 ∧ n ≤ 10*p.2 ∧
    (p.1:ℝ) ≤ (1/2-δ)*((n-1:ℕ):ℝ) ∧ (p.2:ℝ) ≤ (1/2-δ)*(n:ℝ) ∧
    p.1 ≤ p.2 + 6*(Nat.clog 2 n)^4 ∧ p.2 ≤ p.1 + 6*(Nat.clog 2 n)^4

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.brun_short_complement
#print axioms SuperPolyChar2.Part64.goldbach_cofactor_plain
#print axioms SuperPolyChar2.Part64.goldbachBrunFour_eq
#print axioms SuperPolyChar2.Part64.goldbach_brun_reindex
