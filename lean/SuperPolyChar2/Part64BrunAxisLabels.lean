import SuperPolyChar2.Part64BrunAxisOne
import SuperPolyChar2.Part64BrunAxisTwo
import SuperPolyChar2.Part63CompactAxisFrobenius

/-!
# Actual signed short tags for both orientations

The labels E depend at most on M in Orientation 1 and at most on D in
Orientation 2, not on the varying cofactor. All four routes use a common
divisor-count bound τ². The fourth route retains μ(E).
-/
namespace SuperPolyChar2.Part64
open Polynomial Finset Filter Part63 Part36b1b Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open scoped Classical Topology
noncomputable section
attribute [local instance] fintypeMonicDegK
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {n d e y z R k : ℕ} {H : K[X]} {I : Finset K[X]}

/-- Actual admissible long-axis coefficients with exponent two. -/
def BrunAxisWeights (a b z : ℕ) (α β : K[X] → ℂ)
    (S : K[X] → Finset K[X]) (ξ : K[X] → K[X] → ℂ) : Prop :=
    (∀ A : MonicDegK K a, ‖α A.val‖ ≤ compactDivisorMass A.val ^ 2) ∧
    (∀ D : MonicDegK K b, ‖β D.val‖ ≤ compactDivisorMass D.val ^ 2) ∧
    (∀ M, ∀ E ∈ S M, E.Monic ∧ E.natDegree ≤ z) ∧
    (∀ M, ∀ E ∈ S M, ‖ξ M E‖ ≤ compactDivisorMass M ^ 2 * compactDivisorMass E ^ 2)

def GoldbachBrunOneShape (n : ℕ) (H : K[X]) (d e z : ℕ) (b : ℝ) : Prop :=
  ∃ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (ξ : K[X] → K[X] → ℂ),
    BrunAxisWeights (n-1-d) d z α β L ξ ∧
      (b:ℂ) = axisOneSourceSum n H d e α β (compactAxisShortTag L ξ)

def GoldbachBrunTwoShape (n : ℕ) (H : K[X]) (d e z : ℕ) (b : ℝ) : Prop :=
  ∃ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (ξ : K[X] → K[X] → ℂ),
    BrunAxisWeights (n-e) e z α β L ξ ∧
      (b:ℂ) = axisTwoSourceSum n H d e α β (compactAxisShortTag L ξ)

omit [CharP K 2] in
private theorem gb_brun_tau_one {F : K[X]} (hf : F.Monic) : 1 ≤ compactDivisorMass F ^ 2 :=
  one_le_pow₀ (compactDivisorMass_one_le hf.ne_zero)

omit [CharP K 2] in
private theorem gb_brun_tau_short {F : K[X]} (R : ℕ)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P) (hF : F.Monic) :
    |compactBrunU I R F| ≤ compactDivisorMass F ^ 2 := by
  rw [sq]
  exact (compactBrunU_axis_bound R hI hF).trans (le_mul_of_one_le_right
    (compactDivisorMass_nonneg F) (compactDivisorMass_one_le hF.ne_zero))

private def gbBrunLabels (S : Finset K[X]) (M : K[X]) : Finset K[X] :=
  if M.Monic then S else ∅

private def gbBrunXi (γ c : K[X] → ℝ) (M E : K[X]) : ℂ := (γ M:ℂ)*(c E:ℂ)

omit [CharP K 2] in
private theorem gb_brun_weights (a b : ℕ) (β γ : K[X] → ℝ) (S : Finset K[X]) (c : K[X] → ℝ)
    (hβ : ∀ D : K[X], D.Monic → |β D| ≤ compactDivisorMass D ^ 2)
    (hγ : ∀ M : K[X], M.Monic → |γ M| ≤ compactDivisorMass M ^ 2)
    (hS : ∀ E ∈ S, E.Monic ∧ E.natDegree ≤ z) (hc : ∀ E ∈ S, |c E| ≤ 1) :
    BrunAxisWeights a b z (fun A => (muK A:ℂ)) (fun D => (β D:ℂ))
      (gbBrunLabels S) (gbBrunXi γ c) := by
  have hmem (M E : K[X]) (he : E ∈ gbBrunLabels S M) : M.Monic ∧ E ∈ S := by
    by_cases hm : M.Monic
    · exact ⟨hm,by simpa only [gbBrunLabels,ite_eq_left hm] using he⟩
    · simp [gbBrunLabels,hm] at he
  refine ⟨?_,?_,fun M E he => hS E (hmem M E he).2,?_⟩
  · intro A
    refine le_trans ?_ (gb_brun_tau_one A.property.1)
    rw [Complex.norm_intCast]
    exact_mod_cast abs_muK_le_one A.val
  · intro D
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hβ D.val D.property.1
  · intro M E he
    obtain ⟨hm,hs⟩ := hmem M E he
    simp only [gbBrunXi,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hγ M hm) ((hc E hs).trans (gb_brun_tau_one (hS E hs).1))
      (abs_nonneg _) (sq_nonneg _)

omit [Fintype K] [CharP K 2] in
private theorem gb_brun_tag_eq {M B : K[X]} (hm : M.Monic) (γ κ : K[X] → ℝ)
    (S : Finset K[X]) (c : K[X] → ℝ) (hκ : ∀ F : K[X], κ F = ∑ E ∈ S.filter (fun E => E ∣ F), c E) :
    (γ M:ℂ)*(κ B:ℂ) = compactAxisShortTag (gbBrunLabels S) (gbBrunXi γ c) M B := by
  simp only [compactAxisShortTag,gbBrunLabels,ite_eq_left hm,gbBrunXi,hκ,Complex.ofReal_sum,mul_sum]

set_option maxHeartbeats 600000 in
omit [CharP K 2] in
theorem goldbach_brun_oneShape (hd : d ≤ n-1) (β γ κ : K[X] → ℝ)
    (S : Finset K[X]) (c : K[X] → ℝ)
    (hβ : ∀ D : K[X], D.Monic → |β D| ≤ compactDivisorMass D ^ 2)
    (hγ : ∀ M : K[X], M.Monic → |γ M| ≤ compactDivisorMass M ^ 2)
    (hS : ∀ E ∈ S, E.Monic ∧ E.natDegree ≤ z) (hc : ∀ E ∈ S, |c E| ≤ 1)
    (hκ : ∀ F : K[X], κ F = ∑ E ∈ S.filter (fun E => E ∣ F), c E) :
    GoldbachBrunOneShape n H d e z (goldbachGatedBracket n H
      (compactBrunRow d β compactBrunMu)
      (compactBrunRow e γ (fun B => compactBrunMu B*κ B))) := by
  refine ⟨fun A => (muK A:ℂ),fun D => (β D:ℂ),gbBrunLabels S,gbBrunXi γ c,
    gb_brun_weights _ _ β γ S c hβ hγ hS hc,?_⟩
  rw [goldbach_brun_axisOne hd]
  unfold axisOneSourceSum
  refine sum_congr rfl fun D _ => sum_congr rfl fun A _ => sum_congr rfl fun M hM => ?_
  by_cases h : IsCoprime H A.val
  · rw [ite_eq_left h,ite_eq_left h]
    dsimp only
    simp only [compactBrunMu,Complex.ofReal_intCast]
    rw [gb_brun_tag_eq (mem_compactBrunDivs.mp (mem_filter.mp hM).1).1 γ κ S c hκ]
  · simp [h]

set_option maxHeartbeats 600000 in
theorem goldbach_brun_twoShape (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (he : e ≤ n) (β γ κ : K[X] → ℝ) (S : Finset K[X]) (c : K[X] → ℝ)
    (hβ : ∀ M : K[X], M.Monic → |β M| ≤ compactDivisorMass M ^ 2)
    (hγ : ∀ D : K[X], D.Monic → |γ D| ≤ compactDivisorMass D ^ 2)
    (hS : ∀ E ∈ S, E.Monic ∧ E.natDegree ≤ z) (hc : ∀ E ∈ S, |c E| ≤ 1)
    (hκ : ∀ F : K[X], κ F = ∑ E ∈ S.filter (fun E => E ∣ F), c E) :
    GoldbachBrunTwoShape n H d e z (goldbachGatedBracket n H
      (compactBrunRow d γ (fun A => compactBrunMu A*κ A))
      (compactBrunRow e β compactBrunMu)) := by
  refine ⟨fun B => (muK B:ℂ),fun M => (β M:ℂ),gbBrunLabels S,gbBrunXi γ c,
    gb_brun_weights _ _ β γ S c hβ hγ hS hc,?_⟩
  rw [goldbach_brun_axisTwo hn hm hH he]
  unfold axisTwoSourceSum
  refine sum_congr rfl fun M _ => congrArg (_ * ·) ?_
  refine sum_congr rfl fun D _ => sum_congr rfl fun B _ => ?_
  split_ifs <;> try rfl
  exact congrArg (_ * ·) (gb_brun_tag_eq D.property.1 γ κ S c hκ)

omit [Fintype K] [CharP K 2] in
private theorem gb_brun_ones_label {F : K[X]} :
    (1:ℝ) = ∑ _E ∈ ({1} : Finset K[X]).filter (fun E => E ∣ F), (1:ℝ) := by
  rw [sum_filter,sum_singleton,ite_eq_left (one_dvd _)]

omit [Fintype K] [CharP K 2] in
private theorem gb_brun_down_labels (R k : ℕ) (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P)
    (F : K[X]) :
    compactBrunTagsOn I R k (fun _ => 1) F =
      ∑ _E ∈ (compactBrunTagPolys I R k).filter (fun E => E ∣ F), (1:ℝ) := by
  rw [compactBrunTagsOn_poly_sum R k hI,sum_filter]

omit [CharP K 2] in
theorem goldbach_brun_plain_one (hd : d ≤ n-1) :
    GoldbachBrunOneShape n H d e 0
      (goldbachGatedBracket n H (compactBrunPlain d) (compactBrunPlain e)) := by
  simpa only [compactBrunPlain,mul_one] using
    goldbach_brun_oneShape (e:=e) (H:=H) (z:=0) hd (fun _ => 1) (fun _ => 1) (fun _ => 1)
      {1} (fun _ => 1)
      (fun _ hm => by simpa using gb_brun_tau_one hm)
      (fun _ hm => by simpa using gb_brun_tau_one hm)
      (by simp) (by simp) (fun _ => gb_brun_ones_label)

theorem goldbach_brun_plain_two (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n) (he : e ≤ n) :
    GoldbachBrunTwoShape n H d e 0
      (goldbachGatedBracket n H (compactBrunPlain d) (compactBrunPlain e)) := by
  simpa only [compactBrunPlain,mul_one] using
    goldbach_brun_twoShape (d:=d) (z:=0) hn hm hH he (fun _ => 1) (fun _ => 1) (fun _ => 1)
      {1} (fun _ => 1)
      (fun _ hm => by simpa using gb_brun_tau_one hm)
      (fun _ hm => by simpa using gb_brun_tau_one hm)
      (by simp) (by simp) (fun _ => gb_brun_ones_label)

set_option maxHeartbeats 800000 in
/-- Exact S101 routing: first/fourth via Orientation 2, second/third
via Orientation 1. The untouched coordinates are not interchanged. -/
theorem goldbach_brun_four_shapes (hn : 1 ≤ n) (hm : H.Monic) (hH : H.natDegree=n)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z)
    (hk : k ≤ R*z) (hd : d+k ≤ n-1) (he : e+k ≤ n) :
    GoldbachBrunTwoShape n H (d-k) e (R*z)
      (goldbachGatedBracket n H (compactBrunDown I R d k) (compactBrunPlain e)) ∧
    GoldbachBrunOneShape n H d (e-k) (R*z)
      (goldbachGatedBracket n H (compactBrunShort I R d) (compactBrunDown I R e k)) ∧
    GoldbachBrunOneShape n H (d+k) e (R*z)
      (goldbachGatedBracket n H (compactBrunUp I R d k) (compactBrunShort I R e)) ∧
    GoldbachBrunTwoShape n H d (e+k) (R*z)
      (goldbachGatedBracket n H (compactBrunDouble I R d) (compactBrunUp I R e k)) := by
  have hIp (P : K[X]) (hp : P ∈ I) := And.intro (hI P hp).1 (hI P hp).2.1
  have hIz (P : K[X]) (hp : P ∈ I) := And.intro (hI P hp).1 (hI P hp).2.2
  have hU (F : K[X]) (hm : F.Monic) := gb_brun_tau_short R hIp hm
  have hT (F : K[X]) (hm : F.Monic) := compactBrunUp_axis_bound R k hIp hm
  have htag (E : K[X]) (hE : E ∈ compactBrunTagPolys I R k) :
      E.Monic ∧ E.natDegree ≤ R*z := by
    obtain ⟨he,_,hd⟩ := compactBrunTagPolys_spec hIp hE
    exact ⟨he,hd.trans_le hk⟩
  refine ⟨?_,?_,?_,?_⟩
  · exact goldbach_brun_twoShape hn hm hH (show e ≤ n by omega) (fun _ => 1)
      (fun _ => 1) (compactBrunTagsOn I R k (fun _ => 1))
      (compactBrunTagPolys I R k) (fun _ => 1)
      (fun _ hm => by simpa using gb_brun_tau_one hm)
      (fun _ hm => by simpa using gb_brun_tau_one hm) htag (by simp)
      (gb_brun_down_labels R k hIp)
  · exact goldbach_brun_oneShape (show d ≤ n-1 by omega) (compactBrunU I R)
      (fun _ => 1) (compactBrunTagsOn I R k (fun _ => 1))
      (compactBrunTagPolys I R k) (fun _ => 1) hU
      (fun _ hm => by simpa using gb_brun_tau_one hm) htag (by simp)
      (gb_brun_down_labels R k hIp)
  · simpa only [compactBrunShort,compactBrunUp,mul_one] using
      goldbach_brun_oneShape (e:=e) (H:=H) (z:=R*z) hd
        (compactBrunTagsOn I R k (compactBrunU I R)) (compactBrunU I R) (fun _ => 1)
        {1} (fun _ => 1) hT hU (by simp) (by simp) (fun _ => gb_brun_ones_label)
  · exact goldbach_brun_twoShape hn hm hH he
      (compactBrunTagsOn I R k (compactBrunU I R)) (compactBrunU I R) (compactBrunU I R)
      (compactBrunAxisAll I R) (fun E => (muK E:ℝ)) hT hU
      (fun E hE => ⟨(compactBrunAxisAll_spec hIp hE).1,compactBrunAxisAll_degree hIz hE⟩)
      (fun E _ => by exact_mod_cast abs_muK_le_one E)
      (compactBrunU_axis_labels R hIp)

end
end SuperPolyChar2.Part64

#print axioms SuperPolyChar2.Part64.gb_brun_weights
#print axioms SuperPolyChar2.Part64.gb_brun_tag_eq
#print axioms SuperPolyChar2.Part64.goldbach_brun_oneShape
#print axioms SuperPolyChar2.Part64.goldbach_brun_twoShape
#print axioms SuperPolyChar2.Part64.goldbach_brun_plain_one
#print axioms SuperPolyChar2.Part64.goldbach_brun_plain_two
#print axioms SuperPolyChar2.Part64.goldbach_brun_four_shapes
