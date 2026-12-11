import SuperPolyChar2.Part53MixedActualAssembly
import SuperPolyChar2.Part53ExactHeight

namespace SuperPolyChar2.Part53ActualCellBudget
open Finset Polynomial Char2Chowla.Part27a1
open Part53MixedActualAssembly Part53HayesBinary Part53ActualFrequencyBridge
open Part53PrincipalBand Part53ArithmeticBoxes
open scoped Classical
noncomputable section
attribute [local instance] fintypeMonicDegK

abbrev F := ZMod 2

abbrev Cell := Σ d : ℕ, Σ k : ℕ, Σ M : MonicDegK F d, AdjoinRoot M.val × Digits k

def cells (w D : ℕ) : Finset Cell :=
  (range (D+1)).sigma fun d => (range (D+1)).sigma fun k =>
    if w < d+k ∧ d+k ≤ D then
      univ.sigma fun M : MonicDegK F d =>
        let := Part46l4.residueFintype M.property.1
        univ
    else ∅

def key {n : ℕ} {i : Digits n} (m : Mode n i) : Cell :=
  ⟨m.M.natDegree,m.k,⟨m.M,m.monic,rfl⟩,AdjoinRoot.mk m.M m.a,m.b⟩

def decodeCell (n : ℕ) (c : Cell) : Digits n :=
  fun i => ratBit c.2.2.1.val (residueNumerator c.2.2.2.1) i.val + upperBit c.2.2.2.2 i

theorem decode_key {n : ℕ} {i : Digits n} (m : Mode n i) :
    decodeCell n (key m)=i := by
  funext j
  change ratBit m.M (residueNumerator (AdjoinRoot.mk m.M m.a)) j.val + upperBit m.b j=i j
  rw [ratBit_residue_mk m.monic]
  exact (m.expand j).symm

theorem key_mem {n w D : ℕ} {i : Digits n} (m : Mode n i)
    (low : w < m.M.natDegree+m.k) (high : m.M.natDegree+m.k ≤ D) :
    key m∈cells w D := by
  unfold cells key
  simp only [mem_sigma,mem_range]
  rw [ite_eq_left ⟨low,high⟩]
  let := Part46l4.residueFintype m.monic
  exact ⟨by omega,by omega,mem_sigma.mpr ⟨mem_univ _,mem_univ _⟩⟩

def mass (c : Cell) : ℝ := principalCell c.2.2.1.property.1 c.2.2.2.1 c.2.2.2.2

theorem mass_nonneg (c : Cell) : 0 ≤ mass c := by
  unfold mass principalCell
  split <;> positivity

theorem sum_mass_cells (w D : ℕ) :
    ∑ c∈cells w D,mass c = principalWindow w D := by
  unfold cells principalWindow
  simp only [sum_sigma]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro k _
  split
  · rw [sum_sigma]
    unfold principalLayer
    apply sum_congr rfl
    intro M _
    let := Part46l4.residueFintype M.property.1
    rw [Fintype.sum_prod_type]
    rfl
  · simp

theorem card_cells (w D : ℕ) :
    (cells w D).card ≤ (D+1)^2*(2:ℕ)^(2*D) := by
  unfold cells
  simp only [card_sigma]
  refine le_trans ?_ (actual_window_parameter_bound w D)
  apply sum_le_sum
  intro d _
  apply sum_le_sum
  intro k _
  split
  · rw [card_sigma]
    apply sum_le_sum
    intro M _
    let := Part46l4.residueFintype M.property.1
    rw [card_univ,Fintype.card_prod]
  · simp

theorem actual_window_budgets {n w D : ℕ} (S : Finset (Digits n))
    (m : ∀ i : Digits n, Mode n i)
    (window : ∀ i∈S, w < (m i).M.natDegree+(m i).k ∧ (m i).M.natDegree+(m i).k ≤ D)
    (unit : ∀ i∈S, IsUnit (AdjoinRoot.mk (m i).M (m i).a))
    (height : ∀ i∈S, (m i).k=0 ∨ (m i).b≠0) :
    S.card ≤ (D+1)^2*(2:ℕ)^(2*D) ∧
      (∑ i∈S,((m i).principal)^4) ≤ principalWindow w D := by
  let f := fun i : Digits n => key (m i)
  have inj : Function.Injective f := by
    intro i j eq
    have e := congrArg (decodeCell n) eq
    simpa only [f,decode_key] using e
  have sub : S.image f ⊆ cells w D := by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    exact key_mem (m i) (window i hi).1 (window i hi).2
  constructor
  · exact ((card_image_of_injective S inj).ge.trans (card_le_card sub)).trans (card_cells w D)
  · rw [←sum_mass_cells]
    apply sum_le_sum_of_injOn f inj.injOn sub
    · intro i hi
      unfold f key mass principalCell Mode.principal
      rw [ite_eq_left ⟨unit i hi,height i hi⟩]
    · intro c _ _
      exact mass_nonneg c


/-- A reduced mode with exact infinity depth (not a padded height). -/
def Exact {n : ℕ} {i : Digits n} (m : Mode n i) : Prop :=
  IsUnit (AdjoinRoot.mk m.M m.a) ∧
  (∀ _ : 0 < m.k, Part53HayesActualMass.digitWeight m.b m.k=1)

theorem exact_of_bounded_mode {n D : ℕ} {i : Digits n} (m : Mode n i)
    (kn : m.k ≤ n) (W : m.M.natDegree+m.k ≤ D) :
    ∃ j : Mode n i, j.M.natDegree+j.k ≤ D ∧ Exact j := by
  have pref : ∀ a : Fin n, a.val < n-m.k → i a=ratBit m.M m.a a.val := by
    intro a ha
    rw [m.expand a,upperBit_zero_below m.b a ha,add_zero]
  obtain ⟨N,c,hN,hu,sz,b,hb⟩ := reduced_rational_and_tail m.monic kn i pref
  obtain ⟨l,_,v,hv,ev,last⟩ := Part53ExactHeight.trim_budget kn N.natDegree (sz.trans W) b
  refine ⟨⟨l,N,hN,c,v,?_⟩,hv,hu,?_⟩
  · intro a
    rw [ev a]
    exact hb a
  · intro lp
    change 0 < l at lp
    rcases last with h|h
    · omega
    · exact h

theorem exact_height_nonzero {n : ℕ} {i : Digits n} {m : Mode n i} (h : Exact m) :
    m.k=0 ∨ m.b≠0 := by
  by_cases z : m.k=0
  · exact Or.inl z
  · right
    intro b0
    have q := h.2 (Nat.pos_of_ne_zero z)
    rw [b0] at q
    unfold Part53HayesActualMass.digitWeight at q
    simp at q

/-- Fixed arithmetic off-box set forces strict lower conductor. -/
theorem exact_offbox {n D w : ℕ} {i : Digits n} {W : F[X]} (wn : w ≤ n)
    (divides : ∀ M : F[X], M.Monic → M.natDegree ≤ w → M∣W)
    (off : i∉Part53BoxParseval.retained (boxMap W wn).ker)
    (m : Mode n i) (kn : m.k ≤ n) (hi : m.M.natDegree+m.k ≤ D) :
    ∃ j : Mode n i, (w < j.M.natDegree+j.k ∧ j.M.natDegree+j.k ≤ D) ∧ Exact j := by
  obtain ⟨j,jhi,jex⟩ := exact_of_bounded_mode m kn hi
  refine ⟨j,⟨?_,jhi⟩,jex⟩
  by_contra! low
  apply off
  have r := low_conductor_retained j.monic (divides j.M j.monic (by omega)) wn low j.a j.b
  have eq : i=(fun a : Fin n => ratBit j.M j.a a.val+upperBit j.b a) := funext j.expand
  rwa [eq]

private theorem mode_default {n : ℕ} (i : Digits n) : Nonempty (Mode n i) := by
  obtain ⟨b,h⟩ := upperBit_surj_onto_tail (le_refl n) i (by intro a h; omega)
  refine ⟨⟨n,1,monic_one,0,b,?_⟩⟩
  intro j
  rw [h]
  simp [ratBit]

theorem choose_offbox_modes {n w D : ℕ} {W : F[X]} (wn : w ≤ n)
    (S : Finset (Digits n))
    (divides : ∀ M : F[X], M.Monic → M.natDegree ≤ w → M∣W)
    (off : ∀ i∈S, i∉Part53BoxParseval.retained (boxMap W wn).ker)
    (bounded : ∀ i∈S, ∃ m : Mode n i, m.k ≤ n ∧ m.M.natDegree+m.k ≤ D) :
    ∃ m : ∀ i : Digits n, Mode n i,
      ∀ i∈S, (w < (m i).M.natDegree+(m i).k ∧ (m i).M.natDegree+(m i).k ≤ D) ∧ Exact (m i) := by
  have H (i : Digits n) (hi : i∈S) :
      ∃ j : Mode n i, (w < j.M.natDegree+j.k ∧ j.M.natDegree+j.k ≤ D) ∧ Exact j := by
    obtain ⟨m,mk,ms⟩ := bounded i hi
    exact exact_offbox wn divides (off i hi) m mk ms
  refine ⟨fun i => if hi : i∈S then Classical.choose (H i hi) else Classical.choice (mode_default i),?_⟩
  intro i hi
  simpa only [dite_eq_left hi] using Classical.choose_spec (H i hi)


end
end SuperPolyChar2.Part53ActualCellBudget
#print axioms SuperPolyChar2.Part53ActualCellBudget.actual_window_budgets
#print axioms SuperPolyChar2.Part53ActualCellBudget.choose_offbox_modes

