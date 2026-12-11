import SuperPolyChar2.Part53ArithmeticBoxDensity
import SuperPolyChar2.Part53TypicalSingularTail
import SuperPolyChar2.Part53FixedRoughBinPrime

/-! # Actual moving principal multiplier versus the full finite singular product -/
namespace SuperPolyChar2.Part53MovingSingularBridge
open Polynomial Finset Filter Char2Chowla.Part27a1
open Part53ArithmeticBoxes Part53HayesBinary Part53ArithmeticBoxDensity
open Part53MovingBoxes Part53TypicalSingularTail
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 900000

def screen (S : Finset B[X]) (m : ↥S → ℕ) : B[X] :=
  ∏ P : ↥S, P.val^(m P+1)

theorem screen_monic (S : Finset B[X]) (m : ↥S → ℕ)
    (pm : ∀ P ∈ S, P.Monic) : (screen S m).Monic :=
  monic_prod_of_monic _ _ (fun P _ => (pm P.val P.property).pow _)

/-- True normalized residue/top box count ratio for the passed factors.
Exponents and digit height are genuine inputs, though they cancel in
the ratio. The separate monic-layer pullback needs the degree-size gate. -/
def actualMultiplier (S : Finset B[X]) (m : ↥S → ℕ)
    (pm : ∀ P ∈ S, P.Monic) (height : ℕ) (h : B[X]) : ℝ :=
  let _ : Fintype (AdjoinRoot (screen S m)) := Part46l4.residueFintype (screen_monic S m pm)
  multiplier height (AdjoinRoot.mk (screen S m) h)

theorem actualMultiplier_eq_singular (S : Finset B[X]) (m : ↥S → ℕ)
    (pm : ∀ P ∈ S, P.Monic) (pi : ∀ P ∈ S, Irreducible P)
    (height : ℕ) (h : B[X]) :
    actualMultiplier S m pm height h=singularTail S h := by
  let _ : ∀ i : ↥S, Fact (Irreducible i.val) := fun i => ⟨pi i.val i.property⟩
  let _ : ∀ i : ↥S, Fintype (AdjoinRoot i.val) :=
    fun i => Part46l4.residueFintype (pm i.val i.property)
  let _ : ∀ i : ↥S, Fintype (AdjoinRoot (i.val^(m i+1))) :=
    fun i => Part46l4.residueFintype ((pm i.val i.property).pow _)
  let _ : Fintype (AdjoinRoot (∏ i : ↥S, i.val^(m i+1))) :=
    Part46l4.residueFintype (screen_monic S m pm)
  have cop : Pairwise (Function.onFun IsCoprime (fun p : ↥S => p.val)) := by
    intro p q ne
    apply (pi p.val p.property).coprime_iff_not_dvd.mpr
    intro d
    exact ne (Subtype.ext (eq_of_monic_of_associated (pm p.val p.property)
      (pm q.val q.property) ((pi p.val p.property).associated_of_dvd (pi q.val q.property) d)))
  have E := primePower_multiplier_shift (fun P : ↥S => P.val) m
    (fun P => pm P.val P.property) cop height h
  change _ = ∏ P ∈ S, Part53AbsoluteRayBins.singular (2^P.natDegree:ℝ) (decide (P ∣ h))
  rw [Finset.prod_subtype S (fun P : B[X] => Iff.rfl)]
  exact E

/-- The binary admissibility condition used by the certified 1/4 density
prevents the zero local factors in any passed prime set. -/
theorem binary_linear_dvd {P h : B[X]} (pm : P.Monic) (d : P.natDegree=1)
    (adm : (X*(X+1):B[X]) ∣ h) : P ∣ h := by
  have E := pm.eq_X_add_C d
  rcases (by decide : ∀ c : B,c=0 ∨ c=1) (P.coeff 0) with z|o
  · rw [E,z,C_0,add_zero]
    exact (dvd_mul_right _ _).trans adm
  · rw [E,o,C_1]
    exact (dvd_mul_left _ _).trans adm

theorem actualMultiplier_admissible_lower (S : Finset B[X]) (m : ↥S → ℕ)
    (pm : ∀ P ∈ S, P.Monic) (pi : ∀ P ∈ S, Irreducible P)
    (height : ℕ) {h : B[X]} (adm : (X*(X+1):B[X]) ∣ h) :
    (1:ℝ)/9 ≤ actualMultiplier S m pm height h := by
  rw [actualMultiplier_eq_singular S m pm pi]
  exact Part53AbsoluteRayBins.monic_singular_one_ninth S (fun P => decide (P ∣ h))
    (by norm_num [ZMod.card]) pm (fun P hp => (pi P hp).natDegree_pos)
    (fun _ P hp d => decide_eq_true (binary_linear_dvd (pm P hp) d adm))

def full (n : ℕ) : Finset B[X] :=
  Part53FixedRoughBinPrime.primesUpTo (K:=B) (n-1)

def passed (n w : ℕ) : Finset B[X] := (full n).filter (fun P => P.natDegree≤w)

def omitted (n w : ℕ) : Finset B[X] := (full n).filter (fun P => ¬P.natDegree≤w)

theorem passed_monic (n w : ℕ) (P : B[X]) (hp : P∈passed n w) : P.Monic :=
  (Part53FixedRoughBinPrime.mem_primesUpTo.mp (mem_filter.mp hp).1).1

theorem passed_irreducible (n w : ℕ) (P : B[X]) (hp : P∈passed n w) : Irreducible P :=
  (Part53FixedRoughBinPrime.mem_primesUpTo.mp (mem_filter.mp hp).1).2.1

/-- Actual full finite product / actual moving box ratio is precisely
the omitted-prime product on the admissible shifts. -/
theorem full_div_actual_eq_tail (n w : ℕ) (m : ↥(passed n w) → ℕ)
    (height : ℕ) {h : B[X]} (adm : (X*(X+1):B[X]) ∣ h) :
    singularTail (full n) h /
      actualMultiplier (passed n w) m (passed_monic n w) height h =
      singularTail (omitted n w) h := by
  have good := actualMultiplier_admissible_lower (passed n w) m
    (passed_monic n w) (passed_irreducible n w) height adm
  apply (div_eq_iff (show actualMultiplier (passed n w) m (passed_monic n w) height h≠0
    by linarith)).mpr
  rw [actualMultiplier_eq_singular _ _ (passed_monic n w) (passed_irreducible n w),mul_comm]
  unfold singularTail passed omitted
  exact (prod_filter_mul_prod_filter_not _ _ _).symm

/-- Actual moving-box multiplier compared to the truncated full series,
in probability on the genuine binary admissible shifts. Prime-power
exponents and top heights may vary with n: they cancel exactly. -/
theorem binary_moving_relative_tendsto
    (w height : ℕ → ℕ) (wlim : Tendsto w atTop atTop)
    (m : ∀ n, ↥(passed n (w n)) → ℕ) {ε : ℝ} (ε0 : 0<ε) :
    let A (n : ℕ) := (univ : Finset (Digits n)).filter (fun x => (X*(X+1):B[X]) ∣ tail x)
    Tendsto (fun n => (((A n).filter (fun x => ε <
      |singularTail (full n) (tail x) /
        actualMultiplier (passed n (w n)) (m n) (passed_monic n (w n)) (height n) (tail x)-1|)).card:ℝ) /
      ((A n).card:ℝ)) atTop (𝓝 0) := by
  dsimp only
  let A (n : ℕ) := (univ : Finset (Digits n)).filter (fun x => (X*(X+1):B[X]) ∣ tail x)
  have lim : Tendsto (fun n => w n+1) atTop atTop :=
    tendsto_atTop.mpr (fun z => (tendsto_atTop.mp wlim z).mono (fun n h => by omega))
  have ok : ∀ᶠ n in atTop, (1/4:ℝ)*(2:ℝ)^n≤((A n).card:ℝ) ∧
      (∀ P ∈ omitted n (w n), P.Monic ∧ w n+1≤P.natDegree ∧ P.natDegree≤n) := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    refine ⟨?_,?_⟩
    · have H := binary_admissible_probability hn
      exact ((div_eq_iff (by positivity : (2:ℝ)^n≠0)).mp H).symm.le
    · intro P hp
      have d := (mem_filter.mp hp).2
      obtain ⟨pm,_,deg⟩ := Part53FixedRoughBinPrime.mem_primesUpTo.mp (mem_filter.mp hp).1
      exact ⟨pm,by omega,by omega⟩
  have H := typical_singular_tail_tendsto (fun n => omitted n (w n)) A
    (fun n => w n+1) lim (by norm_num : 0<(1/4:ℝ)) ε0 ok
  apply H.congr'
  filter_upwards [] with n
  change (((A n).filter (fun x => ε < |singularTail (omitted n (w n)) (tail x)-1|)).card:ℝ) /
    ((A n).card:ℝ) = _
  have E :
      (A n).filter (fun x => ε < |singularTail (omitted n (w n)) (tail x)-1|) =
      (A n).filter (fun x => ε < |singularTail (full n) (tail x) /
        actualMultiplier (passed n (w n)) (m n) (passed_monic n (w n)) (height n) (tail x)-1|) := by
    ext x
    simp only [mem_filter]
    by_cases hx : x∈A n
    · have adm : (X*(X+1):B[X]) ∣ tail x := (mem_filter.mp hx).2
      rw [full_div_actual_eq_tail n (w n) (m n) (height n) adm]
    · simp [hx]
  rw [E]

end
end SuperPolyChar2.Part53MovingSingularBridge
#print axioms SuperPolyChar2.Part53MovingSingularBridge.actualMultiplier_admissible_lower
#print axioms SuperPolyChar2.Part53MovingSingularBridge.full_div_actual_eq_tail
#print axioms SuperPolyChar2.Part53MovingSingularBridge.binary_moving_relative_tendsto
