import SuperPolyChar2.Part53ActualCellBudget
import SuperPolyChar2.Part53SupportedCore

namespace SuperPolyChar2.Part53ActualExceptionBudget
open Finset Polynomial Char2Chowla.Part27a1
open Part47c Part53RaySeries Part53RayTransport Part53RayInversion
open Part53FiniteGaussSupport Part53SupportedCore Part53CoreIdentity Part53MixedBandBridge
open Part53ActualBandResidual Part53ActualFrequencyBridge
open Part53ActualCellBudget Part53MixedActualAssembly Part53HayesBinary
open Part53HayesActualMass (U lastDigit digitWeight)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
attribute [local instance] fintypeMonicDegK
abbrev F := ZMod 2

theorem inverse_induced {A M : F[X]} [Fintype (AdjoinRoot M)] {k : ℕ} (d : A∣M)
    (psi : PolynomialCharacter A) (xi : U k→*ℂ) (chi : MulChar (Ray M k) ℂ)
    (h : pull d (Nat.le_refl k) (coreRay psi xi) =
      chi.toMonoidHom.comp invMonoidHom) :
    ∀ P : F[X], IsCoprime P M → (finiteInverse chi).value P=psi.value P := by
  intro P cop
  have u := (Part46l4.unit_mk_iff M P).mpr cop
  have e := congrArg (fun f : Ray M k→*ℂ => f (u.unit,1)) h
  change residueCharacter psi (reduce d (u.unit:AdjoinRoot M)) *
    xi ((infinityUnits (Nat.le_refl k)) 1) = chi (u.unit⁻¹,1⁻¹) at e
  rw [map_one,map_one,mul_one,inv_one,u.unit_spec,reduce_mk] at e
  change val psi (AdjoinRoot.mk A P)=_ at e
  rw [val_mk] at e
  have r := finiteInverse_unit chi u.unit
  change val (finiteInverse chi) (u.unit:AdjoinRoot M)=_ at r
  rw [u.unit_spec,val_mk] at r
  exact r.trans e.symm

theorem core_infinity_eq {A : F[X]} {k : ℕ} {psi : PolynomialCharacter A}
    {xi eta : U k→*ℂ} (eq : coreRay psi xi=coreRay psi eta) : xi=eta := by
  ext g
  have e := congrArg (fun f : Ray A k→*ℂ => f (1,g)) eq
  change residueCharacter psi ((1:(AdjoinRoot A)ˣ):AdjoinRoot A) * xi g =
      residueCharacter psi ((1:(AdjoinRoot A)ˣ):AdjoinRoot A) * eta g at e
  simpa using e

theorem selected_infinity_last {M : F[X]} (hm : M.Monic) {k : ℕ}
    (chi : MulChar (Ray M k) ℂ) (a : AdjoinRoot M) (b : Digits k)
    (last : ∀ _ : 0 < k, digitWeight b k=1)
    (nz : selectedCoefficient hm chi a b≠0) :
    ∀ hk : 0 < k, infinityInverse chi (lastDigit k hk)≠1 := by
  intro hk
  let := Part46l4.residueFintype hm
  unfold selectedCoefficient at nz
  rw [Part53RayInversion.mixed_binary_coefficient] at nz
  have n := right_ne_zero_of_mul nz
  rw [Part53HayesActualMass.last_digit_selection hk (infinityInverse chi) _ n,last hk]
  norm_num [Part53HayesActualMass.sign,Char2Chowla.Part1.signZ2_one]


structure Witness {n : ℕ} (i : Digits n) {A : F[X]} (ha : A.Monic)
    (psi : PolynomialCharacter A) {k : ℕ} (xi : U k→*ℂ) (w D : ℕ) (x : ℝ) where
  rep : Representative A k w D
  chi : MulChar (Ray (A*rep.2.1.val) k) ℂ
  decoding : decode rep=i
  unit : IsUnit rep.2.2.1
  inductionOnUnits : let := Part46l4.residueFintype (ha.mul rep.2.1.property.1)
    ∀ P : F[X], IsCoprime P (A*rep.2.1.val) → (finiteInverse chi).value P=psi.value P
  infinity : infinityInverse chi=xi
  mass : ‖selectedCoefficient (ha.mul rep.2.1.property.1) chi rep.2.2.1 rep.2.2.2‖=x

theorem witness_of_core {n w D k : ℕ} {A : F[X]} (ha : A.Monic)
    (psi : PolynomialCharacter A) (xi : U k→*ℂ) {i : Digits n} (m : Mode n i)
    (E : MulChar (Ray m.M m.k) ℂ) (someE : m.exception D=some E)
    (win : w < m.M.natDegree+m.k ∧ m.M.natDegree+m.k ≤ D)
    (hu : IsUnit (AdjoinRoot.mk m.M m.a))
    (core : ∃ (B : F[X]) (d : A∣m.M), m.M=A*B ∧ B.Monic ∧ m.k=k ∧
      HEq (coreRay psi xi) (coreRay psi (infinityInverse E)) ∧
      pull d (Nat.le_refl m.k) (coreRay psi (infinityInverse E)) =
        E.toMonoidHom.comp invMonoidHom) :
    Nonempty (Witness i ha psi xi w (D+1) (m.exceptional D)) := by
  rcases m with ⟨j,M,hm,a,b,expand⟩
  obtain ⟨B,d,MB,hB,jk,inf,ind⟩ := core
  dsimp at MB jk
  subst j
  subst M
  have hxi := core_infinity_eq (eq_of_heq inf)
  have hw : w < (A*B).natDegree+k ∧ (A*B).natDegree+k ≤ D := win
  have deg := natDegree_mul ha.ne_zero hB.ne_zero
  let t := w-(A.natDegree+k)
  have tl : t ≤ B.natDegree := by unfold t; omega
  let j : Fin (D+1) := ⟨B.natDegree-t,by omega⟩
  have bj : B.natDegree=t+j.val := by dsimp [j]; omega
  let R : MonicDegK F (t+j.val) := ⟨B,hB,bj⟩
  let r : Representative A k w (D+1) := ⟨j,R,AdjoinRoot.mk (A*B) a,b⟩
  have dec : decode r=i := by
    funext z
    change ratBit (A*B) (residueNumerator (AdjoinRoot.mk (A*B) a)) z.val+upperBit b z=i z
    rw [ratBit_residue_mk (ha.mul hB)]
    exact (expand z).symm
  let := Part46l4.residueFintype (ha.mul hB)
  refine ⟨⟨r,E,dec,hu,?_,hxi.symm,?_⟩⟩
  · exact inverse_induced d psi (infinityInverse E) E ind
  · unfold Mode.exceptional
    rw [someE]
    rfl



private theorem active_character {n D : ℕ} {i : Digits n} (m : Mode n i)
    (ne : m.exceptional D≠0) :
    ∃ E : MulChar (Ray m.M m.k) ℂ, m.exception D=some E ∧ E≠1 ∧
      ExceptionalRoot D E.toMonoidHom ∧ selectedCoefficient m.monic E (AdjoinRoot.mk m.M m.a) m.b≠0 := by
  cases h : m.exception D with
  | none => simp [Mode.exceptional,h] at ne
  | some E =>
    obtain ⟨en,he⟩ := m.exception_spec h
    refine ⟨E,rfl,en,he,?_⟩
    simpa [Mode.exceptional,h] using ne

private theorem nonprincipal {M : F[X]} {k : ℕ} (chi : MulChar (Ray M k) ℂ)
    (h : chi≠1) : ∃ g, chi.toMonoidHom g≠1 := by
  by_contra! z
  apply h
  apply MulChar.ext
  intro u
  exact (z u).trans (MulChar.one_apply u.isUnit).symm

/-- All nonzero actual exceptional coefficients on the selected
logarithmic band have one primitive inverse core. Zero cells are discarded
before choosing the seed, so the proof includes an empty exceptional band. -/
theorem actual_exception_budget {n w D : ℕ} (D1 : 1 ≤ D) (S : Finset (Digits n))
    (m : ∀ i : Digits n, Mode n i)
    (win : ∀ i∈S, w < (m i).M.natDegree+(m i).k ∧ (m i).M.natDegree+(m i).k ≤ D)
    (exacts : ∀ i∈S, Exact (m i)) :
    (∑ i ∈ S,((m i).exceptional D)^4) ≤ (4*144*144/(1-63/128):ℝ)*(63/64:ℝ)^w := by
  let T := S.filter (fun i => (m i).exceptional D≠0)
  have sum_eq : (∑ i ∈ T,((m i).exceptional D)^4) = ∑ i ∈ S,((m i).exceptional D)^4 := by
    unfold T
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : (m i).exceptional D=0 <;> simp [h]
  rw [←sum_eq]
  by_cases T0 : T.Nonempty
  · obtain ⟨j,hj⟩ := T0
    have jS := (mem_filter.mp hj).1
    have jnz := (mem_filter.mp hj).2
    obtain ⟨E,Ej,En,Ee,Ez⟩ := active_character (m j) jnz
    obtain ⟨A,B,d,eq,ha,hb,cop,sf,psi,prim,ph,fr,pr⟩ :=
      supported_primitive_core (m j).monic E (AdjoinRoot.mk (m j).M (m j).a) (m j).b
        (exacts j jS).1 (exacts j jS).2 Ez
    let k := (m j).k
    let xi := infinityInverse E
    have xlast : ∀ hk : 0 < k, xi (lastDigit k hk)≠1 :=
      selected_infinity_last (m j).monic E _ _ (exacts j jS).2 Ez
    have has (i : ↥T) :
        Nonempty (Witness i.val ha psi xi w (D+1) ((m i.val).exceptional D)) := by
      have iS := (mem_filter.mp i.property).1
      have inz := (mem_filter.mp i.property).2
      obtain ⟨Q,Qi,Qn,Qe,Qz⟩ := active_character (m i.val) inz
      obtain ⟨A',B',d',eq',ha',hb',cop',sf',psi',prim',ph',fr',pr'⟩ :=
        supported_primitive_core (m i.val).monic Q (AdjoinRoot.mk (m i.val).M (m i.val).a) (m i.val).b
          (exacts i.val iS).1 (exacts i.val iS).2 Qz
      have agr := exceptional_lifts_agree (m j).monic (m i.val).monic D1
        (win j jS).2 (win i.val iS).2 E.toMonoidHom Q.toMonoidHom
        (nonprincipal E En) (nonprincipal Q Qn) Ee Qe
      obtain ⟨AA,kk,pp,cc⟩ := supported_cores_agree ha ha' ((m j).monic.mul (m i.val).monic)
        d d' (dvd_mul_right _ _) (show (m i.val).M ∣ (m j).M*(m i.val).M from ⟨_,mul_comm _ _⟩)
        (Nat.le_max_left _ _) (Nat.le_max_right _ _) E Q psi psi' prim prim' ph ph' pr pr' agr
      subst A'
      have ep := eq_of_heq pp
      subst psi'
      apply witness_of_core ha psi xi (m i.val) Q Qi (win i.val iS) (exacts i.val iS).1
      exact ⟨B',d',eq',hb',kk.symm,cc,pr'⟩
    let W (i : ↥T) := Classical.choice (has i)
    have H := actual_frequency_fourth ha psi prim xi xlast T (fun i => (W i).rep)
      (fun i => (W i).decoding) (fun i => (W i).chi) (fun i => (W i).unit)
      (fun i => (W i).inductionOnUnits) (fun i => (W i).infinity)
    rw [←sum_attach]
    simpa only [Finset.univ_eq_attach, (fun i => (W i).mass)] using H
  · rw [not_nonempty_iff_eq_empty.mp T0,sum_empty]
    positivity


open Filter Part53U3BandVariance Part53ArithmeticBoxes

/-- Actual mixed-window variance with all Fourier accounting internal.
The only representation input is bounded degree before reduction and
strict-height trimming. No choice of core or fourth-mass bound is assumed. -/
theorem actual_mixed_offbox_variance (D w : ℕ → ℕ) (B : ℕ)
    (S : ∀ n : ℕ, Finset (Digits n)) (s : Part53FixedRoughBinPrime.Population)
    (W : ℕ → F[X]) (wn : ∀ n, w n ≤ n)
    (wl : Tendsto w atTop atTop)
    (dpos : ∀ᶠ n : ℕ in atTop, 1 ≤ D n)
    (dsmall : ∀ᶠ n : ℕ in atTop, (D n:ℝ) ≤ Real.sqrt (n:ℝ))
    (logcap : ∀ᶠ n : ℕ in atTop, (2:ℝ)^(D n) ≤ (n:ℝ)^B)
    (dcut : ∀ᶠ n : ℕ in atTop, D n < cut n)
    (divides : ∀ᶠ n : ℕ in atTop, ∀ M : F[X], M.Monic → M.natDegree ≤ w n → M∣W n)
    (off : ∀ᶠ n : ℕ in atTop, ∀ i∈S n, i∉Part53BoxParseval.retained (boxMap (W n) (wn n)).ker)
    (bounded : ∀ᶠ n : ℕ in atTop, ∀ i∈S n, ∃ m : Mode n i, m.k ≤ n ∧ m.M.natDegree+m.k ≤ D n) :
    Tendsto (fun n : ℕ => (n:ℝ)^4*mixedVariance (S n) (primeProfile n) (roughProfile s n))
      atTop (nhds 0) := by
  have H : ∀ᶠ n : ℕ in atTop, ∃ m : ∀ i : Digits n, Mode n i,
      ∀ i∈S n, (w n < (m i).M.natDegree+(m i).k ∧ (m i).M.natDegree+(m i).k ≤ D n) ∧
        Exact (m i) := by
    filter_upwards [divides,off,bounded] with n hd ho hb
    exact choose_offbox_modes (wn n) (S n) hd ho hb
  have fallback (n : ℕ) (i : Digits n) : Nonempty (Mode n i) := by
    obtain ⟨b,h⟩ := upperBit_surj_onto_tail (le_refl n) i (by intro a h; omega)
    exact ⟨⟨n,1,monic_one,0,b,by intro j; rw [h]; simp [ratBit]⟩⟩
  let m (n : ℕ) : ∀ i : Digits n, Mode n i :=
    if h : ∃ m : ∀ i : Digits n, Mode n i,
      ∀ i∈S n, (w n < (m i).M.natDegree+(m i).k ∧ (m i).M.natDegree+(m i).k ≤ D n) ∧
          Exact (m i) then Classical.choose h else fun i => Classical.choice (fallback n i)
  have valid : ∀ᶠ n : ℕ in atTop, ∀ i∈S n,
      (w n < (m n i).M.natDegree+(m n i).k ∧ (m n i).M.natDegree+(m n i).k ≤ D n) ∧
        Exact (m n i) := H.mono (fun n h => by simpa only [m,dite_eq_left h] using Classical.choose_spec h)
  have pbounds (n : ℕ) (h : ∀ i∈S n,
        (w n < (m n i).M.natDegree+(m n i).k ∧ (m n i).M.natDegree+(m n i).k ≤ D n) ∧
          Exact (m n i)) :=
    actual_window_budgets (S n) (m n) (fun i hi => (h i hi).1) (fun i hi => (h i hi).2.1)
      (fun i hi => exact_height_nonzero (h i hi).2)
  apply actual_mixed_variance_from_budgets D w B S m s wl dpos dsmall logcap dcut
  · apply valid.mono
    intro n h
    have q := (pbounds n h).1
    rw [mul_comm (2:ℕ) (D n),pow_mul] at q
    exact_mod_cast q
  · exact valid.mono (fun n h i hi => (h i hi).1.2)
  · exact valid.mono (fun n h => (pbounds n h).2)
  · filter_upwards [dpos,valid] with n d h
    exact actual_exception_budget d (S n) (m n) (fun i hi => (h i hi).1) (fun i hi => (h i hi).2)

end
end SuperPolyChar2.Part53ActualExceptionBudget

#print axioms SuperPolyChar2.Part53ActualExceptionBudget.actual_exception_budget
#print axioms SuperPolyChar2.Part53ActualExceptionBudget.actual_mixed_offbox_variance

