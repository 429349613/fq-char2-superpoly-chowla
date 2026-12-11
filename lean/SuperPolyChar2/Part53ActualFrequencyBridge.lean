import SuperPolyChar2.Part53MixedBandBridge
import SuperPolyChar2.Part53BoxParseval

/-! # Actual binary rational and upper-digit frequency coordinates -/
namespace SuperPolyChar2.Part53ActualFrequencyBridge
open Polynomial Finset
open Part53HayesBinary Part53MixedBandBridge Char2Chowla.Part27a1
open scoped Classical
noncomputable section

abbrev F := ZMod 2

/-- Laurent coefficient at index j of the proper rational coordinate,
    in the same division convention as the binary finite phase. -/
def ratBit (M a : F[X]) (j : ℕ) : F :=
  ((X*(a*X^j))/ₘ M).coeff 0

/-- The low-to-high additive-frequency coefficient is the reverse of
    the actual quotient word convention, not a free surrogate digit. -/
theorem ratBit_word {M : F[X]} (hm : M.Monic) (a : F[X]) {n : ℕ} (i : Fin n) :
    ratBit M a i.val = (Part42b.frequencyWord n M a).coeff (n-1-i.val) := by
  have hi := i.isLt
  have hdeg : (X^i.val : F[X]).degree < (n : WithBot ℕ) := by
    rw [degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hi
  have h := Part42b.word_pairing hm a (X^i.val) (show 0<n by omega) hdeg
  rw [coeff_mul_X_pow',ite_eq_left (show i.val≤n-1 by omega)] at h
  simpa only [ratBit,Part42b.frequencyWord,pow_one] using h.symm

/-- Exact inversion of an initial quotient word at the monic modulus
    degree, using ordinary quotient/remainder by the monomial X^d. -/
theorem quotient_word_at_degree {M : F[X]} (hm : M.Monic) (W : F[X]) :
    ∃ a : F[X], Part42b.frequencyWord M.natDegree M a = W := by
  let d := M.natDegree
  let a := (M*W)/ₘ(X^d)
  let r := (M*W)%ₘ(X^d)
  have hr : r.degree < M.degree := by
    have h := degree_modByMonic_lt (M*W) (monic_X_pow (R:=F) d)
    rw [degree_X_pow] at h
    rw [degree_eq_natDegree hm.ne_zero]
    exact h
  have es : r+(X^d)*a=M*W := modByMonic_add_div _ _
  refine ⟨a,?_⟩
  have e := congrArg (fun z : F[X] => z/ₘ M) es
  rw [add_divByMonic,(divByMonic_eq_zero_iff hm).mpr hr,zero_add,
      mul_divByMonic_cancel_left _ hm] at e
  exact e

def prefixWord {d : ℕ} (gamma : Digits d) : F[X] :=
  ∑ i : Fin d, monomial (d-1-i.val) (gamma i)

theorem prefixWord_coeff {d : ℕ} (gamma : Digits d) (i : Fin d) :
    (prefixWord gamma).coeff (d-1-i.val) = gamma i := by
  unfold prefixWord
  rw [finsetSum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hi:=i.isLt
    have hj:=j.isLt
    have ne : d-1-j.val ≠ d-1-i.val := by
      intro e
      exact hji (Fin.ext (by omega))
    simp [coeff_monomial,Ne.symm ne]
  · simp

/-- Arbitrary first d digits can be matched by a rational mode of any
    prescribed monic degree-d denominator. A recurrence is still needed
    to force equality at all subsequent prefix positions. -/
theorem rational_initial_digits {M : F[X]} (hm : M.Monic)
    (gamma : Digits M.natDegree) :
    ∃ a : F[X], ∀ i : Fin M.natDegree, ratBit M a i.val=gamma i := by
  obtain ⟨a,e⟩ := quotient_word_at_degree hm (prefixWord gamma)
  exact ⟨a,fun i => by rw [ratBit_word hm a i,e,prefixWord_coeff]⟩

private def evalRat (M a x : F[X]) : F := ((X*(a*x))/ₘ M).coeff 0

private theorem evalRat_add (M a x y : F[X]) :
    evalRat M a (x+y) = evalRat M a x + evalRat M a y := by
  simp only [evalRat,mul_add,add_divByMonic,coeff_add]

private theorem evalRat_sum {I : Type*} (S : Finset I) (M a : F[X]) (f : I → F[X]) :
    evalRat M a (∑ i ∈ S, f i) = ∑ i ∈ S, evalRat M a (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [evalRat]
  | insert i S hi ih =>
    simp [sum_insert hi,evalRat_add,ih]

private theorem evalRat_C_mul (M a x : F[X]) (c : F) :
    evalRat M a (C c*x) = c*evalRat M a x := by
  have e : ∀ c : F, c=0 ∨ c=1 := by decide
  rcases e c with h|h <;> simp [h,evalRat]

/-- Laurent digits obey the monic denominator recurrence at every shift. -/
theorem ratBit_recurrence {M : F[X]} (hm : M.Monic) (a : F[X]) (t : ℕ) :
    (∑ j ∈ range (M.natDegree+1), M.coeff j * ratBit M a (t+j)) = 0 := by
  have h : evalRat M a (M*X^t)=0 := by
    unfold evalRat
    rw [show X*(a*(M*X^t))=M*(X*(a*X^t)) by ring,
      mul_divByMonic_cancel_left _ hm,coeff_X_mul_zero]
  have e : M*X^t = ∑ j ∈ range (M.natDegree+1), C (M.coeff j)*(X^(t+j)) := by
    calc
      _ = (∑ j ∈ range (M.natDegree+1), C (M.coeff j)*X^j)*X^t :=
        congrArg (fun p : F[X] => p*X^t) (as_sum_range_C_mul_X_pow M)
      _ = _ := by
        rw [sum_mul]
        apply sum_congr rfl
        intro j _
        rw [mul_assoc,← pow_add,add_comm j t]
  rw [e,evalRat_sum] at h
  simp_rw [evalRat_C_mul] at h
  exact h

/-- A monic affine recurrence on the entire specified prefix forces all
    of that prefix to agree with an actual rational word. This is the
    reconstruction step after either type of recurrence is supplied. -/
theorem rational_of_recurrence {M : F[X]} (hm : M.Monic) (p : ℕ) (gamma : ℕ → F)
    (rec : ∀ t, t+M.natDegree < p →
      (∑ j ∈ range (M.natDegree+1), M.coeff j * gamma (t+j))=0) :
    ∃ a : F[X], ∀ j < p, ratBit M a j = gamma j := by
  obtain ⟨a,ha⟩ := rational_initial_digits hm (fun i => gamma i.val)
  refine ⟨a,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro ip
    by_cases small : i < M.natDegree
    · exact ha ⟨i,small⟩
    let t := i-M.natDegree
    have ti : t+M.natDegree=i := by unfold t; omega
    have E : (∑ j ∈ range M.natDegree, M.coeff j * ratBit M a (t+j)) =
        ∑ j ∈ range M.natDegree, M.coeff j * gamma (t+j) := by
      apply sum_congr rfl
      intro j hj
      have hlt := mem_range.mp hj
      rw [ih (t+j) (by omega) (by omega)]
    have hg := rec t (by rwa [ti])
    have hr := ratBit_recurrence hm a t
    rw [sum_range_succ,coeff_natDegree,hm.leadingCoeff,one_mul,ti] at hg hr
    rw [E] at hr
    exact add_left_cancel (hr.trans hg.symm)

private theorem monic_binary {p : F[X]} (nz : p ≠ 0) : p.Monic := by
  have hc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr nz
  have h : ∀ x : F, x = 0 ∨ x = 1 := by decide
  exact (h _).resolve_left hc

/-- Cancelling a common factor produces a genuine unit numerator and
    does not change a single Laurent digit. This includes modulus one. -/
theorem reduce_rational {M a : F[X]} (hm : M.Monic) :
    ∃ N c : F[X], N.Monic ∧ IsCoprime c N ∧ N.natDegree ≤ M.natDegree ∧
      ∀ j, ratBit M a j = ratBit N c j := by
  let g := EuclideanDomain.gcd a M
  have g0 : g ≠ 0 := fun h => hm.ne_zero ((EuclideanDomain.gcd_eq_zero_iff.mp h).2)
  obtain ⟨c,hc⟩ := EuclideanDomain.gcd_dvd_left a M
  obtain ⟨N,hN⟩ := EuclideanDomain.gcd_dvd_right a M
  change a = g*c at hc
  change M = g*N at hN
  have N0 : N ≠ 0 := by
    intro h
    exact hm.ne_zero (by simp [hN,h])
  have hmN := monic_binary N0
  have cop : IsCoprime c N := by
    refine ⟨EuclideanDomain.gcdA a M, EuclideanDomain.gcdB a M, ?_⟩
    apply mul_left_cancel₀ g0
    rw [mul_one]
    calc
      _ = a * EuclideanDomain.gcdA a M + M * EuclideanDomain.gcdB a M := by
        rw [hc,hN]; ring
      _ = g := (EuclideanDomain.gcd_eq_gcd_ab a M).symm
  refine ⟨N,c,hmN,cop,natDegree_le_of_dvd ⟨g, by rw [mul_comm]; exact hN⟩ hm.ne_zero,?_⟩
  intro j
  unfold ratBit
  rw [hc,hN,show X*(g*c*X^j) = g*(X*(c*X^j)) by ring]
  have cancel : (g*(X*(c*X^j)))/ₘ(g*N) = (X*(c*X^j))/ₘ N := by
    let f : F[X] := X*(c*X^j)
    let r := f %ₘ N
    let q := f /ₘ N
    have mn : (g*N).Monic := hN ▸ hm
    have ee : g*f = g*r+(g*N)*q := by
      have h : r+N*q=f := modByMonic_add_div f N
      calc g*f = g*(r+N*q) := by rw [h]
      _ = _ := by ring
    have deg : (g*r).degree < (g*N).degree := by
      have h : r.degree < N.degree := degree_modByMonic_lt f hmN
      by_cases r0 : r=0
      · rw [r0,mul_zero,degree_zero,degree_eq_natDegree mn.ne_zero]
        exact WithBot.bot_lt_coe _
      · rw [degree_eq_natDegree (mul_ne_zero g0 r0), degree_eq_natDegree mn.ne_zero,
            natDegree_mul g0 r0, natDegree_mul g0 N0]
        rw [degree_eq_natDegree r0,degree_eq_natDegree N0] at h
        exact_mod_cast Nat.add_lt_add_left (show r.natDegree<N.natDegree by exact_mod_cast h) g.natDegree
    change (g*f)/ₘ(g*N)=q
    rw [ee,add_divByMonic,mul_divByMonic_cancel_left _ mn,
      (divByMonic_eq_zero_iff mn).mpr deg,zero_add]
  rw [cancel]

/-- Top-digit Fourier coordinates use reversal: digit 0 corresponds
    to the coefficient of X^(n-1), not that of X^0. -/
def upperBit {k n : ℕ} (b : Digits k) (i : Fin n) : F :=
  Part53HayesActualMass.digitWeight b (n-i.val)

theorem upperBit_zero_below {k n : ℕ} (b : Digits k) (i : Fin n)
    (low : i.val < n-k) : upperBit b i = 0 := by
  unfold upperBit Part53HayesActualMass.digitWeight
  have H : ¬(n-i.val ≠ 0 ∧ n-i.val ≤ k) := by omega
  exact dite_eq_right H

/-- Every actual coefficient vector supported on the last k slots is
    exactly a top digit vector with that height. -/
theorem upperBit_surj_onto_tail {k n : ℕ} (kn : k ≤ n) (tail : Digits n)
    (zero : ∀ i : Fin n, i.val < n-k → tail i=0) :
    ∃ b : Digits k, upperBit b = tail := by
  let b : Digits k := fun j => tail ⟨n-1-j.val,by have := j.isLt; omega⟩
  refine ⟨b,funext fun i => ?_⟩
  by_cases low : i.val < n-k
  · exact (upperBit_zero_below b i low).trans (zero i low).symm
  · unfold upperBit Part53HayesActualMass.digitWeight
    have hi : i.val < n := i.isLt
    rw [dite_eq_left (by omega)]
    change tail ⟨n-1-(n-i.val-1),_⟩ = tail i
    congr 1
    apply Fin.ext
    change n-1-(n-i.val-1) = i.val
    omega

/-- If a rational prefix is known, the remaining slots supply precisely
    the allowed top phase, with a reduced unit finite numerator. -/
theorem reduced_rational_and_tail {M a : F[X]} (hm : M.Monic)
    {n k : ℕ} (kn : k ≤ n) (gamma : Digits n)
    (pref : ∀ i : Fin n, i.val < n-k → gamma i=ratBit M a i.val) :
    ∃ N c : F[X], N.Monic ∧ IsUnit (AdjoinRoot.mk N c) ∧
      N.natDegree+k ≤ M.natDegree+k ∧
      ∃ b : Digits k, ∀ i : Fin n, gamma i=ratBit N c i.val+upperBit b i := by
  obtain ⟨N,c,hN,co,dep,eq⟩ := reduce_rational (a:=a) hm
  obtain ⟨b,hb⟩ := upperBit_surj_onto_tail kn (fun i => gamma i-ratBit M a i.val)
    (fun i hi => by rw [pref i hi,sub_self])
  refine ⟨N,c,hN,(Part46l4.unit_mk_iff _ _).mpr co, by omega,b,fun i => ?_⟩
  rw [← eq,congrFun hb i]
  ring

def extendDigits {n : ℕ} (gamma : Digits n) (j : ℕ) : F :=
  if h : j<n then gamma ⟨j,h⟩ else 0

/-- The exact monic recurrence found by an affine Type-I solution,
    or by a low-rank prefix argument, supplies actual reduced mixed
    coordinates as soon as its valid prefix length is established. -/
theorem rational_tail_of_recurrence {M : F[X]} (hm : M.Monic)
    {n k : ℕ} (kn : k≤n) (gamma : Digits n)
    (rec : ∀ t, t+M.natDegree<n-k →
      (∑ j ∈ range (M.natDegree+1), M.coeff j * extendDigits gamma (t+j))=0) :
    ∃ N c : F[X], N.Monic ∧ IsUnit (AdjoinRoot.mk N c) ∧
      N.natDegree+k ≤ M.natDegree+k ∧
      ∃ b : Digits k, ∀ i : Fin n, gamma i=ratBit N c i.val+upperBit b i := by
  obtain ⟨a,h⟩ := rational_of_recurrence hm (n-k) (extendDigits gamma) rec
  apply reduced_rational_and_tail (a:=a) hm kn gamma
  intro i hi
  have e := h i.val hi
  simpa only [extendDigits,dite_eq_left i.isLt] using e.symm

theorem ratBit_add_multiple {M : F[X]} (hm : M.Monic) (c z : F[X]) (j : ℕ) :
    ratBit M (c+M*z) j = ratBit M c j := by
  unfold ratBit
  rw [show X*((c+M*z)*X^j)=X*(c*X^j)+M*(X*(z*X^j)) by ring,
    add_divByMonic,mul_divByMonic_cancel_left _ hm,coeff_add,coeff_X_mul_zero,add_zero]

def residueNumerator {M : F[X]} (a : AdjoinRoot M) : F[X] :=
  Classical.choose (AdjoinRoot.mk_surjective a)

theorem residueNumerator_mk {M : F[X]} (a : AdjoinRoot M) :
    AdjoinRoot.mk M (residueNumerator a)=a :=
  Classical.choose_spec (AdjoinRoot.mk_surjective a)

theorem ratBit_residue_mk {M : F[X]} (hm : M.Monic) (c : F[X]) (j : ℕ) :
    ratBit M (residueNumerator (AdjoinRoot.mk M c)) j = ratBit M c j := by
  obtain ⟨z,h⟩ := AdjoinRoot.mk_eq_mk.mp (residueNumerator_mk (AdjoinRoot.mk M c))
  have e : residueNumerator (AdjoinRoot.mk M c)=c+M*z := by rw [← h]; ring
  rw [e,ratBit_add_multiple hm]

/-- Decode in the full binary additive frequency space. No uniqueness
    of a rational-plus-top presentation is assumed. -/
def decode {A : F[X]} {n k w L : ℕ} (x : Representative A k w L) : Digits n :=
  fun i => ratBit (A*x.2.1.val) (residueNumerator x.2.2.1) i.val + upperBit x.2.2.2 i

/-- An actual reduced denominator A*B in the cofactor band determines
    the corresponding representative, with no additional count or
    uniqueness assumptions. -/
theorem rep_of_reduced {A B c : F[X]} (ha : A.Monic) (hb : B.Monic)
    (cop : IsCoprime c (A*B)) {n k w L : ℕ} (b : Digits k) (gamma : Digits n)
    (lo : w≤A.natDegree+B.natDegree+k)
    (hi : B.natDegree < w-(A.natDegree+k)+L)
    (bits : ∀ i : Fin n, gamma i=ratBit (A*B) c i.val+upperBit b i) :
    ∃ x : Representative A k w L, decode x=gamma ∧ IsUnit x.2.2.1 := by
  let d := w-(A.natDegree+k)
  let j : Fin L := ⟨B.natDegree-d, by unfold d; omega⟩
  have hj : B.natDegree=d+j.val := by unfold j d; simp only; omega
  let Br : MonicDegK F (d+j.val) := ⟨B,hb,hj⟩
  refine ⟨⟨j,Br,AdjoinRoot.mk (A*B) c,b⟩,?_ ,(Part46l4.unit_mk_iff _ _).mpr cop⟩
  ext i
  change ratBit (A*B) (residueNumerator (AdjoinRoot.mk (A*B) c)) i.val +
    upperBit b i = gamma i
  rw [ratBit_residue_mk (ha.mul hb),bits i]

/-- Every chosen section of the real additive-frequency decoder is
    injective, irrespective of ambiguous rational-tail presentations. -/
theorem chosen_representatives_injective {A : F[X]} {n k w L : ℕ}
    (S : Finset (Digits n)) (rep : ↥S → Representative A k w L)
    (valid : ∀ gamma : ↥S, decode (rep gamma)=gamma.val) :
    Function.Injective rep := by
  intro x y e
  apply Subtype.ext
  rw [← valid x, ← valid y,e]

theorem choose_unit_representatives {A : F[X]} {n k w L : ℕ}
    (S : Finset (Digits n))
    (existsRep : ∀ gamma : ↥S, ∃ x : Representative A k w L,
      decode x=gamma.val ∧ IsUnit x.2.2.1) :
    ∃ rep : ↥S → Representative A k w L, Function.Injective rep ∧
      (∀ gamma : ↥S, decode (rep gamma)=gamma.val) ∧
      (∀ gamma : ↥S, IsUnit (rep gamma).2.2.1) := by
  let rep := fun gamma : ↥S => Classical.choose (existsRep gamma)
  have valid := fun gamma => (Classical.choose_spec (existsRep gamma)).1
  exact ⟨rep,chosen_representatives_injective S rep valid,valid,
    fun gamma => (Classical.choose_spec (existsRep gamma)).2⟩

open Part47c Part53RaySeries Part53RayInversion

/-- Exceptional fourth mass for selected, distinct actual frequencies.
    The hypotheses provide the exact decoder equation, not injectivity
    of a representation map or a multiplicity assumption. -/
theorem actual_frequency_fourth {A : F[X]} (ha : A.Monic)
    (psi : PolynomialCharacter A) (prim : Part48b.Primitive psi)
    {n k w L : ℕ} (xi : Part53HayesActualMass.U k →* ℂ)
    (hxi : ∀ hk : 0<k, xi (Part53HayesActualMass.lastDigit k hk) ≠ 1)
    (S : Finset (Digits n)) (rep : ↥S → Representative A k w L)
    (valid : ∀ gamma : ↥S, decode (rep gamma)=gamma.val)
    (chi : ∀ gamma, MulChar (Ray (A*(rep gamma).2.1.val) k) ℂ)
    (num : ∀ gamma, IsUnit (rep gamma).2.2.1)
    (ind : ∀ i, letI := Part46l4.residueFintype (ha.mul (rep i).2.1.property.1)
      ∀ P : F[X], IsCoprime P (A*(rep i).2.1.val) →
        (finiteInverse (chi i)).value P = psi.value P)
    (inf : ∀ i, infinityInverse (chi i) = xi) :
    (∑ i : ↥S, ‖selectedCoefficient (ha.mul (rep i).2.1.property.1) (chi i)
      (rep i).2.2.1 (rep i).2.2.2‖^4) ≤
      (4*144*144/(1-63/128):ℝ)*(63/64:ℝ)^w :=
  selected_mixed_fourth ha psi prim xi hxi w L rep
    (chosen_representatives_injective S rep valid) chi num ind inf

end
end SuperPolyChar2.Part53ActualFrequencyBridge
#print axioms SuperPolyChar2.Part53ActualFrequencyBridge.reduce_rational
#print axioms SuperPolyChar2.Part53ActualFrequencyBridge.reduced_rational_and_tail

#print axioms SuperPolyChar2.Part53ActualFrequencyBridge.actual_frequency_fourth





#print axioms SuperPolyChar2.Part53ActualFrequencyBridge.rational_initial_digits

#print axioms SuperPolyChar2.Part53ActualFrequencyBridge.rational_of_recurrence



#print axioms SuperPolyChar2.Part53ActualFrequencyBridge.rational_tail_of_recurrence

#print axioms SuperPolyChar2.Part53ActualFrequencyBridge.rep_of_reduced


#print axioms SuperPolyChar2.Part53ActualFrequencyBridge.choose_unit_representatives

