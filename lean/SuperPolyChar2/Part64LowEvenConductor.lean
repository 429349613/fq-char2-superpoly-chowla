import SuperPolyChar2.Part64Trace
import SuperPolyChar2.Part63ConductorCongruence
import SuperPolyChar2.Part63LowDiagonalFrozenCubic

/-! # The physical opposite-parity conductor
The top coefficient on the even row comes from the actual product.
The same forbidden trace works on every axis label. -/
namespace SuperPolyChar2.Part64

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part63
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Forbidden first lower coefficient for the trace-restricted axes. -/
def lowForbiddenTrace (Q b : K[X]) : K := coeffTrace Q + coeffTrace b + 1

private theorem goldbachLow_sqrt_trace_drop (x : K) :
    1+sqrtK x=0 ↔ x=1 := by
  constructor
  · intro h
    have h' := congrArg (fun t : K => 1+t) h
    rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add,add_zero] at h'
    apply sqrtK_injective (K:=K)
    rwa [map_one]
  · rintro rfl
    rw [map_one,CharTwo.add_self_eq_zero]

/-- The even intercept is monic of the long degree. A single excluded
coefficient trace prevents degree drop even when the axis divides one
of the original rows. -/
theorem goldbachLow_even_conductor {π s Q b : K[X]} {r a k : ℕ}
    (hπ : π.IsMonicOfDegree r) (hs : s.Monic) (hQ : Q.Monic)
    (hb : b.IsMonicOfDegree (2*s.natDegree+Q.natDegree+a+1))
    (hka : r+a=2*k+1) (ht : coeffTrace π ≠ lowForbiddenTrace Q b)
    (U : MonicDegK K k) :
    let d := s.natDegree+Q.natDegree+k
    let D := longConductor π s Q b U.val
    D ≠ 0 ∧ D.natDegree=d ∧
      D.leadingCoeff=1+sqrtK (coeffTrace π+coeffTrace Q+coeffTrace b) := by
  intro d D
  let F := s*Q*U.val
  let V := π*Q*b
  let v := split1K V
  have hF := (hs.mul hQ).mul U.property.1
  have hFd : F.natDegree=d := by
    unfold F d
    rw [(hs.mul hQ).natDegree_mul U.property.1,hs.natDegree_mul hQ,U.property.2]
  have hVd : V.natDegree=2*(d+1) := by
    unfold V d
    rw [(hπ.monic.mul hQ).natDegree_mul hb.monic,hπ.monic.natDegree_mul hQ,hπ.natDegree_eq,hb.natDegree_eq]
    omega
  have hVt : V.coeff (2*d+1)=coeffTrace π+coeffTrace Q+coeffTrace b := by
    rw [←show V.natDegree-1=2*d+1 by rw [hVd]; omega,
      ←coeffTrace_eq_coeff (by rw [hVd]; omega)]
    unfold V
    rw [coeffTrace_mul (hπ.monic.mul hQ) hb.monic,coeffTrace_mul hπ.monic hQ]
  have hvd : v.natDegree ≤ d := by
    by_contra! h
    have hne : v ≠ 0 := by intro hz; rw [hz,natDegree_zero] at h; omega
    have hcoeff := leadingCoeff_ne_zero.mpr hne
    change (split1K V).coeff v.natDegree ≠ 0 at hcoeff
    rw [coeff_split1K,coeff_eq_zero_of_natDegree_lt (by rw [hVd]; omega),map_zero] at hcoeff
    exact hcoeff rfl
  have hD : D=F+v := rfl
  have hbound : D.natDegree ≤ d := by rw [hD]; exact (natDegree_add_le _ _).trans (max_le hFd.le hvd)
  have hdc : D.coeff d=1+sqrtK (coeffTrace π+coeffTrace Q+coeffTrace b) := by
    have hFc : F.coeff d=1 := hFd ▸ hF.coeff_natDegree
    rw [hD,coeff_add,hFc,show v.coeff d=(split1K V).coeff d from rfl,coeff_split1K,hVt]
  have hdc_nz : D.coeff d ≠ 0 := by
    intro hz
    have h := (goldbachLow_sqrt_trace_drop _).mp (hdc.symm.trans hz)
    apply ht
    unfold lowForbiddenTrace
    have h' : coeffTrace π+(coeffTrace Q+coeffTrace b)=1 := by simpa only [add_assoc] using h
    calc
      _ = (coeffTrace π+(coeffTrace Q+coeffTrace b))+(coeffTrace Q+coeffTrace b) := by
        rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
      _ = 1+(coeffTrace Q+coeffTrace b) := by rw [h']
      _ = _ := add_comm ..
  have hdeg : D.natDegree=d := le_antisymm hbound (le_natDegree_of_ne_zero hdc_nz)
  exact ⟨fun h => hdc_nz (by rw [h,coeff_zero]),hdeg,by rw [leadingCoeff,hdeg,hdc]⟩

omit [Fintype K] [CharP K 2] in
/-- Degree certificate for the real product used on the long row. -/
theorem goldbachLow_even_actual_degree {π s Q b Z : K[X]} {r a k : ℕ}
    (hπ : π.IsMonicOfDegree r) (hs : s.Monic) (hQ : Q.Monic)
    (hb : b.IsMonicOfDegree (2*s.natDegree+Q.natDegree+a+1))
    (hZ : Z.IsMonicOfDegree a) (hka : r+a=2*k+1) :
    ((π*Q)*(s^2*Q*Z+b)).IsMonicOfDegree (2*(s.natDegree+Q.natDegree+k+1)) := by
  let F := (π*Q)*b
  let V := (π*Q)*(s^2*Q*Z)
  have hF := (hπ.monic.mul hQ).mul hb.monic
  have hV := (hπ.monic.mul hQ).mul (((hs.pow 2).mul hQ).mul hZ.monic)
  have hFd : F.natDegree=2*(s.natDegree+Q.natDegree+k+1) := by
    unfold F
    rw [(hπ.monic.mul hQ).natDegree_mul hb.monic,hπ.monic.natDegree_mul hQ,hπ.natDegree_eq,hb.natDegree_eq]
    omega
  have hVd : V.natDegree=2*(s.natDegree+Q.natDegree+k)+1 := by
    unfold V
    rw [(hπ.monic.mul hQ).natDegree_mul (((hs.pow 2).mul hQ).mul hZ.monic),
      hπ.monic.natDegree_mul hQ,((hs.pow 2).mul hQ).natDegree_mul hZ.monic,
      (hs.pow 2).natDegree_mul hQ,natDegree_pow,hπ.natDegree_eq,hZ.natDegree_eq]
    omega
  have hlt : V.degree<F.degree := by
    rw [degree_eq_natDegree hV.ne_zero,degree_eq_natDegree hF.ne_zero,hFd,hVd]
    exact_mod_cast (show 2*(s.natDegree+Q.natDegree+k)+1 < 2*(s.natDegree+Q.natDegree+k+1) by omega)
  rw [show (π*Q)*(s^2*Q*Z+b)=F+V by unfold F V; ring]
  exact ⟨(natDegree_add_eq_left_of_degree_lt hlt).trans hFd,hF.add_of_left hlt⟩

theorem goldbachLow_even_actual_split {π s Q b Z : K[X]} {r a k : ℕ}
    (hπ : π.IsMonicOfDegree r) (hs : s.Monic) (hQ : Q.Monic)
    (hb : b.IsMonicOfDegree (2*s.natDegree+Q.natDegree+a+1))
    (hZ : Z.IsMonicOfDegree a) (hka : r+a=2*k+1)
    (ht : coeffTrace π ≠ lowForbiddenTrace Q b) :
    let d := s.natDegree+Q.natDegree+k
    let A := s^2*Q*Z+b
    (axisE (π*Q) A).IsMonicOfDegree (d+1) ∧
    ((axisD (π*Q) A) ≠ 0) ∧ (axisD (π*Q) A).natDegree=d ∧
    (axisD (π*Q) A).leadingCoeff=1+sqrtK (coeffTrace π+coeffTrace Q+coeffTrace b) := by
  intro d A
  have hf := goldbachLow_even_actual_degree hπ hs hQ hb hZ hka
  let F : MonicDegK K (2*(d+1)) := ⟨(π*Q)*A,hf.monic,hf.natDegree_eq⟩
  let E := (frobSplitEquivEvenK (K:=K) (d+1) F).1
  have hE : (axisE (π*Q) A).IsMonicOfDegree (d+1) := ⟨E.property.2,E.property.1⟩
  have hU := axisD_monic_and_deg_of_odd_prod hπ.monic hZ.monic
    ((hπ.mul hZ).natDegree_eq.trans hka)
  let U : MonicDegK K k := ⟨axisD π Z,hU.1,hU.2.1⟩
  refine ⟨hE,?_⟩
  rw [←longConductor_eq_axisD]
  exact goldbachLow_even_conductor hπ hs hQ hb hka ht U

end
end SuperPolyChar2.Part64
