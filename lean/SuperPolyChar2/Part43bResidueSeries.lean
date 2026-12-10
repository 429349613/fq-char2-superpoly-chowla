import SuperPolyChar2.Part43bCorrelationBit

/-! # The original generating function over the residue ring modulo eight -/
namespace SuperPolyChar2.Part43b
open Finset Polynomial PowerSeries

private theorem polynomial_convolution {R : Type*} [CommRing R]
    (q : R[X]) (s : PowerSeries R) {j : ℕ} (hj : q.natDegree≤j) :
    PowerSeries.coeff j ((q:PowerSeries R)*s) =
      ∑ k ∈ range (q.natDegree+1), q.coeff k * PowerSeries.coeff (j-k) s := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l => PowerSeries.coeff k (q:PowerSeries R)*PowerSeries.coeff l s)]
  simp only [Polynomial.coeff_coe]
  apply (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
  intro k _ hk
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp only [mem_range,not_lt] at hk;omega),
    zero_mul]

/-- A denominator invertible at the origin gives a deterministic finite
recurrence for the coefficients over any finite commutative ring. -/
theorem eventually_periodic_of_finite_ring_rational {R : Type*} [CommRing R] [Finite R]
    {s : PowerSeries R} {p q : R[X]} (hq : IsUnit (q.coeff 0))
    (he : (q:PowerSeries R)*s=p) :
    ∃ N P : ℕ, 0<P ∧ ∀ n≥N, PowerSeries.coeff (n+P) s = PowerSeries.coeff n s := by
  classical
  let B := p.natDegree+1
  let d := q.natDegree
  let state (a : ℕ) (k : Fin (d+1)) := PowerSeries.coeff (B+a+k) s
  obtain ⟨a,b,hab,hs⟩ := Finite.exists_ne_map_eq_of_infinite state
  have hx : ∃ i j : ℕ, i<j ∧ state i=state j := by
    rcases lt_or_gt_of_ne hab with hh|hh
    · exact ⟨a,b,hh,hs⟩
    · exact ⟨b,a,hh,hs.symm⟩
  obtain ⟨i,j,hij,hst⟩ := hx
  have hrec (a n : ℕ) (hn : d<n) :
      (∑ k ∈ range (d+1), q.coeff k * PowerSeries.coeff (B+a+n-k) s)=0 := by
    rw [←polynomial_convolution q s (by change d≤_;omega),he,Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [B];omega)
  have hcoeff (n : ℕ) : PowerSeries.coeff (B+i+n) s=PowerSeries.coeff (B+j+n) s := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n≤d
      · exact congrFun hst ⟨n,by omega⟩
      have hi := hrec i n (by omega)
      have hj := hrec j n (by omega)
      rw [Finset.sum_range_succ'] at hi hj
      have hlast :
          (∑ k ∈ range d, q.coeff (k+1) * PowerSeries.coeff (B+i+n-(k+1)) s) =
          ∑ k ∈ range d, q.coeff (k+1) * PowerSeries.coeff (B+j+n-(k+1)) s := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkd := mem_range.mp hk
        rw [show B+i+n-(k+1)=B+i+(n-(k+1)) by omega,
          show B+j+n-(k+1)=B+j+(n-(k+1)) by omega,ih (n-(k+1)) (by omega)]
      rw [hlast] at hi
      simp only [Nat.sub_zero] at hi hj
      exact hq.mul_left_cancel (add_left_cancel (hi.trans hj.symm))
  refine ⟨B+i,j-i,by omega,fun n hn => ?_⟩
  have h := (hcoeff (n-(B+i))).symm
  rwa [show B+j+(n-(B+i))=n+(j-i) by omega,show B+i+(n-(B+i))=n by omega] at h

noncomputable def correlationResidueSeries : PowerSeries (ZMod 8) :=
  PowerSeries.mk (fun n => (Part43e.correlationSum n : ZMod 8))

/-- No polynomial denominator with a unit constant coefficient clears
the original mod-eight generating function to a polynomial. -/
theorem correlationResidueSeries_nonrational :
    ¬ ∃ p q : (ZMod 8)[X], IsUnit (q.coeff 0) ∧ (q:PowerSeries (ZMod 8))*correlationResidueSeries=p := by
  rintro ⟨p,q,hq,he⟩
  obtain ⟨N,P,hP,hper⟩ := eventually_periodic_of_finite_ring_rational hq he
  apply correlation_mod_eight_not_eventually_periodic
  refine ⟨N,P,hP,fun n hn => ?_⟩
  have hh := hper n hn
  simp only [correlationResidueSeries,PowerSeries.coeff_mk] at hh
  exact (ZMod.intCast_eq_intCast_iff' _ _ 8).mp hh

end SuperPolyChar2.Part43b
