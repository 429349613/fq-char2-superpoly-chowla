import SuperPolyChar2.Part53ActualU3Twins

/-! # Actual strict u=3 Liouville transfer through the square diagonal -/
namespace SuperPolyChar2.Part53U3Liouville
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part53ActualU3Twins Part53RoughRayProducts Filter
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K]

/-- On actual rough inputs below the three-factor threshold, Liouville
differs from Möbius only by the single square correction. -/
theorem pointwise_lambda_eq_mu_add_square {F : K[X]} {z : ℕ} (hm : F.Monic)
    (hn : 0<F.natDegree) (h3 : F.natDegree<3*z)
    (hr : Part53FixedRoughBinPrime.Rough z F) :
    lambdaK F = muK F + if Squarefree F then 0 else 1 := by
  rcases Part53FixedRoughBinPrime.prime_or_two hm hn h3 hr with ⟨h,_⟩ |
    ⟨P,Q,hPm,hQm,ip,iq,_,_,eq⟩
  · simp [muK_irreducible h,h.squarefree,lambdaK,h.ne_zero,
      UniqueFactorizationMonoid.normalizedFactors_irreducible h]
  · rw [eq]
    obtain ⟨m,l⟩ := two_prime_signs hPm hQm ip iq
    rw [m,l]
    by_cases same : P=Q
    · have n : ¬Squarefree (P*Q) := by
        subst Q
        intro h
        exact ip.not_isUnit (h P (dvd_refl _))
      rw [ite_eq_left same,ite_eq_right n,zero_add]
    · have no : ¬P ∣ Q := fun d =>
        same (monic_prime_dvd_prime_eq hPm hQm ip.prime iq.prime d)
      have sf : Squarefree (P*Q) := (squarefree_mul_iff).mpr
        ⟨(ip.coprime_iff_not_dvd.mpr no).isRelPrime,ip.squarefree,iq.squarefree⟩
      simp [same,sf]

variable [Fintype K]

def liouvilleShift (n : ℕ) (h : K[X]) : ℤ :=
  ∑ P ∈ roughShift n h, lambdaK (P+h)

/-- Exact Liouville shift sum = actual Möbius shift sum + actual square count.
No averaging over h is needed for this identity. -/
theorem shifted_liouville_eq {n : ℕ} (hn : 0<n) {h : K[X]}
    (hd : h=0 ∨ h.natDegree<n) :
    liouvilleShift n h = signedShift n h + (squareShift n h).card := by
  have local_eq (P : K[X]) (hp : P∈roughShift n h) :
      lambdaK (P+h) = muK (P+h) + if Squarefree (P+h) then 0 else 1 := by
    obtain ⟨hpI,havoid⟩ := mem_filter.mp hp
    obtain ⟨pm,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hpI
    have hm : (P+h).Monic := by
      rcases hd with rfl|hn'
      · simpa using pm
      · exact pm.add_of_left (degree_lt_degree (pd ▸ hn'))
    have deg : (P+h).natDegree=n := by
      rcases hd with rfl|hn'
      · simpa only [add_zero] using pd
      · exact (natDegree_add_eq_left_of_natDegree_lt (pd ▸ hn')).trans pd
    have cn : Part53FixedRoughBinPrime.Rough (Part53RoughU3Constants.cut n) (P+h) := by
      intro Q hQ
      obtain ⟨qi,qm,qd⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hQ
      by_contra! c
      exact havoid Q (mem_smoothPrimesK.mpr ⟨qm,qi.natDegree_pos,(by
        unfold Part53RoughU3Constants.cut at c
        omega),qi⟩) qd
    exact pointwise_lambda_eq_mu_add_square hm (deg ▸ hn)
      (by unfold Part53RoughU3Constants.cut; omega) cn
  unfold liouvilleShift signedShift squareShift
  rw [sum_congr rfl local_eq,sum_add_distrib]
  have sc : (∑ _P ∈ (roughShift n h).filter (fun P => ¬Squarefree (P+h)), (1:ℤ)) =
      (((roughShift n h).filter (fun P => ¬Squarefree (P+h))).card:ℤ) := by simp
  rw [←sc]
  congr 1
  rw [sum_filter]
  apply sum_congr rfl
  intro P _
  by_cases sf : Squarefree (P+h) <;> simp [sf]



/-- At the same strict cut, changing μ to λ absorbs the square term
in the elementary shifted twin identity exactly. -/
theorem shifted_u3_liouville_twin_identity {n : ℕ} (hn : 0<n) {h : K[X]}
    (hd : h=0 ∨ h.natDegree<n) :
    (2:ℝ)*(twinShift n h).card = ((roughShift n h).card:ℝ) - (liouvilleShift n h:ℝ) := by
  have hL : (liouvilleShift n h:ℝ) = (signedShift n h:ℝ) + (squareShift n h).card := by
    exact_mod_cast shifted_liouville_eq hn hd
  rw [hL,shifted_u3_identity hn hd]
  ring
variable [CharP K 2]

/-- The centered Liouville mean square follows from the *same* centered
Möbius mean square and the negligible diagonal, with no second variance
estimate required. The common center may vary with n and h. -/
theorem liouville_concentration_of_mobius
    (S : ℕ → Finset K[X]) (d : ℕ → ℝ) (center : ℕ → K[X] → ℝ) {c : ℝ} (cp : 0<c)
    (lo : ∀ᶠ n : ℕ in atTop, (c*(qK K:ℝ)^n)/(n:ℝ)^2 ≤ d n)
    (ok : ∀ᶠ n : ℕ in atTop, ∀ h∈S n,h=0 ∨ h.natDegree<n)
    (mobius : Tendsto (fun n : ℕ =>
      (∑ h∈S n,((signedShift n h:ℝ)-center n h)^2) /
        (((S n).card:ℝ)*(d n)^2)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
      (∑ h∈S n,((liouvilleShift n h:ℝ)-center n h)^2) /
        (((S n).card:ℝ)*(d n)^2)) atTop (𝓝 0) := by
  have squares := actual_squares_negligible S d cp lo ok
  have major := (mobius.add squares).const_mul 2
  simp only [add_zero,mul_zero] at major
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ major
  filter_upwards [eventually_gt_atTop (0:ℕ),ok] with n hn hdn
  have hsum : (∑ h∈S n, ((liouvilleShift n h:ℝ)-center n h)^2) ≤
      2*((∑ h∈S n,((signedShift n h:ℝ)-center n h)^2) +
        ∑ h∈S n,(((squareShift n h).card:ℝ)^2)) := by
    rw [←sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro h hh
    have he : (liouvilleShift n h:ℝ) =
        (signedShift n h:ℝ)+(squareShift n h).card := by
      exact_mod_cast shifted_liouville_eq hn (hdn h hh)
    rw [he]
    nlinarith [sq_nonneg ((signedShift n h:ℝ)-center n h-(squareShift n h).card)]
  simpa only [add_div,mul_div_assoc] using
    div_le_div_of_nonneg_right hsum (by positivity : 0≤((S n).card:ℝ)*(d n)^2)

end
end SuperPolyChar2.Part53U3Liouville

#print axioms SuperPolyChar2.Part53U3Liouville.pointwise_lambda_eq_mu_add_square
#print axioms SuperPolyChar2.Part53U3Liouville.shifted_liouville_eq
#print axioms SuperPolyChar2.Part53U3Liouville.liouville_concentration_of_mobius
#print axioms SuperPolyChar2.Part53U3Liouville.shifted_u3_liouville_twin_identity
