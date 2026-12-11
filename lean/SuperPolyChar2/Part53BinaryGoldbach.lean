import SuperPolyChar2.Part53BinaryTwinsInfinite
import SuperPolyChar2.Part53GoldbachShift

/-! # Ordered two-prime Goldbach asymptotic for almost every binary even target -/
namespace SuperPolyChar2.Part53BinaryTwins
open Part53TwinNormalizationTransfer Part53InfiniteSingular
open Part53ArithmeticBoxes Part53U3CorrelationNormalization Part53GoldbachShift
noncomputable section

/-- The actual number of ordered degree-n monic prime representations
P+Q=h has the infinite-Euler-product asymptotic for almost every
nonzero binary even target h of degree < n. -/
theorem almost_all_even_goldbach :
    InProbOne nonzeroAdmissible
      (fun n x => ((goldbachPairs n (tail x)).card:ℝ)/infinitePrimeScale n x) := by
  have e (n : ℕ) (x : Part53HayesBinary.Digits n) :
      ((goldbachPairs n (tail x)).card:ℝ) = twins n x := by
    unfold twins
    exact_mod_cast goldbach_card_eq_twin (freeShift_degree x)
  simpa only [e] using strict_u3_almost_all_twins_infinite

end
end SuperPolyChar2.Part53BinaryTwins
#print axioms SuperPolyChar2.Part53BinaryTwins.almost_all_even_goldbach
