import SuperPolyChar2.Part62GapDecay
import SuperPolyChar2.Part62GapWeights
import SuperPolyChar2.Part62Schedule

/-! # The binary Type II estimate with a squared logarithmic gap -/

namespace SuperPolyChar2.Part62

open Filter
open scoped Classical Topology

/-- The full short layer and a divisor-bounded long layer yield any
fixed polynomial saving throughout the prescribed third window. -/
theorem third_bound : ThirdBound := by
  intro T
  filter_upwards [gap_unit_weights (2*T+5), cut_pay (2*T+5+5) 67108863,
    eventually_ge_atTop 1] with n h pay hn
  intro f hf d hcut hd α β hα hβ
  exact gap_divisor_transfer hn (by omega : d ≤ n) hf α β hα hβ (h pay f hf d hcut hd)

end SuperPolyChar2.Part62
