import SuperPolyChar2.Part41mExplicitRates
import SuperPolyChar2.Part41k3MovingExponential

/-! # Rounded schedules for the first four Walsh exponents -/
namespace SuperPolyChar2.Part41m
open Filter Polynomial Char2Chowla.Part27a1
open SuperPolyChar2.Part41j
open scoped Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem rounded_schedule (i : Fin 4) {n : ℕ} (hn : 1000000000000 ≤ n) :
    let p := parameters i n
    Part41k.Schedule K ((i:ℕ)+1) n p.r p.T p.H p.d p.m p.J (innerRate i) := by
  let p := parameters i n
  have hc := parameters_certificate i hn
  obtain ⟨hr,hH,hT,hJ⟩ := hc.real_rates
  have hbin : Part41k.bins ((i:ℕ)+1)=bins i := (bins_eq i).symm
  have ha : 2*((i:ℕ)+1).choose 2+2 ≤ 32 := by fin_cases i <;> decide
  have hm : 2*((i:ℕ)+1) ≤ 32 := by omega
  refine ⟨hc.odd,hc.split,by have := hc.radius_pos;omega,hc.radius_small,hc.radius_degree,
    hc.squarefull_small,hc.conductor,hc.crt,hc.target,hc.rank,hc.rank_target,
    ha.trans (thirty_two_le_Iq K hc.radius_pos),
    hm.trans (thirty_two_le_Iq K (hc.radius_pos.trans hc.radius_small.le)),
    hr,hH,?_,?_⟩
  · simpa only [hbin] using hT
  · simpa only [hbin] using hJ

/-- All four explicit rates hold on the full monic layer over every finite
field of characteristic two, uniformly in the moving shifts and Walsh twist. -/
theorem moving_walsh_explicit (i : Fin 4) :
    ∀ᶠ n : ℕ in atTop, WalshEstimate K ((i:ℕ)+1) n ((qK K:ℝ)^(-rate i*n)) := by
  apply Part41k.walsh_from_schedule (by omega)
    (fun n => (parameters i n).r) (fun n => (parameters i n).T)
    (fun n => (parameters i n).H) (fun n => (parameters i n).d)
    (fun n => (parameters i n).m) (fun n => (parameters i n).J)
    ((rate_pos i).trans (rate_lt_innerRate i)) (rate_lt_innerRate i)
  filter_upwards [eventually_ge_atTop 1000000000000] with n hn
  exact rounded_schedule i hn

theorem moving_walsh_one :
    ∀ᶠ n : ℕ in atTop, WalshEstimate K 1 n ((qK K:ℝ)^(-(1/80:ℝ)*n)) := by
  have hr : rate (0:Fin 4)=1/80 := by norm_num [rate,requested]
  simpa only [hr,show ((0:Fin 4):ℕ)+1=1 by decide] using moving_walsh_explicit (K:=K) 0

theorem moving_walsh_two :
    ∀ᶠ n : ℕ in atTop, WalshEstimate K 2 n ((qK K:ℝ)^(-(977/10000000:ℝ)*n)) := by
  have hr : rate (1:Fin 4)=977/10000000 := by norm_num [rate,requested]
  simpa only [hr,show ((1:Fin 4):ℕ)+1=2 by decide] using moving_walsh_explicit (K:=K) 1

theorem moving_walsh_three :
    ∀ᶠ n : ℕ in atTop, WalshEstimate K 3 n ((qK K:ℝ)^(-(872/100000000:ℝ)*n)) := by
  have hr : rate (2:Fin 4)=872/100000000 := by norm_num [rate,requested]
  simpa only [hr,show ((2:Fin 4):ℕ)+1=3 by decide] using moving_walsh_explicit (K:=K) 2

theorem moving_walsh_four :
    ∀ᶠ n : ℕ in atTop, WalshEstimate K 4 n ((qK K:ℝ)^(-(848/1000000000:ℝ)*n)) := by
  have hr : rate (3:Fin 4)=848/1000000000 := by norm_num [rate,requested]
  simpa only [hr,show ((3:Fin 4):ℕ)+1=4 by decide] using moving_walsh_explicit (K:=K) 3

end SuperPolyChar2.Part41m
