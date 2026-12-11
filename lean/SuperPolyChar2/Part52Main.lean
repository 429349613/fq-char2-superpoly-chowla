import SuperPolyChar2.Part52ScheduleGeometry
import SuperPolyChar2.Part52BinaryConditionalDensity
import SuperPolyChar2.Part52DyadicSchedule

/-! # Cancellation and binary exact-once densities on moving rough layers -/
namespace SuperPolyChar2.Part52Main
open Polynomial Filter Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part52DyadicSigned Part52DyadicDenominator Part52LocalDensity Part52ConditionedDensity
open scoped Topology Classical
set_option maxHeartbeats 1800000
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem admissible_rough_cancellation {h : K[X]} (h0 : h≠0)
    (z : ℕ→ℕ) (zg : Tendsto z atTop atTop)
    (sub : Tendsto (fun n : ℕ => (z n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    (f : K[X]→ℤ) (hf : f=muK ∨ f=lambdaK) :
    Tendsto (fun n => roughSigned (fun F => (f F:ℝ)) h n (z n)/(roughPrimeCount h n (z n):ℝ))
      atTop (𝓝 0) := by
  obtain ⟨c,cp,E⟩ := Part52EndpointGeometry.endpoint h0 f hf
  obtain ⟨u,k,b,y,R,l,H,G⟩ := Part52ScheduleGeometry.exists_geometry (h:=h) cp z zg sub
  exact E z u k b y R l H G

noncomputable def fullLayer (h : K[X]) (n z : ℕ) : Finset K[X] :=
  (monicIrredFinsetK K n).filter (fun P => ∀ Q∈primeBand K 1 z, ¬Q∣P+h)

omit [CharP K 2] in
theorem full_eq {h : K[X]} {n z : ℕ} (zn : z < n)
    (adm : ∀ Q∈primeBand K 1 z, qK K^Q.natDegree < 4 → Q∣h) :
    fullLayer h n z =
      (monicIrredFinsetK K n).filter (fun P => ∀ Q∈densityPrimes h z, ¬Q∣P+h) := by
  ext P
  unfold fullLayer
  simp only [mem_filter]
  apply and_congr_right
  intro hp
  constructor
  · intro H Q hQ
    exact H Q (mem_filter.mp hQ).1
  · intro H Q hQ
    by_cases qd : Q∣h
    · intro bad
      have divP : Q∣P := by simpa only [add_sub_cancel_right] using dvd_sub bad qd
      obtain ⟨j,J,hj⟩ := mem_biUnion.mp hQ
      obtain ⟨qm,qi,deg⟩ := mem_monicIrredFinsetK_iff.mp hj
      obtain ⟨pm,pi,pdeg⟩ := mem_monicIrredFinsetK_iff.mp hp
      have eq := monic_prime_dvd_prime_eq qm pm qi.prime pi.prime divP
      have dd := congrArg natDegree eq
      have := (mem_Icc.mp J).2
      omega
    · have hi : 4≤qK K^Q.natDegree := by by_contra! a; exact qd (adm Q hQ a)
      exact H Q (mem_filter.mpr ⟨hQ,qd,hi⟩)

theorem admissible_full_cancellation {h : K[X]} (h0 : h≠0)
    (z : ℕ→ℕ) (zg : Tendsto z atTop atTop)
    (sub : Tendsto (fun n : ℕ => (z n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    (low : ∀ Q∈primeBand K 1 1, qK K^Q.natDegree < 4 → Q∣h)
    (f : K[X]→ℤ) (hf : f=muK ∨ f=lambdaK) :
    Tendsto (fun n => (∑ P∈fullLayer h n (z n),(f (P+h):ℝ))/
        ((fullLayer h n (z n)).card:ℝ)) atTop (𝓝 0) := by
  apply (admissible_rough_cancellation h0 z zg sub f hf).congr'
  filter_upwards [(tendsto_order.mp sub).2 1 (by norm_num),eventually_ge_atTop (1:ℕ)] with n b nn
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have zn : z n < n := by exact_mod_cast (div_lt_one np).mp b
  have a (Q : K[X]) (hQ : Q∈primeBand K 1 (z n)) (N : qK K^Q.natDegree < 4) : Q∣h := by
    obtain ⟨j,J,hj⟩ := mem_biUnion.mp hQ
    have lo := (mem_Icc.mp J).1
    have Qd := (mem_monicIrredFinsetK_iff.mp hj).2.2
    have qt : 2≤qK K := Fintype.one_lt_card
    have je : j=1 := by
      by_contra! a
      have c : 4≤qK K^2 := by nlinarith
      have cd := c.trans (Nat.pow_le_pow_right (by omega : 0<qK K) (by omega : 2≤j))
      rw [Qd] at N
      omega
    exact low Q (mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨lo,by omega⟩,hj⟩) N
  rw [full_eq zn a]
  rfl


theorem full_cancellation_q_ge_four {h : K[X]} (h0 : h≠0) (q4 : 4≤qK K)
    (z : ℕ→ℕ) (zg : Tendsto z atTop atTop)
    (sub : Tendsto (fun n : ℕ => (z n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    (f : K[X]→ℤ) (hf : f=muK ∨ f=lambdaK) :
    Tendsto (fun n => (∑ P∈fullLayer h n (z n),(f (P+h):ℝ))/
        ((fullLayer h n (z n)).card:ℝ)) atTop (𝓝 0) := by
  apply admissible_full_cancellation h0 z zg sub _ f hf
  intro Q hQ bad
  obtain ⟨j,J,hj⟩ := mem_biUnion.mp hQ
  have j1 := (mem_Icc.mp J).1
  have d := (mem_monicIrredFinsetK_iff.mp hj).2.2
  have A := (show qK K=(qK K)^1 by simp).trans_le
    (Nat.pow_le_pow_right (by omega : 0<qK K) j1)
  rw [d] at bad
  omega

omit [CharP K 2] in
private theorem band_linear_dvd (h : K[X]) (adm : ∀ x : K,h.eval x=0)
    (Q : K[X]) (hQ : Q∈primeBand K 1 1) : Q∣h := by
  obtain ⟨j,J,hj⟩ := mem_biUnion.mp hQ
  have j1 : j=1 := by
    have L := mem_Icc.mp J
    omega
  obtain ⟨mon,_,deg⟩ := mem_monicIrredFinsetK_iff.mp hj
  rw [j1] at deg
  obtain ⟨x,hx⟩ := exists_root_of_natDegree_eq_one deg
  have E := eq_of_monic_of_dvd_of_natDegree_le (monic_X_sub_C x) mon
    (dvd_iff_isRoot.mpr hx) (by rw [natDegree_X_sub_C,deg])
  rw [E]
  exact dvd_iff_isRoot.mpr (adm x)

open Part52BinaryExactOnce

theorem full_cancellation_binary {h : F[X]} (h0 : h≠0)
    (adm : ∀ x : F,h.eval x=0) (z : ℕ→ℕ) (zg : Tendsto z atTop atTop)
    (sub : Tendsto (fun n : ℕ => (z n:ℝ)/(n:ℝ)) atTop (𝓝 0))
    (f : F[X]→ℤ) (hf : f=muK ∨ f=lambdaK) :
    Tendsto (fun n => (∑ P∈fullLayer h n (z n),(f (P+h):ℝ))/
        ((fullLayer h n (z n)).card:ℝ)) atTop (𝓝 0) := by
  apply admissible_full_cancellation h0 z zg sub _ f hf
  exact fun Q hQ _ => band_linear_dvd h adm Q hQ

private theorem schedule_with_fixed_room (z : ℕ→ℕ)
    (zg : Tendsto z atTop atTop)
    (sub : Tendsto (fun n : ℕ => (z n:ℝ)/(n:ℝ)) atTop (𝓝 0)) :
    ∃ R k : ℕ→ℕ, Tendsto k atTop atTop ∧
      (∀ᶠ n in atTop, 0<R n) ∧ (∀ᶠ n in atTop, 6*(R n+4)≤n) ∧
      (∀ᶠ n in atTop, 4*(k n+2)*z n≤R n) ∧ (∀ᶠ n in atTop,z n≤n) := by
  obtain ⟨R,k,_,kg,Rlim,Rp,_,Rs,Zn⟩ := Part52DyadicSchedule.exists_sublinear_schedule z zg sub
  refine ⟨R,k,kg,Rp,?_,Rs,Zn⟩
  filter_upwards [(tendsto_order.mp Rlim).2 (1/12) (by norm_num),eventually_ge_atTop (48:ℕ)] with n Rn nn
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have Rn' : (12:ℝ)*(R n:ℝ)≤n := by linarith only [(div_lt_div_iff₀ np (by positivity : 0<(12:ℝ))).mp Rn]
  have G : 12*R n≤n := by exact_mod_cast Rn'
  omega

theorem binary_one_exact_once {h : F[X]} (h0 : h≠0) (x : F) (hx : h.eval x=1)
    (z : ℕ→ℕ) (zg : Tendsto z atTop atTop)
    (sub : Tendsto (fun n : ℕ => (z n:ℝ)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (conditionedCount h (fun P =>
      (X-C x)∣P+h ∧ ¬ (X-C x)^2∣P+h) n (z n):ℝ)/
        (roughPrimeCount h n (z n):ℝ)) atTop (𝓝 (1/2:ℝ)) := by
  obtain ⟨R,k,kg,rp,RR,RZ,zn⟩ := schedule_with_fixed_room z zg sub
  exact Part52BinaryConditionalDensity.one_place h h0 x hx R z k rp
    (RR.mono fun _ r => by omega) RZ (zg.eventually_ge_atTop _) zn kg

theorem binary_two_exact_once {h : F[X]} (h0 : h≠0) (x y : F) (xy : x≠y)
    (hx : h.eval x=1) (hy : h.eval y=1) (z : ℕ→ℕ) (zg : Tendsto z atTop atTop)
    (sub : Tendsto (fun n : ℕ => (z n:ℝ)/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (conditionedCount h (fun P =>
      ((X-C x)∣P+h ∧ ¬ (X-C x)^2∣P+h) ∧ ((X-C y)∣P+h ∧ ¬ (X-C y)^2∣P+h))
        n (z n):ℝ)/(roughPrimeCount h n (z n):ℝ)) atTop (𝓝 (1/4:ℝ)) := by
  obtain ⟨R,k,kg,rp,RR,RZ,zn⟩ := schedule_with_fixed_room z zg sub
  exact Part52BinaryConditionalDensity.two_places h h0 x y xy hx hy R z k rp RR RZ
    (zg.eventually_ge_atTop _) zn kg

end SuperPolyChar2.Part52Main
#print axioms SuperPolyChar2.Part52Main.admissible_rough_cancellation
#print axioms SuperPolyChar2.Part52Main.admissible_full_cancellation
#print axioms SuperPolyChar2.Part52Main.full_cancellation_q_ge_four
#print axioms SuperPolyChar2.Part52Main.full_cancellation_binary
#print axioms SuperPolyChar2.Part52Main.binary_one_exact_once
#print axioms SuperPolyChar2.Part52Main.binary_two_exact_once

