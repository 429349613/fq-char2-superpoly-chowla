import SuperPolyChar2.Part52SiftedMarkedRows
import SuperPolyChar2.Part48g2ShiftedPrimeRows
import SuperPolyChar2.Part52JointUnmarkedTypeI

/-! # The marked Type I row after both fixed divisors have been removed -/
namespace SuperPolyChar2.Part52JointMarkedTypeI
open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Char2Chowla.Part29b Part47a Part48h Part49c Part52SieveDivision Part52SiftedMarkedRows
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK

private theorem factor_reduction (c G P m a : K[X]) (gm : G.Monic)
    (cop : IsCoprime c G) (N : ℕ) (f : K[X]→ℤ) :
    progressionSum (G.natDegree+N) (P*(G*m)) (G*a) (fun F => if c∣F then f F else 0) =
      progressionSum N (P*m) a (fun F => if c∣F then f (G*F) else 0) := by
  rw [show P*(G*m)=G*(P*m) by ring,progressionSum_common_factor gm]
  simp_rw [cop.dvd_mul_left_iff]

theorem mobius_factor_reduction (c G P m a : K[X]) (gm : G.Monic)
    (cop : IsCoprime c G) (N : ℕ) :
    progressionSum (G.natDegree+N) (P*(G*m)) (G*a) (fun F => if c∣F then muK F else 0) =
      muK G*progressionSum N (P*m) a
        (fun F => if c∣F then if IsCoprime G F then muK F else 0 else 0) := by
  rw [factor_reduction c G P m a gm cop]
  unfold progressionSum
  rw [mul_sum]
  apply sum_congr rfl
  intro F _
  dsimp only
  by_cases h1 : c∣F.1.1
  · by_cases h2 : IsCoprime G F.1.1
    · simp [h1,h2,muK_mul_coprime h2]
    · simp [h1,h2,muK_of_not_squarefree (fun hs => h2 (isRelPrime_iff_isCoprime.mp
        (squarefree_mul_iff.mp hs).1))]
  · simp [h1]

theorem liouville_factor_reduction (c G P m a : K[X]) (gm : G.Monic)
    (cop : IsCoprime c G) (N : ℕ) :
    progressionSum (G.natDegree+N) (P*(G*m)) (G*a) (fun F => if c∣F then lambdaK F else 0) =
      lambdaK G*progressionSum N (P*m) a (fun F => if c∣F then lambdaK F else 0) := by
  rw [factor_reduction c G P m a gm cop]
  unfold progressionSum
  rw [mul_sum]
  apply sum_congr rfl
  intro F _
  dsimp only
  rw [lambdaK_mul]
  split_ifs <;> simp

variable [CharP K 2]

/-- A single fixed sieve divisor and the fixed gcd removed from the
shift are paid together. The sieve divisor may have repeated factors. -/
theorem marked_two_divisors :
    ∀ᶠ N : ℕ in atTop, ∀ {D l : ℕ} {c G m a : K[X]},
      c.Monic → G.Monic → m.Monic → IsCoprime c (G*m) → IsCoprime a m →
      (G*m).natDegree+c.natDegree≤l → l<D → 2*(D+l)≤N →
      (∀ P∈monicIrredFinsetK K D, IsCoprime P (G*m) ∧ IsCoprime a P) →
      ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
        (∑ P∈monicIrredFinsetK K D,
          |(progressionSum (G.natDegree+(c.natDegree+N)) (P*(G*m)) (G*a)
             (fun F => if c∣F then f F else 0):ℝ)|) ≤ fixedModulusCap (qK K) N D l := by
  filter_upwards [marked_divisor_bound (K:=K)] with N H
  intro D l c G m a cm gm mm hc ha deg lt fit hp f hf
  rcases hf with rfl|rfl
  · apply (sum_le_sum (fun P _ => ?_)).trans
      (H cm gm mm hc ha deg lt fit hp muK (Or.inl rfl))
    rw [mobius_factor_reduction c G P m a gm hc.of_mul_right_left,Int.cast_mul,abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    exact_mod_cast abs_muK_le_one G
  · have mdeg : (1*m).natDegree+c.natDegree≤l := by
      rw [one_mul]
      have q := gm.natDegree_mul mm
      omega
    have cp : IsCoprime c (1*m) := by simpa only [one_mul] using hc.of_mul_right_right
    have pp : ∀ P∈monicIrredFinsetK K D, IsCoprime P (1*m) ∧ IsCoprime a P := by
      intro P hP
      simpa only [one_mul] using ⟨(hp P hP).1.of_mul_right_right,(hp P hP).2⟩
    have B := H cm (monic_one (R:=K)) mm cp ha mdeg lt fit pp lambdaK (Or.inr rfl)
    simp only [isCoprime_one_left,ite_true] at B
    apply (sum_le_sum (fun P _ => ?_)).trans B
    rw [liouville_factor_reduction c G P m a gm hc.of_mul_right_left,Int.cast_mul,abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    exact_mod_cast Part34.abs_lamK_le_one G

/-- The marked unshifted divisor is the actual small modulus d.
The gcd of d and the shift is chosen once, independently of P.
The noncoprime case contributes exactly zero. -/
theorem actual_marked_pair :
    ∀ᶠ n : ℕ in atTop, ∀ {D l : ℕ} {c d h : K[X]},
      c.Monic → d.Monic → h≠0 → IsCoprime c h →
      d.natDegree+c.natDegree≤l → l<D → h.natDegree<D →
      2*(D+l)+h.natDegree+c.natDegree≤n →
      ∀ f : K[X]→ℤ, (f=muK ∨ f=lambdaK) →
        ∃ N≤n, n≤N+h.natDegree+c.natDegree ∧
          (∑ P∈monicIrredFinsetK K D,
            |(progressionSum n (P*d) h (fun F => if c∣F then f F else 0):ℝ)|) ≤
          fixedModulusCap (qK K) N D l := by
  obtain ⟨N₀,H⟩ := eventually_atTop.mp (marked_two_divisors (K:=K))
  filter_upwards [eventually_ge_atTop (2*N₀)] with n hn
  intro D l c d h cm dm h0 ch dl ld hD fit f hf
  by_cases cd : IsCoprime c d
  · let G := monicGcdK d h
    let m := d /ₘ G
    let a := h /ₘ G
    obtain ⟨gm,mm,de,he,cp⟩ := Part36b2a.coprime_quotient_by_monicGcdK (b:=h) dm
    change G.Monic at gm
    change m.Monic at mm
    change d=G*m at de
    change h=G*a at he
    change IsCoprime m a at cp
    let N := n-(G.natDegree+c.natDegree)
    have Gd : G.natDegree≤h.natDegree := natDegree_le_of_dvd ⟨a,he⟩ h0
    have ad : a.natDegree≤h.natDegree := natDegree_le_of_dvd ⟨G,he.trans (mul_comm ..)⟩ h0
    have aa : a≠0 := by
      intro e
      rw [e,mul_zero] at he
      exact h0 he
    have deg : G.natDegree+(c.natDegree+N)=n := by dsimp [N]; omega
    have hp : ∀ P∈monicIrredFinsetK K D, IsCoprime P (G*m) ∧ IsCoprime a P := by
      intro P hP
      obtain ⟨_,pi,pd⟩ := mem_monicIrredFinsetK_iff.mp hP
      have cop {M : K[X]} (nz : M≠0) (lt : M.natDegree<D) : IsCoprime P M :=
        pi.coprime_iff_not_dvd.mpr (fun dv => by
          have bad := natDegree_le_of_dvd dv nz
          omega)
      rw [←de]
      exact ⟨cop dm.ne_zero (by omega),(cop aa (by omega)).symm⟩
    have B := H N (by dsimp [N]; omega) cm gm mm (de ▸ cd) cp.symm
      (de ▸ dl) ld (by dsimp [N]; omega) hp f hf
    refine ⟨N,Nat.sub_le _ _,by dsimp [N]; omega,?_⟩
    rw [deg,←de,←he] at B
    exact B
  · refine ⟨n,le_rfl,by omega,?_⟩
    have row (P : K[X]) :
        progressionSum n (P*d) h (fun F => if c∣F then f F else 0)=0 := by
      unfold progressionSum
      apply sum_eq_zero
      intro F _
      have hF : d∣F.1.1-h := (dvd_mul_left d P).trans F.2
      have no : ¬c∣F.1.1 := fun hC => cd
        ((Part52JointUnmarkedTypeI.coprime_of_compatible ch ⟨hF,hC⟩).symm)
      simp [no]
    simp_rw [row,Int.cast_zero,abs_zero,sum_const_zero]
    unfold fixedModulusCap
    positivity

/-- Finite support aggregation for the actual marked progression.
The loss from the two fixed divisors is absorbed in the same degree
budget as the previous single-divisor block. -/
theorem marked_weighted_pairs :
    ∀ᶠ n : ℕ in atTop, ∀ {D l Δ H : ℕ} (S : Finset (K[X]×K[X]))
      (h : K[X]) (w : K[X]×K[X]→ℝ) (f : K[X]→ℤ),
      (f=muK ∨ f=lambdaK) → h≠0 → h.natDegree<D → l<D →
      S.card≤(qK K)^l → 1≤n → D+l+Δ+H≤n/2 →
      200*l≤n → 3*n≤500*D → 1000*Δ≤n →
      (∀ i∈S, i.1.Monic ∧ i.2.Monic ∧ IsCoprime i.2 h ∧
        i.1.natDegree+i.2.natDegree≤l ∧ h.natDegree+i.2.natDegree≤H ∧ |w i|≤1) →
      |∑ P∈monicIrredFinsetK K D, ∑ i∈S,
        w i*(progressionSum n (P*i.1) h (fun F => if i.2∣F then f F else 0):ℝ)| ≤
      28*(n:ℝ)^3*(qK K:ℝ)^(n-Δ) := by
  classical
  filter_upwards [actual_marked_pair (K:=K)] with n T
  intro D l Δ H S h w f hf h0 hD ld sc n1 hM hs hm hdel hw
  have E (i : K[X]×K[X]) (hi : i∈S) :
      ∃ N : ℕ, n-H≤N ∧ N≤n ∧
        (∑ P∈monicIrredFinsetK K D,
          |(progressionSum n (P*i.1) h (fun F => if i.2∣F then f F else 0):ℝ)|) ≤
            fixedModulusCap (qK K) N D l := by
    obtain ⟨dm,cm,ch,dl,dH,_⟩ := hw i hi
    obtain ⟨N,nn,nd,B⟩ := T cm dm h0 ch dl ld hD (by omega) f hf
    exact ⟨N,by omega,nn,B⟩
  choose N Nlo Nhi NB using E
  let N' (i : K[X]×K[X]) : ℕ := if hi : i∈S then N i hi else n
  refine fixed_degree_block (monicIrredFinsetK K D) S N' w
    (fun P i => (progressionSum n (P*i.1) h (fun F => if i.2∣F then f F else 0):ℝ))
      (show 2≤qK K by exact_mod_cast (qK_cast_ge_two (K:=K))) sc n1 hM hs hm hdel ?_ ?_ ?_
  · intro i hi
    simpa only [N',dite_eq_left hi] using ⟨Nlo i hi,Nhi i hi⟩
  · intro i hi
    exact (hw i hi).2.2.2.2.2
  · intro i hi
    simpa only [N',dite_eq_left hi] using NB i hi

open scoped Topology

/-- Summing the admissible marked degrees leaves a five-power
saving, before dividing by the rough prime population. -/
theorem marked_degree_sum_rapid (Ds : ℕ→Finset ℕ) (S : ℕ→ℕ→Finset (K[X]×K[X]))
    (l H : ℕ→ℕ) (h : K[X]) (w : ℕ→ℕ→K[X]×K[X]→ℝ)
    (f : K[X]→ℤ) (hf : f=muK ∨ f=lambdaK) (h0 : h≠0)
    (DsN : ∀ᶠ n in atTop, Ds n⊆range (n+1))
    (schedule : ∀ᶠ n in atTop, ∀ D∈Ds n,
      h.natDegree<D ∧ l n<D ∧ (S n D).card≤(qK K)^(l n) ∧
      D+l n+bvMargin (qK K) n+H n≤n/2 ∧
      200*l n≤n ∧ 3*n≤500*D ∧ 1000*bvMargin (qK K) n≤n)
    (support : ∀ᶠ n in atTop, ∀ D∈Ds n, ∀ i∈S n D,
      i.1.Monic ∧ i.2.Monic ∧ IsCoprime i.2 h ∧ i.1.natDegree+i.2.natDegree≤l n ∧
      h.natDegree+i.2.natDegree≤H n ∧ |w n D i|≤1) :
    ∀ᶠ n in atTop,
      |∑ D∈Ds n,∑ P∈monicIrredFinsetK K D,∑ i∈S n D,
        w n D i*(progressionSum n (P*i.1) h (fun F => if i.2∣F then f F else 0):ℝ)| ≤
      (qK K:ℝ)^n/(n:ℝ)^5 := by
  have q2 : 2≤qK K := by exact_mod_cast (qK_cast_ge_two (K:=K))
  filter_upwards [marked_weighted_pairs (K:=K),polynomial_block_absorption (q:=qK K) q2,
    DsN,schedule,support,eventually_ge_atTop (2:ℕ)] with n B num sb sch su nn
  let q : ℝ := qK K
  have n2 : (2:ℝ)≤n := by exact_mod_cast nn
  have np : (0:ℝ)<n := by linarith
  have nc : ((Ds n).card:ℝ)≤(n:ℝ)+1 := by
    exact_mod_cast (show (Ds n).card≤n+1 from (card_le_card sb).trans_eq (card_range _))
  have nc2 : ((Ds n).card:ℝ)≤(n:ℝ)^2 := by nlinarith only [nc,n2,mul_nonneg (by linarith : 0≤(n:ℝ)-2) (by positivity : 0≤(n:ℝ))]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _D∈Ds n,q^n/(n:ℝ)^7 := by
      apply sum_le_sum
      intro D hD
      obtain ⟨hd,ld,cd,hs,hsh,hm,hdel⟩ := sch D hD
      exact (B (S n D) h (w n D) f hf h0 hd ld cd (by omega) hs hsh hm hdel (su D hD)).trans num
    _ ≤ (n:ℝ)^2*(q^n/(n:ℝ)^7) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right nc2 (by positivity)
    _ = _ := by field_simp [np.ne']; ring

end SuperPolyChar2.Part52JointMarkedTypeI
#print axioms SuperPolyChar2.Part52JointMarkedTypeI.marked_two_divisors

#print axioms SuperPolyChar2.Part52JointMarkedTypeI.actual_marked_pair

#print axioms SuperPolyChar2.Part52JointMarkedTypeI.marked_weighted_pairs

#print axioms SuperPolyChar2.Part52JointMarkedTypeI.marked_degree_sum_rapid
