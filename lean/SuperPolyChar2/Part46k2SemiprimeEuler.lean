import SuperPolyChar2.Part46k0FinitePrimeSieve

/-! # Finite square exclusions on products of two prime polynomials

For fixed primes in the sieve, a large prime multiplier is invertible modulo
the product of their squares. There are only finitely many possible reduced
shifts after inversion. Thus the prime progression theorem can be used with
a common threshold, independently of the multiplier or its degree.
-/

namespace SuperPolyChar2.Part46k2

open Polynomial Finset Filter Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part46k
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeDegreeLTK

omit [Fintype K] [CharP K 2] in
/-- A simultaneous change of reduced residue in all square moduli. -/
theorem invert_prime_multiplier (S : Finset K[X]) (h R : K[X])
    (hs : ∀ p ∈ S, p.Monic ∧ Irreducible p ∧ ¬p ∣ h)
    (hR : ∀ p ∈ S, ¬p ∣ R) :
    let M := ∏ p ∈ S, p^2
    ∃ k : degreeLT K M.natDegree, (∀ p ∈ S, ¬p ∣ k.1) ∧
      ∀ F : K[X], ∀ p ∈ S, p^2 ∣ R*F+h ↔ p^2 ∣ F+k.1 := by
  classical
  intro M
  have mon : M.Monic := monic_prod_of_monic _ _ (fun p hp => ((hs p hp).1).pow 2)
  have cop (p) (hp : p ∈ S) : IsCoprime p R := (hs p hp).2.1.coprime_iff_not_dvd.mpr (hR p hp)
  have hcop : IsCoprime R M := IsCoprime.prod_right (fun p hp => (cop p hp).symm.pow_right)
  obtain ⟨u,v,huv⟩ := hcop
  let k : degreeLT K M.natDegree := ⟨(u*h) %ₘ M, Polynomial.mem_degreeLT.mpr (by
    rw [←degree_eq_natDegree mon.ne_zero]; exact degree_modByMonic_lt _ mon)⟩
  have hdel : M ∣ R*k.1-h := by
    refine ⟨-v*h-R*((u*h) /ₘ M),?_⟩
    change R*((u*h)%ₘM)-h = _
    linear_combination R*(modByMonic_add_div (u*h) M) + h*huv
  have hdiff (p) (hp : p ∈ S) : p^2 ∣ R*k.1-h :=
    dvd_trans (Finset.dvd_prod_of_mem (fun x : K[X] => x^2) hp) hdel
  refine ⟨k,?_,?_⟩
  · intro p hp hd
    have hn := dvd_sub (dvd_mul_of_dvd_right hd R)
      ((dvd_pow_self p (by decide : 2 ≠ 0)).trans (hdiff p hp))
    exact (hs p hp).2.2 (by simpa using hn)
  · intro F p hp
    have he : R*(F+k.1) = R*F+h+(R*k.1-h) := by ring
    have hc := ((cop p hp).pow_left : IsCoprime (p^2) R)
    rw [← hc.dvd_mul_left_iff (z:=F+k.1),he,dvd_add_left (hdiff p hp)]

omit [CharP K 2] in
/-- Uniformity in every large-degree prime multiplier, obtained from the
finite set of classes modulo the fixed product of squares. -/
theorem uniform_prime_euler_row (h : K[X]) (hap : ∀ a : K[X], FixedPrimeAP K a)
    (S : Finset K[X]) (hs : ∀ p∈S, p.Monic ∧ Irreducible p ∧ ¬p ∣ h)
    {ε : ℝ} (he : 0<ε) :
    ∃ N : ℕ, ∀ A B : ℕ, N ≤ A → N ≤ B → ∀ R ∈ monicIrredFinsetK K B,
      |primeMass K A (fun P => ∀ p∈S, ¬p^2 ∣ R*P+h) -
        ∏ p∈S, (1-localBad K p)| < ε := by
  classical
  let M := ∏ p ∈ S, p^2
  let c : ℝ := ∏ p ∈ S, (1-localBad K p)
  have uniform : ∀ᶠ n : ℕ in atTop, ∀ k : degreeLT K M.natDegree,
      (∀ p ∈ S, ¬p ∣ k.1) →
      |primeMass K n (fun F => ∀ p∈S, ¬p^2 ∣ F+k.1) - c| < ε := by
    apply Filter.eventually_all.mpr
    intro k
    by_cases hgood : ∀ p ∈ S, ¬p ∣ k.1
    · have H := finite_prime_euler k.1 (hap _) S (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1,hgood p hp⟩)
      filter_upwards [(Metric.tendsto_nhds.mp H) ε he] with n hn
      exact fun _ => (Real.dist_eq ..) ▸ hn
    · exact Filter.Eventually.of_forall (fun _ hu => (hgood hu).elim)
  obtain ⟨N,hN⟩ := eventually_atTop.mp uniform
  let B₀ := S.sup (fun p => p.natDegree)
  refine ⟨max N (B₀+1),?_⟩
  intro A B hA hB R hR
  obtain ⟨hRm,hRi,hRd⟩ := mem_monicIrredFinsetK_iff.mp hR
  have nondiv (p) (hp : p∈S) : ¬p ∣ R := by
    intro hd
    have eq := monic_prime_dvd_prime_eq (hs p hp).1 hRm (hs p hp).2.1.prime hRi.prime hd
    have bound : p.natDegree ≤ B₀ := Finset.le_sup hp
    rw [eq,hRd] at bound
    omega
  obtain ⟨k,hk,iffk⟩ := invert_prime_multiplier S h R hs nondiv
  have eq : (fun P : K[X] => ∀ p∈S, ¬p^2 ∣ R*P+h) =
      fun P => ∀ p∈S, ¬p^2 ∣ P+k.1 := by
    funext P
    exact propext (forall_congr' (fun p => forall_congr' (fun hp => not_congr (iffk P p hp))))
  rw [eq]
  exact hN A (by omega) k hk

/-- Ordered prime-pair mean, normalized by the count in each degree layer. -/
noncomputable def semiprimeMass (K : Type*) [Field K] [Fintype K]
    (A B : ℕ) (f : K[X] → K[X] → Prop) : ℝ :=
  (∑ R ∈ monicIrredFinsetK K B, primeMass K A (f R)) / Iq K B

/-- Both prime degrees can vary independently past one common threshold. -/
theorem semiprime_finite_euler (h : K[X]) (hap : ∀ a : K[X], FixedPrimeAP K a)
    (S : Finset K[X]) (hs : ∀ p∈S, p.Monic ∧ Irreducible p ∧ ¬p ∣ h)
    {ε : ℝ} (he : 0<ε) :
    ∃ N : ℕ, ∀ A B : ℕ, N ≤ A → N ≤ B →
      |semiprimeMass K A B (fun R P => ∀ p∈S, ¬p^2 ∣ R*P+h) -
        ∏ p∈S, (1-localBad K p)| ≤ ε := by
  classical
  obtain ⟨N,H⟩ := uniform_prime_euler_row h hap S hs he
  refine ⟨N+1,?_⟩
  intro A B hA hB
  let c : ℝ := ∏ p∈S, (1-localBad K p)
  let mass (R : K[X]) := primeMass K A (fun P => ∀ p∈S, ¬p^2 ∣ R*P+h)
  have hb : 0<Iq K B := by
    by_contra! hz
    have hlower := Iq_lower_bound (K:=K) (d:=B) (by omega)
    rw [Nat.eq_zero_of_le_zero hz,mul_zero,mul_zero] at hlower
    exact (Nat.not_lt_of_ge hlower) (pow_pos (by have := two_le_qK (K:=K); omega) _)
  have hc : 0 < (Iq K B:ℝ) := by exact_mod_cast hb
  change |(∑ R ∈ monicIrredFinsetK K B, mass R)/(Iq K B:ℝ)-c| ≤ ε
  rw [div_sub' hc.ne',abs_div,abs_of_pos hc,div_le_iff₀ hc]
  have hcst : (Iq K B:ℝ)*c = ∑ _R ∈ monicIrredFinsetK K B, c := by simp [Iq,nsmul_eq_mul]
  rw [hcst,←Finset.sum_sub_distrib]
  calc _ ≤ ∑ R ∈ monicIrredFinsetK K B, |mass R-c| := Finset.abs_sum_le_sum_abs ..
       _ ≤ ∑ _R ∈ monicIrredFinsetK K B, ε := sum_le_sum fun R hr => (H A B (by omega) (by omega) R hr).le
       _ = _ := by simp [Iq,nsmul_eq_mul,mul_comm]

theorem semiprime_squarefree_upper (h : K[X]) (hap : ∀ a : K[X], FixedPrimeAP K a)
    (S : Finset K[X]) (hs : ∀ p∈S, p.Monic ∧ Irreducible p ∧ ¬p ∣ h)
    {ε : ℝ} (he : 0<ε) :
    ∃ N : ℕ, ∀ A B : ℕ, N ≤ A → N ≤ B →
      semiprimeMass K A B (fun R P => Squarefree (R*P+h)) ≤
        (∏ p∈S, (1-localBad K p)) + ε := by
  obtain ⟨N,H⟩ := semiprime_finite_euler h hap S hs he
  refine ⟨N,?_⟩
  intro A B hA hB
  have H' := (abs_le.mp (H A B hA hB)).2
  apply le_trans _ (sub_le_iff_le_add'.mp H')
  unfold semiprimeMass primeMass
  gcongr with R _R
  intro sq p hmem hd
  exact (hs p hmem).2.1.not_isUnit (sq p (by simpa [pow_two] using hd))

/-- The upper bound by the entire Euler product only needs the fixed-modulus
prime theorem. One first chooses the finite set, then the common threshold
for the two degrees. -/
theorem semiprime_squarefree_euler_upper (h : K[X]) (hap : ∀ a : K[X], FixedPrimeAP K a)
    {ε : ℝ} (he : 0<ε) :
    ∃ N : ℕ, ∀ A B : ℕ, N ≤ A → N ≤ B →
      semiprimeMass K A B (fun R P => Squarefree (R*P+h)) ≤ squarefreeConstant K h+ε := by
  have hε : 0<ε/2 := by positivity
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (finiteDensity_tendsto (K:=K) h) (ε/2) hε)
  have Hk := hk k le_rfl
  rw [Real.dist_eq] at Hk
  obtain ⟨N,H⟩ := semiprime_squarefree_upper h hap (cutoffPrimes K h k)
    (fun p hp => ⟨(mem_smoothPrimesK_iff.mp (mem_filter.mp hp).1).1,
      (mem_smoothPrimesK_iff.mp (mem_filter.mp hp).1).2.1,(mem_filter.mp hp).2⟩) hε
  refine ⟨N,?_⟩
  intro A B hA hB
  have hAB := H A B hA hB
  change _ ≤ finiteDensity K h k + ε/2 at hAB
  linarith only [hAB,(abs_lt.mp Hk).2]

end SuperPolyChar2.Part46k2
