import SuperPolyChar2.FrobRankNullityObstruction

/-! # Four-term Chen–Möbius identity at quarter-degree roughness -/
namespace SuperPolyChar2.FrobObstruction
open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]

/-- Quarter-rough degree-n shifts have at most three prime factors
counted with multiplicity. Sq counts every nonsquarefree member,
including triples with a repeat; N3 counts only squarefree triples. -/
theorem chen_mobius_four_term {n z : ℕ} (hn : 0<n) (zn : z<n)
    (quarter : n<4*(z+1)) {h : K[X]} (hh : h=0 ∨ h.natDegree<n) :
    let In := monicIrredFinsetK K n
    let Srough := In.filter (fun P => ∀ Q ∈ smoothPrimesK K z, ¬ Q ∣ P+h)
    let Sq := Srough.filter (fun P => ¬ Squarefree (P+h))
    let N3 := Srough.filter (fun P =>
      Squarefree (P+h) ∧ (normalizedFactors (P+h)).card=3)
    (2:ℤ)*((In.filter (fun P => Irreducible (P+h))).card:ℤ) =
      (Srough.card:ℤ)-(Sq.card:ℤ)-2*(N3.card:ℤ)-∑ P∈Srough,muK (P+h) := by
  intro In Srough Sq N3
  have hPh_mon : ∀ P ∈ In, (P + h).Monic ∧ (P + h).natDegree = n := fun P hP => by
    obtain ⟨hPm, hPd, _⟩ := mem_monicIrredFinsetK.mp hP
    rcases hh with rfl | hlt
    · simpa using ⟨hPm, hPd⟩
    · have hdeg_lt : h.degree < P.degree := by
        rw [Polynomial.degree_eq_natDegree hPm.ne_zero, hPd]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt)
      exact ⟨hPm.add_of_left hdeg_lt, by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_lt, hPd]⟩
  have htwin_eq : In.filter (fun P => Irreducible (P + h)) = Srough.filter (fun P => Irreducible (P + h)) := by
    ext P; simp only [Srough, Finset.mem_filter]
    constructor
    · rintro ⟨hP, hIrr⟩
      refine ⟨⟨hP, fun Q hQ hdvd => ?_⟩, hIrr⟩
      obtain ⟨hQm, hQ1, hQz, hQIrr⟩ := mem_smoothPrimesK.mp hQ
      have hPhd := (hPh_mon P hP).2
      rcases hIrr.dvd_iff.mp hdvd with hu | hass
      · exact hQIrr.not_isUnit hu
      · obtain ⟨u, hu⟩ := hass
        have hdeg := congrArg Polynomial.natDegree hu
        rw [Polynomial.natDegree_mul hIrr.ne_zero u.ne_zero,
          Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero, hPhd] at hdeg
        omega
    · rintro ⟨⟨hP, _⟩, hIrr⟩; exact ⟨hP, hIrr⟩
  rw [htwin_eq]
  have hcard_le3 : ∀ P ∈ Srough,
      1 ≤ (UniqueFactorizationMonoid.normalizedFactors (P + h)).card ∧
      (UniqueFactorizationMonoid.normalizedFactors (P + h )).card ≤ 3 := fun P hP => by
    obtain ⟨hPIn, hrough⟩ := Finset.mem_filter.mp hP
    obtain ⟨hmon, hdeg⟩ := hPh_mon P hPIn
    set nf := UniqueFactorizationMonoid.normalizedFactors (P + h)
    have hprod_deg : (nf.map Polynomial.natDegree).sum = n := by
      have hp := prod_normalizedFactors_monic hmon
      have hdeg_m : ∀ s : Multiset K[X], (∀ Q ∈ s, Q.Monic) → s.prod.natDegree = (s.map Polynomial.natDegree).sum := by
        intro s; induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro hs; rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
          have ham := hs a (Multiset.mem_cons_self a s)
          have hsm : s.prod.Monic := by
            simpa using Polynomial.monic_multiset_prod_of_monic s id (fun c hc => hs c (Multiset.mem_cons_of_mem hc))
          rw [Polynomial.natDegree_mul ham.ne_zero hsm.ne_zero, ih (fun c hc => hs c (Multiset.mem_cons_of_mem hc))]
      rw [← hdeg, ← hp]
      exact (hdeg_m nf (fun Q hQ => monic_of_mem_irredSuppK (Multiset.mem_toFinset.mpr hQ))).symm
    have hgt_z : ∀ Q ∈ nf, z + 1 ≤ Q.natDegree := fun Q hQ => by
      have hQm := monic_of_mem_irredSuppK (Multiset.mem_toFinset.mpr hQ)
      have hQIrr := UniqueFactorizationMonoid.irreducible_of_normalized_factor Q hQ
      have hQdvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ
      by_contra hlt; push Not at hlt
      exact hrough Q (mem_smoothPrimesK.mpr ⟨hQm, Irreducible.natDegree_pos hQIrr, by omega, hQIrr⟩) hQdvd
    have hsum_ge : nf.card * (z + 1) ≤ n := by
      rw [← hprod_deg]
      have hgen : ∀ s : Multiset K[X], (∀ Q ∈ s, z + 1 ≤ Q.natDegree) → s.card * (z + 1) ≤ (s.map Polynomial.natDegree).sum := by
        intro s; induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro hs; rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
          have ha := hs a (Multiset.mem_cons_self a s)
          have hs' := ih (fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ))
          have : (s.card + 1) * (z + 1) = s.card * (z + 1) + (z + 1) := by ring
          omega
      exact hgen nf hgt_z
    have hne0 : nf.card ≠ 0 := fun h0 => by
      have hemp : nf = 0 := Multiset.card_eq_zero.mp h0
      rw [hemp, Multiset.map_zero, Multiset.sum_zero] at hprod_deg; omega
    refine ⟨by omega, ?_⟩
    by_contra hgt
    have h4 : 4*(z+1) ≤ nf.card*(z+1) := Nat.mul_le_mul_right _ (by omega)
    omega

  have point (P : K[X]) (hP : P∈Srough) :
      (2:ℤ)*(if Irreducible (P+h) then 1 else 0) =
        1-(if ¬Squarefree (P+h) then 1 else 0) -
        2*(if Squarefree (P+h) ∧ (normalizedFactors (P+h)).card=3 then 1 else 0) -
        muK (P+h) := by
    have hmon := (hPh_mon P (mem_filter.mp hP).1).1
    obtain ⟨lo,hi⟩ := hcard_le3 P hP
    by_cases irr : Irreducible (P+h)
    · simp [irr,normalizedFactors_irreducible,muK_irreducible]
    have notOne : (normalizedFactors (P+h)).card ≠ 1 := by
      intro oneN
      obtain ⟨Q,eq⟩ := Multiset.card_eq_one.mp oneN
      have qirr := irreducible_of_normalized_factor Q (by rw [eq]; exact Multiset.mem_singleton_self Q)
      have eqF := prod_normalizedFactors_monic hmon
      rw [eq,Multiset.prod_singleton] at eqF
      exact irr (eqF ▸ qirr)
    by_cases sf : Squarefree (P+h)
    · have h23 : (normalizedFactors (P+h)).card=2 ∨ (normalizedFactors (P+h)).card=3 := by omega
      rcases h23 with h2|h3
      · norm_num [irr,sf,muK,h2]
      · norm_num [irr,sf,muK,h3]
    · norm_num [irr,sf,muK_of_not_squarefree]
  have sum := sum_congr rfl point
  simp only [←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at sum
  have card_filter_int (f : K[X] → Prop) [DecidablePred f] :
      (∑ P∈Srough, if f P then (1:ℤ) else 0) = ((Srough.filter f).card:ℤ) := by
    simp [sum_boole]
  rw [card_filter_int,card_filter_int,card_filter_int] at sum
  exact sum

theorem chen_mobius_four_term_quarter {n z : ℕ} (hn : 0<n) (zn : z<n)
    (quarter : n/4≤z) {h : K[X]} (hh : h=0 ∨ h.natDegree<n) :
    let In := monicIrredFinsetK K n
    let Srough := In.filter (fun P => ∀ Q ∈ smoothPrimesK K z, ¬ Q ∣ P+h)
    let Sq := Srough.filter (fun P => ¬ Squarefree (P+h))
    let N3 := Srough.filter (fun P =>
      Squarefree (P+h) ∧ (normalizedFactors (P+h)).card=3)
    (2:ℤ)*((In.filter (fun P => Irreducible (P+h))).card:ℤ) =
      (Srough.card:ℤ)-(Sq.card:ℤ)-2*(N3.card:ℤ)-∑ P∈Srough,muK (P+h) :=
  chen_mobius_four_term hn zn (by omega) hh

omit [Fintype K] in
theorem twin_pos_of_four_term_budget {T S Q N : ℕ} {m : ℤ}
    (identity : 2*(T:ℤ)=(S:ℤ)-(Q:ℤ)-2*(N:ℤ)-m)
    {eps : ℝ} (hp : 0<eps) (Spos : 0<S)
    (sieve : (Q:ℝ)+2*(N:ℝ)≤(1-2*eps)*(S:ℝ))
    (cancel : (m:ℝ)≤eps*(S:ℝ)) : 0<T := by
  have step : 2*(T:ℝ)=(S:ℝ)-(Q:ℝ)-2*(N:ℝ)-(m:ℝ) := by exact_mod_cast identity
  have prod : 0<eps*(S:ℝ) := mul_pos hp (by exact_mod_cast Spos)
  have TP : 0<(T:ℝ) := by linarith only [step,sieve,cancel,prod]
  exact_mod_cast TP

end SuperPolyChar2.FrobObstruction
#print axioms SuperPolyChar2.FrobObstruction.chen_mobius_four_term
#print axioms SuperPolyChar2.FrobObstruction.chen_mobius_four_term_quarter
#print axioms SuperPolyChar2.FrobObstruction.twin_pos_of_four_term_budget
