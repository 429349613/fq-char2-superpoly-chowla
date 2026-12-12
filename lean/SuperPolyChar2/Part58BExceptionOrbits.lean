import SuperPolyChar2.Part33aSelberg1DApModQ
import SuperPolyChar2.Part47jCharacterWeights

/-! # Binary whole-orbit inactivity counts

A condition at one representative of a Frobenius orbit is encoded by a
polynomial residue modulo its monic irreducible. The choices are made per
orbit, not per geometric point.
-/
namespace SuperPolyChar2.Part58BExceptionOrbits
open Polynomial Finset Filter
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b2CS
open Part33a Part36b1b
open scoped Classical Topology
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeDegreeLTK

theorem one_class_card {J : ℕ} {D : K[X]} (dm : D.Monic) (z : K[X]) :
    ((univ : Finset (degreeLT K J)).filter (fun a => D ∣ a.1 - z)).card ≤
      qK K ^ (J - D.natDegree) := by
  by_cases H : D.natDegree ≤ J
  · exact le_of_eq (by simpa only [one_mul,sub_eq_add_neg] using
      card_degreeLTK_ap_dvd (Q := (1:K[X])) (C := -z) dm isCoprime_one_left H)
  · rw [Nat.sub_eq_zero_of_le (by omega : J ≤ D.natDegree), pow_zero]
    simpa only [one_mul,sub_eq_add_neg] using card_degreeLTK_ap_dvd_le_one (Q := (1:K[X])) (C := -z)
      dm isCoprime_one_left (by omega : J ≤ D.natDegree)

theorem assignment_card {J : ℕ} (T : Finset K[X])
    (tp : ∀ p ∈ T, p.Monic ∧ Prime p) (r : T → K[X]) :
    ((univ : Finset (degreeLT K J)).filter
      (fun a => ∀ p : T, p.1 ∣ a.1 - r p)).card ≤
        qK K ^ (J - ∑ p ∈ T, p.natDegree) := by
  let F := (univ : Finset (degreeLT K J)).filter (fun a => ∀ p : T, p.1 ∣ a.1 - r p)
  change F.card ≤ _
  by_cases ne : F.Nonempty
  · obtain ⟨z,hz⟩ := ne
    have zm := (mem_filter.mp hz).2
    let D := ∏ p ∈ T,p
    have dm : D.Monic := monic_prod_of_monic T id (fun p hp => (tp p hp).1)
    have dd : D.natDegree = ∑ p ∈ T,p.natDegree :=
      natDegree_prod_of_monic T id (fun p hp => (tp p hp).1)
    rw [←dd]
    refine (card_le_card (s := F)
      (t := (univ : Finset (degreeLT K J)).filter (fun a => D ∣ a.1-z.1)) ?_).trans
      (one_class_card dm z.1)
    intro a ha
    have am := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨mem_univ a,?_⟩
    apply (prod_monic_primes_dvd_iff_K (fun p hp => (tp p hp).1)
      (fun p hp => (tp p hp).2) _).mpr
    intro p hp
    let x : T := ⟨p,hp⟩
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (am x) (zm x)
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _

/-- Each orbit has at most C allowed polynomial residues (repetitions in
the labels are harmless). Their prescribed degrees need not sum to ≤ J. -/
theorem allowed_card {J C : ℕ} (T : Finset K[X])
    (tp : ∀ p ∈ T, p.Monic ∧ Prime p) (r : T → Fin C → K[X]) :
    ((univ : Finset (degreeLT K J)).filter
      (fun a => ∀ p : T, ∃ x : Fin C, p.1 ∣ a.1 - r p x)).card ≤
        C^T.card * qK K ^ (J - ∑ p ∈ T, p.natDegree) := by
  let F := fun x : T → Fin C => (univ : Finset (degreeLT K J)).filter
    (fun a => ∀ p : T, p.1 ∣ a.1 - r p (x p))
  have inc : (univ.filter (fun a : degreeLT K J => ∀ p : T, ∃ x : Fin C, p.1 ∣ a.1-r p x)) ⊆
      (univ : Finset (T → Fin C)).biUnion F := by
    intro a ha
    choose x hx using (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  calc
    _ ≤ ((univ : Finset (T → Fin C)).biUnion F).card := card_le_card inc
    _ ≤ ∑ x : T → Fin C, (F x).card := card_biUnion_le
    _ ≤ ∑ _x : T → Fin C, qK K ^ (J - ∑ p ∈ T,p.natDegree) :=
      sum_le_sum fun x _ => assignment_card T tp (fun p => r p (x p))
    _ = _ := by simp

/-- Whole-orbit union bound for any family of admissible subsets. The
final combinatorial cost is (2*C)^#S, not a geometric-root binomial. -/
theorem whole_orbit_card {J C s : ℕ} (S : Finset K[X]) (c1 : 1 ≤ C)
    (sp : ∀ p ∈ S, p.Monic ∧ Prime p) (r : K[X] → Fin C → K[X]) :
    ((univ : Finset (degreeLT K J)).filter
      (fun a => ∃ T ⊆ S, s ≤ ∑ p ∈ T, p.natDegree ∧
        ∀ p : T, ∃ x : Fin C, p.1 ∣ a.1 - r p.1 x)).card ≤
        (2*C)^S.card * qK K ^ (J - s) := by
  let A := S.powerset.filter (fun T => s ≤ ∑ p ∈ T, p.natDegree)
  let F := fun T : Finset K[X] => (univ : Finset (degreeLT K J)).filter
    (fun a => ∀ p : T, ∃ x : Fin C, p.1 ∣ a.1 - r p.1 x)
  have q1 : 0 < qK K := Fintype.card_pos
  have inc : ((univ : Finset (degreeLT K J)).filter
      (fun a => ∃ T ⊆ S, s ≤ ∑ p ∈ T, p.natDegree ∧
        ∀ p : T, ∃ x : Fin C, p.1 ∣ a.1 - r p.1 x)) ⊆ A.biUnion F := by
    intro a ha
    obtain ⟨T,ts,hd,hr⟩ := (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨mem_powerset.mpr ts,hd⟩,
      mem_filter.mpr ⟨mem_univ _,hr⟩⟩
  calc
    _ ≤ (A.biUnion F).card := card_le_card inc
    _ ≤ ∑ T ∈ A, (F T).card := card_biUnion_le
    _ ≤ ∑ _T ∈ A, C^S.card * qK K ^ (J-s) := by
      apply sum_le_sum
      intro T hT
      have ts := mem_powerset.mp (mem_filter.mp hT).1
      have hd := (mem_filter.mp hT).2
      refine (allowed_card T (fun p hp => sp p (ts hp)) (fun p => r p.1)).trans ?_
      exact Nat.mul_le_mul
        (Nat.pow_le_pow_right (by omega : 0 < C) (card_le_card ts))
        (Nat.pow_le_pow_right q1 (by omega))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_pow, mul_assoc]
      have hA : A.card ≤ 2^S.card := (card_filter_le ..).trans_eq (card_powerset _)
      exact Nat.mul_le_mul_right _ hA


/-- Large irreducible orbit degrees pay for their number. A fixed small-degree
cutoff leaves only a fixed finite set of possible small monic factors. -/
theorem orbit_support_bound (S : Finset K[X]) (B : ℕ)
    (sm : ∀ p ∈ S, p.Monic) :
    (B+1)*S.card ≤
      (B+1)*(monicDegLeFinsetK K B).card + ∑ p ∈ S, p.natDegree := by
  let lo := S.filter (fun p => p.natDegree ≤ B)
  let hi := S.filter (fun p => ¬ p.natDegree ≤ B)
  have li : lo ⊆ monicDegLeFinsetK K B := fun p hp =>
    mem_monicDegLeFinsetK.mpr ⟨sm p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have split : lo.card + hi.card = S.card := card_filter_add_card_filter_not ..
  calc
    _ = (B+1)*lo.card + (B+1)*hi.card := by rw [←split,mul_add]
    _ ≤ (B+1)*(monicDegLeFinsetK K B).card + ∑ p ∈ S,p.natDegree :=
      Nat.add_le_add (Nat.mul_le_mul_left (B+1) (card_le_card li)) (by
      calc
        _ = ∑ _p ∈ hi, (B+1) := by rw [sum_const,nsmul_eq_mul]; exact Nat.mul_comm _ _
        _ ≤ ∑ p ∈ hi, p.natDegree :=
          by
            apply sum_le_sum
            intro p hp
            change p ∈ S.filter (fun p : K[X] => ¬ p.natDegree ≤ B) at hp
            have hb := (mem_filter.mp hp).2
            omega
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))

/-- A sequence of monic prime supports with linear degree budget has
sublinear orbit count, by letting the fixed small-degree cutoff grow. -/
theorem orbit_support_eventually {S : ℕ → Finset K[X]} (k : ℕ)
    (sm : ∀ n p, p ∈ S n → p.Monic)
    (deg : ∀ᶠ n : ℕ in atTop, (∑ p ∈ S n, p.natDegree) ≤ k*n)
    {eps : ℝ} (ep : 0 < eps) :
    ∀ᶠ n : ℕ in atTop, ((S n).card:ℝ) ≤ eps*n := by
  obtain ⟨B,hB⟩ := exists_nat_gt ((2*(k:ℝ))/eps)
  let N := (monicDegLeFinsetK K B).card
  obtain ⟨M,hM⟩ := exists_nat_gt ((2*(N:ℝ))/eps)
  filter_upwards [deg,eventually_ge_atTop M] with n dn mn
  have b0 : (0:ℝ) < (B:ℝ)+1 := by positivity
  have BB : (k:ℝ) ≤ (eps/2)*((B:ℝ)+1) := by
    have z := (div_lt_iff₀ ep).mp hB
    nlinarith
  have MM : (N:ℝ) ≤ (eps/2)*(n:ℝ) := by
    have z := (div_lt_iff₀ ep).mp hM
    have mn' : (M:ℝ) ≤ n := by exact_mod_cast mn
    nlinarith [mul_le_mul_of_nonneg_left mn' ep.le]
  have C : ((B:ℝ)+1)*((S n).card:ℝ) ≤ ((B:ℝ)+1)*(N:ℝ)+(k:ℝ)*(n:ℝ) := by
    exact_mod_cast (orbit_support_bound (S n) B (sm n)).trans (Nat.add_le_add_left dn _)
  apply (le_of_mul_le_mul_left ?_ b0)
  calc
    _ ≤ ((B:ℝ)+1)*(N:ℝ)+(k:ℝ)*(n:ℝ) := C
    _ ≤ ((B:ℝ)+1)*(eps/2*(n:ℝ))+(eps/2*((B:ℝ)+1))*(n:ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left MM b0.le)
        (mul_le_mul_of_nonneg_right BB (Nat.cast_nonneg _))
    _ = _ := by ring

/-- With up to three allowed values per orbit, linear codimension yields
an exponential bound on the fraction of bad binary parameters. -/
theorem binary_activity_decay (S : ℕ → Finset (ZMod 2)[X]) (k C : ℕ)
    (c1 : 1 ≤ C) (c3 : C ≤ 3)
    (sp : ∀ n p, p ∈ S n → p.Monic ∧ Prime p)
    (deg : ∀ᶠ n : ℕ in atTop, (∑ p ∈ S n,p.natDegree) ≤ k*n)
    (J s : ℕ → ℕ) (r : ℕ → (ZMod 2)[X] → Fin C → (ZMod 2)[X])
    {δ : ℝ} (δ0 : 0 < δ)
    (codim : ∀ᶠ n : ℕ in atTop, δ*n ≤ ((min (J n) (s n)):ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      (((univ : Finset (degreeLT (ZMod 2) (J n))).filter
        (fun a => ∃ T ⊆ S n, s n ≤ ∑ p ∈ T, p.natDegree ∧
          ∀ p : T, ∃ x : Fin C, p.1 ∣ a.1 - r n p.1 x)).card:ℝ) / 2^(J n) ≤
        (2:ℝ)^(-δ/2*n) := by
  filter_upwards [orbit_support_eventually k (fun n p hp => (sp n p hp).1)
    deg (show 0 < δ/6 by positivity),codim] with n small cod
  have A := whole_orbit_card (J:=J n) (s:=s n) (S n) c1 (sp n) (r n)
  simp only [qK,ZMod.card] at A
  have B := A.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (show 2*C ≤ 2^3 by omega) (S n).card))
  rw [←pow_mul,←pow_add] at B
  have bd : (3*(S n).card : ℝ) ≤ (δ/2)*(n:ℝ) := by
    linarith
  have eq : (J n-s n)+min (J n) (s n) = J n := by omega
  calc
    _ ≤ (2:ℝ)^(3*(S n).card + (J n-s n)) / (2:ℝ)^(J n) :=
      div_le_div_of_nonneg_right (by exact_mod_cast B) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_sub (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      have eq' : (((J n-s n:ℕ):ℝ)) + (min (J n) (s n):ℝ) = J n := by exact_mod_cast eq
      linarith only [bd,eq',cod]

/-- For a genuine Wronskian numerator of the shape constant plus M²A⁴,
one orbit on which M is a unit imposes one polynomial residue. -/
theorem fourth_power_pole_residue {K : Type*} [Field K] [CharP K 2]
    {p M F a a₀ : K[X]} (pp : Prime p) (M0 : ¬p ∣ M)
    (ha : p ∣ F+M^2*a^4) (ha₀ : p ∣ F+M^2*a₀^4) :
    p ∣ a-a₀ := by
  have E : (a-a₀)^4 = a^4-a₀^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,pow_mul]
    change frobenius (K[X]) 2 (frobenius (K[X]) 2 (a-a₀)) =
      frobenius (K[X]) 2 (frobenius (K[X]) 2 a) -
      frobenius (K[X]) 2 (frobenius (K[X]) 2 a₀)
    simp only [map_sub]
  have hd : p ∣ M^2*(a-a₀)^4 := by
    rw [E,show M^2*(a^4-a₀^4)=(F+M^2*a^4)-(F+M^2*a₀^4) by ring]
    exact dvd_sub ha ha₀
  exact pp.dvd_of_dvd_pow ((pp.dvd_or_dvd hd).resolve_left
    (fun h => M0 (pp.dvd_of_dvd_pow h)))

/-- Binary affine-pole activity failures: at least s geometric points are
inactive, counted by the sum of degrees of the matching prime orbits. -/
theorem fourth_power_activity_decay
    (S : ℕ → Finset (ZMod 2)[X]) (k : ℕ)
    (sp : ∀ n p, p ∈ S n → p.Monic ∧ Prime p)
    (deg : ∀ᶠ n : ℕ in atTop, (∑ p ∈ S n,p.natDegree) ≤ k*n)
    (J s : ℕ → ℕ) (M F : ℕ → (ZMod 2)[X])
    (unit : ∀ n p, p ∈ S n → ¬p ∣ M n)
    {δ : ℝ} (δ0 : 0 < δ)
    (codim : ∀ᶠ n : ℕ in atTop, δ*n ≤ ((min (J n) (s n)):ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      (((univ : Finset (degreeLT (ZMod 2) (J n))).filter (fun a =>
        s n ≤ ∑ p ∈ (S n).filter (fun p => p ∣ F n + (M n)^2*a.1^4),p.natDegree)).card:ℝ)
        / 2^(J n) ≤ (2:ℝ)^(-δ/2*n) := by
  let res : ℕ → (ZMod 2)[X] → Fin 1 → (ZMod 2)[X] := fun n p _ =>
    if he : ∃ a : (ZMod 2)[X], p ∣ F n + (M n)^2*a^4 then he.choose else 0
  filter_upwards [binary_activity_decay S k 1 le_rfl (by decide) sp deg J s res δ0 codim]
    with n hn
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_))
    (by positivity : 0 ≤ (2:ℝ)^(J n))).trans hn
  intro a ha
  obtain ⟨_,hs⟩ := mem_filter.mp ha
  let T := (S n).filter (fun p => p ∣ F n + (M n)^2*a.1^4)
  refine mem_filter.mpr ⟨mem_univ _,T,filter_subset _ _,hs,?_⟩
  intro p
  obtain ⟨bp,hb⟩ := mem_filter.mp p.2
  have ex : ∃ a' : (ZMod 2)[X], p.val ∣ F n + (M n)^2*a'^4 := ⟨a.1,hb⟩
  refine ⟨0,?_⟩
  simp only [res,dite_eq_left ex]
  exact fourth_power_pole_residue (sp n p.val bp).2 (unit n p.val bp) hb ex.choose_spec
end
end SuperPolyChar2.Part58BExceptionOrbits
#print axioms SuperPolyChar2.Part58BExceptionOrbits.whole_orbit_card


#print axioms SuperPolyChar2.Part58BExceptionOrbits.orbit_support_eventually




#print axioms SuperPolyChar2.Part58BExceptionOrbits.binary_activity_decay



#print axioms SuperPolyChar2.Part58BExceptionOrbits.fourth_power_pole_residue


#print axioms SuperPolyChar2.Part58BExceptionOrbits.fourth_power_activity_decay
