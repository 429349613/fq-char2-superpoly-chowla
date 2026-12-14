import SuperPolyChar2.Part63S86SmoothJet

/-! # S86 Case 1: ordered rough-prime boxes and the factorial

The actual cofactor is formed after removing the distinct large primes.
On the nonsquareful rough part, all orderings of its support give the
same summand. We discard distinctness only *after* extracting the smooth
degree profile, and only in the positive box of opposite-side weights.
The estimate on that box is a separate arithmetic input. -/

namespace SuperPolyChar2.Part63.S86.CaseOne
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open SuperPolyChar2.Part36b1b SuperPolyChar2.Part46f SuperPolyChar2.Part46h1
open SuperPolyChar2.Part63.S86.ThreeSmallest
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

/-- Cutoff a=ceil(n/x). Rough primes at the boundary are included. -/
def rough (a : ℕ) (F : K[X]) := (irredSuppK F).filter (fun P => a ≤ P.natDegree)

def cofactor (a : ℕ) (F : K[X]) : K[X] := F / (∏ P ∈ rough a F, P)

/-- Exactly the square-free requirement on the large part, not on U. -/
def Simple (a : ℕ) (F : K[X]) := ∀ P ∈ rough a F, ¬ P ^ 2 ∣ F

omit [Fintype K] in
theorem rough_properties {a : ℕ} {F P : K[X]} (hf : F.Monic) (hp : P ∈ rough a F) :
    P.Monic ∧ Irreducible P ∧ P ∣ F ∧ a ≤ P.natDegree := by
  obtain ⟨hP, hd⟩ := mem_filter.mp hp
  obtain ⟨pm,pi,pd⟩ := (mem_irredSuppK_iff hf.ne_zero).mp hP
  exact ⟨pm,pi,pd,hd⟩

omit [Fintype K] in
theorem rough_dvd (a : ℕ) {F : K[X]} (hf : F.Monic) : (∏ P ∈ rough a F, P) ∣ F := by
  calc
    _ ∣ ∏ P ∈ irredSuppK F, P := prod_dvd_prod_of_subset _ _ (fun P => P) (filter_subset _ _)
    _ ∣ ∏ P ∈ irredSuppK F, P ^ multK F P :=
      prod_dvd_prod_of_dvd _ _ fun P hP => dvd_pow_self P (multK_pos_of_mem_irredSuppK hP).ne'
    _ = F := (monic_eq_prod_irredSuppK hf).symm

omit [Fintype K] in
theorem split (a : ℕ) {F : K[X]} (hf : F.Monic) :
    cofactor a F * (∏ P ∈ rough a F, P) = F := by
  have hm : (∏ P ∈ rough a F, P).Monic :=
    monic_prod_of_monic _ _ fun _ hp => (rough_properties hf hp).1
  rw [mul_comm]
  exact EuclideanDomain.mul_div_cancel' hm.ne_zero (rough_dvd a hf)

omit [Fintype K] in
theorem cofactor_monic (a : ℕ) {F : K[X]} (hf : F.Monic) : (cofactor a F).Monic := by
  have hm : (∏ P ∈ rough a F, P).Monic :=
    monic_prod_of_monic _ _ fun _ hp => (rough_properties hf hp).1
  exact hm.of_mul_monic_right ((split a hf).symm ▸ hf)

omit [Fintype K] in
theorem cofactor_coprime {a : ℕ} {F P : K[X]} (hf : F.Monic)
    (hs : Simple a F) (hp : P ∈ rough a F) : IsCoprime P (cofactor a F) := by
  apply (rough_properties hf hp).2.1.coprime_iff_not_dvd.mpr
  intro hd
  apply hs P hp
  rw [sq]
  exact (mul_dvd_mul hd (dvd_prod_of_mem (fun Q => Q) hp)).trans (by
    rw [split a hf])

omit [Fintype K] in
theorem cofactor_smooth {a : ℕ} {F : K[X]} (hf : F.Monic) (hs : Simple a F)
    {P : K[X]} (hp : P ∈ irredSuppK (cofactor a F)) : P.natDegree < a := by
  obtain ⟨pm,pi,pd⟩ := (mem_irredSuppK_iff (cofactor_monic a hf).ne_zero).mp hp
  have cd : cofactor a F ∣ F := ⟨_, (split a hf).symm⟩
  by_contra! h
  have hP : P ∈ rough a F :=
    mem_filter.mpr ⟨(mem_irredSuppK_iff hf.ne_zero).mpr ⟨pm,pi,pd.trans cd⟩,h⟩
  exact pi.not_isUnit ((cofactor_coprime hf hs hP).isUnit_of_dvd pd)

omit [Fintype K] in
theorem split_degree (a : ℕ) {F : K[X]} (hf : F.Monic) :
    (cofactor a F).natDegree + ∑ P ∈ rough a F, P.natDegree = F.natDegree := by
  have hm (P) (hp : P ∈ rough a F) := (rough_properties hf hp).1
  rw [← natDegree_prod_of_monic _ (fun P => P) hm,
    ← (cofactor_monic a hf).natDegree_mul (monic_prod_of_monic _ _ hm), split a hf]

omit [Fintype K] in
theorem rough_card {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n)
    {F : K[X]} (hf : F.Monic) (hd : F.natDegree = n) :
    (rough ⌈(n:ℝ)/x⌉₊ F).card ≤ ⌊x⌋₊ := by
  let a := ⌈(n:ℝ)/x⌉₊
  have h : (rough a F).card * a ≤ n := by
    have hsum := sum_le_sum (s:=rough a F) (fun P hP => (rough_properties hf hP).2.2.2)
    rw [sum_const, smul_eq_mul] at hsum
    have he := split_degree a hf
    omega
  have h' : ((rough a F).card:ℝ) * (a:ℝ) ≤ n := by exact_mod_cast h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : ((rough a F).card:ℝ) * ((n:ℝ)/x) ≤ n :=
    (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)).trans h'
  apply Nat.le_floor
  rw [← mul_div_assoc, div_le_iff₀ hx, mul_comm (n:ℝ)] at he
  exact le_of_mul_le_mul_right he hn'

/-- Independent boxes keep the h-sieve, but permit repeated primes. -/
def primeBox (h : K[X]) {r : ℕ} (d : Fin r → ℕ) : Finset (Fin r → K[X]) :=
  Fintype.piFinset (fun i => (monicIrredFinsetK K (d i)).filter (fun P => ¬ P ∣ h))

omit [Fintype K] in
theorem not_dvd_shift {a : ℕ} {F h P : K[X]} (hf : F.Monic) (hc : IsCoprime h F)
    (hp : P ∈ rough a F) : ¬ P ∣ h := by
  obtain ⟨_,pi,pd,_⟩ := rough_properties hf hp
  exact fun dv => pi.not_isUnit (hc.isUnit_of_dvd' dv pd)

/-- One degree/cardinality/cofactor fibre, before ordering the rough primes. -/
structure Row (a n r : ℕ) (h U F : K[X]) : Prop where
  monic : F.Monic
  degree : F.natDegree = n
  gate : IsCoprime h F
  simple : Simple a F
  small : cofactor a F = U
  count : (rough a F).card = r

namespace Row
variable {a n r : ℕ} {h U F : K[X]}

def enum (b : Row a n r h U F) : Fin r ≃ ↥(rough a F) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, b.count])).symm

def tuple (b : Row a n r h U F) (σ : Equiv.Perm (Fin r)) (i : Fin r) : K[X] :=
  (b.enum (σ i)).val

omit [Fintype K] in
theorem tuple_mem (b : Row a n r h U F) (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    b.tuple σ i ∈ rough a F := (b.enum (σ i)).property

omit [Fintype K] in
theorem cofactor_data (b : Row a n r h U F) :
    U.Monic ∧ IsCoprime h U ∧ ∀ P ∈ irredSuppK U, P.natDegree < a := by
  rw [← b.small]
  exact ⟨cofactor_monic a b.monic, b.gate.of_isCoprime_of_dvd_right ⟨_, (split a b.monic).symm⟩,
    fun _ hp => cofactor_smooth b.monic b.simple hp⟩

omit [Fintype K] in
theorem recover (b : Row a n r h U F) (σ : Equiv.Perm (Fin r)) :
    U * ∏ i, b.tuple σ i = F := by
  have e : (∏ i, b.tuple σ i) = ∏ P ∈ rough a F, P :=
    ((σ.trans b.enum).prod_comp (fun P => P.val)).trans
      (prod_coe_sort _ (fun P => P))
  rw [e, ← b.small, split a b.monic]

omit [Fintype K] in
theorem degrees (b : Row a n r h U F) (σ : Equiv.Perm (Fin r)) :
    U.natDegree + ∑ i, (b.tuple σ i).natDegree = n := by
  have hm (i) (_ : i ∈ univ) := (rough_properties b.monic (b.tuple_mem σ i)).1
  rw [← natDegree_prod_of_monic _ (b.tuple σ) hm,
    ← b.cofactor_data.1.natDegree_mul (monic_prod_of_monic _ _ hm), b.recover, b.degree]

omit [Fintype K] in
theorem bounds (b : Row a n r h U F) (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    (b.tuple σ i).natDegree ∈ Ico a (n+1) := by
  obtain ⟨_,_,pd,pa⟩ := rough_properties b.monic (b.tuple_mem σ i)
  exact mem_Ico.mpr ⟨pa, (natDegree_le_of_dvd pd b.monic.ne_zero).trans_lt
    (b.degree.trans_lt (Nat.lt_succ_self n))⟩

theorem tuple_box (b : Row a n r h U F) (σ : Equiv.Perm (Fin r)) :
    b.tuple σ ∈ primeBox h (fun i => (b.tuple σ i).natDegree) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  obtain ⟨pm,pi,_,_⟩ := rough_properties b.monic (b.tuple_mem σ i)
  exact mem_filter.mpr ⟨mem_monicIrredFinsetK.mpr ⟨pm,rfl,pi⟩,
    not_dvd_shift b.monic b.gate (b.tuple_mem σ i)⟩

theorem extract (b : Row a n r h U F) (σ : Equiv.Perm (Fin r)) (x : ℝ) (hn : 0 < n) :
    movingSmoothCollar n (s86SmoothDegreeWeight x n) F =
      (n:ℝ) * cube univ (fun i => (b.tuple σ i).natDegree) (profile x n U) 0 := by
  have info (i : Fin r) := rough_properties b.monic (b.tuple_mem σ i)
  conv_lhs => rw [← b.recover σ]
  apply actual_degree_cube x hn b.cofactor_data.1 univ (b.tuple σ) _ _ (b.degrees σ)
  · intro i _
    have hc := cofactor_coprime b.monic b.simple (b.tuple_mem σ i)
    rw [b.small] at hc
    exact ⟨(info i).1, (info i).2.1, hc⟩
  · intro i _ j _ hij
    apply (info i).2.1.coprime_iff_not_dvd.mpr
    intro dv
    have e := monic_prime_dvd_prime_eq (info i).1 (info j).1
      (info i).2.1.prime (info j).2.1.prime dv
    exact hij (σ.injective (b.enum.injective (Subtype.ext e)))

end Row

/-- Opposite-side weight, evaluated on the actual shifted product. -/
def boxMass (h U : K[X]) (G : K[X] → ℝ) {r : ℕ} (d : Fin r → ℕ) : ℝ :=
  ∑ P ∈ primeBox h d, G (U * (∏ i, P i) + h)

def entry (x : ℝ) (n : ℕ) (h : K[X]) (G : K[X] → ℝ) (F : K[X]) : ℝ :=
  |movingSmoothCollar n (s86SmoothDegreeWeight x n) F| * G (F+h)

def ordered (x : ℝ) (a n r : ℕ) (h U : K[X]) (G : K[X] → ℝ) : ℝ :=
  (∑ d : Fin r → ↥(Ico a (n+1)), if (∑ i, (d i).val) = n - U.natDegree then
    |cube univ (fun i => (d i).val) (profile x n U) 0| *
      boxMass h U G (fun i => (d i).val) else 0) / (r.factorial:ℝ)

omit [Fintype K] in
private theorem ordered_inj {a n r : ℕ} {h U : K[X]} (B : Finset K[X])
    (hb : ∀ F ∈ B, Row a n r h U F) :
    Function.Injective (fun j : ↥B × Equiv.Perm (Fin r) =>
      (hb j.1.val j.1.property).tuple j.2) := by
  rintro ⟨F,σ⟩ ⟨F',σ'⟩ eq
  change (hb F.val F.property).tuple σ = (hb F'.val F'.property).tuple σ' at eq
  have e : F = F' := by
    apply Subtype.ext
    calc
      _ = U * ∏ i, (hb F.val F.property).tuple σ i :=
        ((hb F.val F.property).recover σ).symm
      _ = _ := by rw [eq, Row.recover]
  subst F'
  have es : σ = σ' := by
    apply Equiv.ext
    intro i
    exact (hb F.val F.property).enum.injective (Subtype.ext (congrFun eq i))
  rw [es]

omit [Fintype K] in
private theorem permutations (B : Finset K[X]) (r : ℕ) (H : K[X] → ℝ) :
    (∑ j : ↥B × Equiv.Perm (Fin r), H j.1.val) = (∑ F ∈ B, H F) * r.factorial := by
  rw [Fintype.sum_prod_type, ← sum_attach B H, sum_mul]
  change (∑ F ∈ B.attach, ∑ _σ : Equiv.Perm (Fin r), H F.val) = _
  apply sum_congr rfl
  intro F _
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- A whole true polynomial fibre embeds once for each of the r! orderings
of its distinct rough primes. After extracting the absolute profile, the
opposite-side sum can be extended to every tuple in the independent box,
including prime collisions. No claim about the collar on those collisions
is needed. -/
theorem row_ordered (x : ℝ) {a n r : ℕ} (hn : 0 < n) {h U : K[X]}
    (B : Finset K[X]) (hb : ∀ F ∈ B, Row a n r h U F)
    (G : K[X] → ℝ) (hg : ∀ Y, 0 ≤ G Y) :
    (∑ F ∈ B, entry x n h G F) ≤ (n:ℝ) * ordered x a n r h U G := by
  let J := ↥B × Equiv.Perm (Fin r)
  let P (j : J) := (hb j.1.val j.1.property).tuple j.2
  let d (j : J) (i : Fin r) : ↥(Ico a (n+1)) :=
    ⟨(P j i).natDegree, (hb j.1.val j.1.property).bounds j.2 i⟩
  have hinj : Function.Injective P := ordered_inj B hb
  have hr : 0 < (r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold ordered
  rw [← mul_div_assoc, le_div_iff₀ hr, ← permutations, ← sum_fiberwise univ d, mul_sum]
  apply sum_le_sum
  intro e _
  let A := univ.filter (fun j : J => d j = e)
  let D := fun i => (e i).val
  have deg (j) (hj : j ∈ A) : (fun i => (P j i).natDegree) = D := by
    funext i
    exact congrArg Subtype.val (congrFun (mem_filter.mp hj).2 i)
  have hd (j) (hj : j ∈ A) : (∑ i, D i) = n - U.natDegree := by
    rw [← deg j hj]
    change (∑ i, (P j i).natDegree) = n - U.natDegree
    have hdeg : U.natDegree + (∑ i, (P j i).natDegree) = n :=
      (hb j.1.val j.1.property).degrees j.2
    omega
  split
  next =>
    have into : A.image P ⊆ primeBox h D := by
      intro W hw
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
      rw [← deg j hj]
      exact (hb j.1.val j.1.property).tuple_box j.2
    unfold boxMass
    rw [mul_sum, mul_sum]
    apply sum_le_sum_of_injOn P hinj.injOn into
    · intro j hj
      have hE : movingSmoothCollar n (s86SmoothDegreeWeight x n) j.1.val =
          (n:ℝ) * cube univ (fun i => (P j i).natDegree) (profile x n U) 0 :=
        (hb j.1.val j.1.property).extract j.2 x hn
      have hF : U * ∏ i, P j i = j.1.val := (hb j.1.val j.1.property).recover j.2
      rw [deg j hj] at hE
      exact le_of_eq (by rw [entry, hE, hF, abs_mul, Nat.abs_cast, mul_assoc])
    · intro W _ _
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (abs_nonneg _) (hg _))
  next he =>
    have empty : A = ∅ := eq_empty_iff_forall_notMem.mpr (fun j hj => he (hd j hj))
    change (∑ j ∈ A, entry x n h G j.1.val) ≤ _
    rw [empty, sum_empty, mul_zero]

/-- The only opposite-side input. Its scale B is outside the 1/|U| times
inverse-totient-square weight; for an unnormalised prime row the natural
choice is a constant times q^n times the singular series. -/
def BoxEstimate (x : ℝ) (n : ℕ) (h : K[X]) (G : K[X] → ℝ) (B : ℝ) : Prop :=
  ∀ U : K[X], U.Monic → IsCoprime h U → 5 * U.natDegree ≤ 2*n →
    (∀ P ∈ irredSuppK U, (P.natDegree:ℝ) < (n:ℝ)/x) →
    ∀ r : ℕ, 2 ≤ r → r ≤ ⌊x⌋₊ → ∀ d : Fin r → ℕ,
    (∀ i, (n:ℝ)/x ≤ d i) → (∑ i, d i) = n - U.natDegree →
    boxMass h U G d ≤ B * sieve U / ∏ i, (d i:ℝ)

private theorem tiny_tuple {x : ℝ} (hx : 20000 < x) {n : ℕ} (hn : 0 < n)
    {U : K[X]} (hm : U.Monic) (hu : 5 * U.natDegree ≤ 2*n)
    {r : ℕ} (hr : r < 2) (d : Fin r → ℕ) (he : (∑ i, d i) = n - U.natDegree) :
    cube univ d (profile x n U) 0 = 0 := by
  obtain ⟨ga,gb⟩ := profile_gaps hx hn hm hu
  have h₀ := ga 0 (by simp)
  have hN : profile x n U (n-U.natDegree) = 0 := gb 0 (by simp)
  interval_cases r
  · simp [cube, h₀]
  · have hz : d 0 = n - U.natDegree := by simpa only [Fin.sum_univ_one] using he
    rw [show (univ : Finset (Fin 1)) = insert 0 ∅ by decide, cube_insert (notMem_empty _)]
    simp [cube, h₀, hz, hN]

theorem ordered_bound {x : ℝ} (hx : 20000 < x) {n : ℕ} (hn : 0 < n)
    {h U : K[X]} (hm : U.Monic) (hc : IsCoprime h U) (hu : 5 * U.natDegree ≤ 2*n)
    (hs : ∀ P ∈ irredSuppK U, (P.natDegree:ℝ) < (n:ℝ)/x)
    {G : K[X] → ℝ} {B : ℝ} (hB : BoxEstimate x n h G B)
    {r : ℕ} (hr : r ≤ ⌊x⌋₊) :
    ordered x ⌈(n:ℝ)/x⌉₊ n r h U G ≤
      B * sieve U * exactLayer (Ico ⌈(n:ℝ)/x⌉₊ (n+1)) r (n-U.natDegree)
        (fun d => |cube univ d (profile x n U) 0|) := by
  rw [ordered, exactLayer, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_sum]
  apply sum_le_sum
  intro d _
  split
  next hsum =>
    let D : Fin r → ℕ := fun i => (d i).val
    change |cube univ D _ 0| * boxMass h U G D ≤
      B * sieve U * (|cube univ D _ 0| / _)
    by_cases h₂ : 2 ≤ r
    · have hl (i : Fin r) : (n:ℝ)/x ≤ D i :=
        Nat.ceil_le.mp (mem_Ico.mp (d i).property).1
      apply (mul_le_mul_of_nonneg_left (hB U hm hc hu hs r h₂ hr D hl hsum)
        (abs_nonneg _)).trans
      exact le_of_eq (by unfold D; ring)
    · rw [tiny_tuple hx hn hm hu (by omega) D hsum, abs_zero, zero_mul, zero_div, mul_zero]
  next => rw [mul_zero]

/-- Actual Case 1 in the gated sum. The cutoff and the nonsquareful
restriction are imposed only on the rough factors. -/
def family (x : ℝ) (n : ℕ) (h : K[X]) : Finset K[X] :=
  (monics K n).filter fun F => IsCoprime h F ∧ Simple ⌈(n:ℝ)/x⌉₊ F ∧
    5 * (cofactor ⌈(n:ℝ)/x⌉₊ F).natDegree ≤ 2 * n

def smallSet (x : ℝ) (n : ℕ) (h : K[X]) :=
  (family x n h).image (cofactor ⌈(n:ℝ)/x⌉₊)

theorem smallSet_spec {x : ℝ} {n : ℕ} {h U : K[X]} (hm : U ∈ smallSet x n h) :
    U.Monic ∧ IsCoprime h U ∧ 5 * U.natDegree ≤ 2*n ∧
      ∀ P ∈ irredSuppK U, (P.natDegree:ℝ) < (n:ℝ)/x := by
  obtain ⟨F,hF,rfl⟩ := mem_image.mp hm
  obtain ⟨hf,hc,hs,hu⟩ := mem_filter.mp hF
  have hf' := (mem_monic_layer.mp hf).1
  exact ⟨cofactor_monic _ hf',
    hc.of_isCoprime_of_dvd_right ⟨_, (split _ hf').symm⟩, hu,
    fun _ hp => Nat.lt_ceil.mp (cofactor_smooth hf' hs hp)⟩

/-- The reduction to the full weighted degree-profile sum, *without* an
asymptotic allowance or an unexplained multiplicity factor. -/
theorem family_profiles {x : ℝ} (hx : 20000 < x) {n : ℕ} (hn : 0 < n)
    {h : K[X]} {G : K[X] → ℝ} (hg : ∀ Y, 0 ≤ G Y)
    {B : ℝ} (hB : BoxEstimate x n h G B) :
    (∑ F ∈ family x n h, entry x n h G F) ≤
      B * profileSum x n (smallSet x n h) (⌊x⌋₊+1) := by
  let a := ⌈(n:ℝ)/x⌉₊
  have him (F : K[X]) (hf : F ∈ family x n h) : cofactor a F ∈ smallSet x n h :=
    mem_image_of_mem _ hf
  rw [← sum_fiberwise_of_maps_to him, profileSum, ← mul_assoc, mul_sum]
  apply sum_le_sum
  intro U hu
  obtain ⟨hm,hc,hs,hd⟩ := smallSet_spec hu
  let T := (family x n h).filter (fun F => cofactor a F = U)
  have deg (F) (hf : F ∈ T) : (rough a F).card ∈ range (⌊x⌋₊+1) := by
    obtain ⟨hFm,hFd⟩ := mem_monic_layer.mp (mem_filter.mp (mem_filter.mp hf).1).1
    exact mem_range.mpr (Nat.lt_succ_of_le (rough_card (by linarith : 0 < x) hn hFm hFd))
  rw [← sum_fiberwise_of_maps_to deg, ← mul_assoc, mul_sum]
  apply sum_le_sum
  intro r hr
  let A := T.filter (fun F => (rough a F).card = r)
  have hb (F : K[X]) (hf : F ∈ A) : Row a n r h U F := by
    obtain ⟨hF,hr'⟩ := mem_filter.mp hf
    obtain ⟨he,hu'⟩ := mem_filter.mp hF
    obtain ⟨hFm,hc',hs',_⟩ := mem_filter.mp he
    obtain ⟨hFm',hFd⟩ := mem_monic_layer.mp hFm
    exact ⟨hFm',hFd,hc',hs',hu',hr'⟩
  apply (row_ordered x hn A hb G hg).trans
  have h := ordered_bound hx hn hm hc hs hd hB (Nat.le_of_lt_succ (mem_range.mp hr))
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans (le_of_eq (by ring))

universe u

/-- Conditional only on the opposite-side arithmetic box estimate.
C is independent of the field, shift, degree, cutoff and weight. -/
theorem family_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type u} [Field F] [Fintype F] [CharP F 2] (x : ℝ),
      20000 < x → ∀ n : ℕ, 1 ≤ (n:ℝ)/x → ∀ (h : F[X]) (G : F[X] → ℝ) (B : ℝ),
      (∀ Y, 0 ≤ G Y) → 0 ≤ B → BoxEstimate x n h G B →
      (∑ f ∈ family x n h, entry x n h G f) ≤ B * (C * smoothCollarRate x) := by
  obtain ⟨C,hC,hb⟩ := profileSum_bound.{u}
  refine ⟨C,hC,?_⟩
  intro F _ _ _ x hx n hy h G B hg hB he
  have hn : 0 < n := by
    by_contra! h'
    rw [show n = 0 by omega, Nat.cast_zero, zero_div] at hy
    linarith
  have hl : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have H := hb x hx n hy (smallSet x n h) (⌊x⌋₊-1)
    (fun _ hu => (smallSet_spec hu).1) (fun _ hu => (smallSet_spec hu).2.2.1)
    (fun _ hu => (smallSet_spec hu).2.2.2)
  rw [show ⌊x⌋₊-1+2 = ⌊x⌋₊+1 by omega] at H
  exact (family_profiles hx hn hg he).trans (mul_le_mul_of_nonneg_left H hB)

end
end SuperPolyChar2.Part63.S86.CaseOne
