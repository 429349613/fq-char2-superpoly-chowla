import SuperPolyChar2.Part53RoughRayProducts
import SuperPolyChar2.Part53FixedRayPrime
import SuperPolyChar2.Part53RayInversion
import SuperPolyChar2.Part53RayPrincipal

/-! # The actual rough population below the three-factor threshold -/
namespace SuperPolyChar2.Part53FixedRoughBinPrime
open Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open UniqueFactorizationMonoid Part53RoughRayProducts
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

def Rough (z : ℕ) (F : K[X]) : Prop :=
  ∀ P ∈ normalizedFactors F, z ≤ P.natDegree

/-- Actual rough polynomials below the three-factor threshold, including
the prime-square diagonal. -/
theorem prime_or_two {F : K[X]} (mon : F.Monic) {z : ℕ}
    (hp : 0 < F.natDegree) (h : F.natDegree < 3*z) (r : Rough z F) :
    (Irreducible F ∧ z ≤ F.natDegree) ∨
      ∃ P Q : K[X], P.Monic ∧ Q.Monic ∧ Irreducible P ∧ Irreducible Q ∧
        z ≤ P.natDegree ∧ z ≤ Q.natDegree ∧ F = P*Q := by
  have hc := normalized_factor_count F r
  have cnt : (normalizedFactors F).card < 3 := by
    by_contra! c
    exact (Nat.not_le_of_gt h) ((Nat.mul_le_mul_right z c).trans hc)
  have prod := prod_normalizedFactors_monic mon
  have data (P : K[X]) (mem : P ∈ normalizedFactors F) :
      P.Monic ∧ Irreducible P ∧ z ≤ P.natDegree := by
    have hi := irreducible_of_normalized_factor P mem
    have hm : P.Monic := by
      have hv := normalize_normalized_factor P mem
      rw [←hv]
      exact monic_normalize hi.ne_zero
    exact ⟨hm,hi,r P mem⟩
  cases eq : (normalizedFactors F).card with
  | zero =>
    rw [Multiset.card_eq_zero.mp eq, Multiset.prod_zero] at prod
    simp [←prod] at hp
  | succ t =>
    cases t with
    | zero =>
      obtain ⟨P,e⟩ := Multiset.card_eq_one.mp eq
      obtain ⟨_,pi,pz⟩ := data P (by rw [e]; simp)
      rw [e,Multiset.prod_singleton] at prod
      exact Or.inl (prod ▸ ⟨pi,pz⟩)
    | succ t =>
      have zt : t = 0 := by omega
      subst t
      obtain ⟨P,Q,e⟩ := Multiset.card_eq_two.mp eq
      obtain ⟨pm,pi,pz⟩ := data P (by rw [e]; simp)
      obtain ⟨qm,qi,qz⟩ := data Q (by rw [e]; simp)
      exact Or.inr ⟨P,Q,pm,qm,pi,qi,pz,qz,by simpa [e] using prod.symm⟩

theorem rough_prime {F : K[X]} (fm : F.Monic) (fi : Irreducible F)
    {z : ℕ} (hz : z ≤ F.natDegree) : Rough z F := by
  unfold Rough
  rw [normalizedFactors_irreducible fi, fm.normalize_eq_self]
  simpa using hz

theorem rough_prime_mul {P Q : K[X]} (pm : P.Monic) (qm : Q.Monic)
    (pi : Irreducible P) (qi : Irreducible Q)
    {z : ℕ} (hp : z ≤ P.natDegree) (hq : z ≤ Q.natDegree) : Rough z (P*Q) := by
  unfold Rough
  rw [normalizedFactors_mul pi.ne_zero qi.ne_zero,normalizedFactors_irreducible pi,
    normalizedFactors_irreducible qi,pm.normalize_eq_self,qm.normalize_eq_self]
  intro R hR
  simp only [Multiset.mem_add,Multiset.mem_singleton] at hR
  rcases hR with rfl|rfl
  · exact hp
  · exact hq

variable [Fintype K]

inductive Population
  | rough | moebius | liouville
  deriving DecidableEq

def signWeight (s : Population) (F : K[X]) : ℂ :=
  match s with
  | .rough => 1
  | .moebius => (muK F : ℂ)
  | .liouville => (lambdaK F : ℂ)

def primeSign : Population → ℂ
  | .rough => 1
  | _ => -1

def diagSign : Population → ℂ
  | .moebius => -1
  | _ => 1

omit [Fintype K] in
private theorem signWeight_prime (s : Population) {P : K[X]} (pi : Irreducible P) :
    signWeight s P = primeSign s := by
  cases s
  · rfl
  · simp [signWeight, primeSign, muK_irreducible pi]
  · simp [signWeight, primeSign, lambdaK, pi.ne_zero, normalizedFactors_irreducible pi]

def primesUpTo (n : ℕ) : Finset K[X] :=
  (range (n+1)).biUnion (monicIrredFinsetK K)

theorem mem_primesUpTo {n : ℕ} {P : K[X]} :
    P ∈ primesUpTo n ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ n := by
  unfold primesUpTo
  rw [mem_biUnion]
  constructor
  · rintro ⟨j,hj,pj⟩
    obtain ⟨mp,ip,dp⟩ := mem_monicIrredFinsetK_iff.mp pj
    exact ⟨mp,ip,dp ▸ Nat.le_of_lt_succ (mem_range.mp hj)⟩
  · rintro ⟨mp,ip,dp⟩
    exact ⟨P.natDegree,mem_range.mpr (Nat.lt_succ_of_le dp),mem_monicIrredFinsetK_iff.mpr ⟨mp,ip,rfl⟩⟩

def primePairs (n z : ℕ) : Finset (K[X] × K[X]) :=
  ((primesUpTo n : Finset K[X]) ×ˢ primesUpTo n).filter (fun b =>
    z ≤ b.1.natDegree ∧ z ≤ b.2.natDegree ∧ b.1.natDegree+b.2.natDegree=n)

attribute [local instance] fintypeMonicDegK

def monics (n : ℕ) : Finset K[X] :=
  (univ : Finset (MonicDegK K n)).image Subtype.val

private theorem mem_monics {n : ℕ} {F : K[X]} : F∈monics n ↔ F.Monic ∧ F.natDegree=n := by
  simp [monics, MonicDegK]

def roughMonics (n z : ℕ) : Finset K[X] :=
  (monics n).filter (Rough z)

private theorem primePairs_data {n z : ℕ} {b : K[X] × K[X]} (hb : b∈primePairs n z) :
    b.1.Monic ∧ Irreducible b.1 ∧ b.2.Monic ∧ Irreducible b.2 :=
  let h := mem_product.mp (mem_filter.mp hb).1
  ⟨(mem_primesUpTo.mp h.1).1,(mem_primesUpTo.mp h.1).2.1,
    (mem_primesUpTo.mp h.2).1,(mem_primesUpTo.mp h.2).2.1⟩

private theorem primePairs_swap {n z : ℕ} {b : K[X] × K[X]} (hb : b∈primePairs n z) :
    b.swap∈primePairs n z := by
  obtain ⟨k,l,h⟩ := (mem_filter.mp hb).2
  obtain ⟨i,j⟩ := mem_product.mp (mem_filter.mp hb).1
  exact mem_filter.mpr ⟨mem_product.mpr ⟨j,i⟩,l,k,(Nat.add_comm _ _).trans h⟩

/-- Equality of the real rough population with prime and unordered
semiprime layers. This is a set equality, not an abstract tuple model. -/
theorem rough_population {n z : ℕ} (hn : 0<n) (nz : z≤n) (cap : n<3*z) :
    roughMonics (K:=K) n z =
      monicIrredFinsetK K n ∪ (primePairs (K:=K) n z).image (fun b => b.1*b.2) := by
  ext F
  constructor
  · intro hf
    obtain ⟨hf,fr⟩ := mem_filter.mp hf
    obtain ⟨fm,fd⟩ := mem_monics.mp hf
    rcases prime_or_two fm (fd.symm ▸ hn) (fd.symm ▸ cap) fr with ⟨fi,_⟩ | ⟨P,Q,pm,qm,pi,qi,pz,qz,e⟩
    · exact mem_union.mpr (Or.inl (mem_monicIrredFinsetK_iff.mpr ⟨fm,fi,fd⟩))
    · have eq : P.natDegree+Q.natDegree=n := by rw [e,pm.natDegree_mul qm] at fd; exact fd
      have hp : P∈primesUpTo n := mem_primesUpTo.mpr ⟨pm,pi,by omega⟩
      have hq : Q∈primesUpTo n := mem_primesUpTo.mpr ⟨qm,qi,by omega⟩
      exact mem_union.mpr (Or.inr (mem_image.mpr
        ⟨(P,Q),mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,pz,qz,eq⟩,e.symm⟩))
  · intro hf
    rcases mem_union.mp hf with hf|hf
    · obtain ⟨fm,fi,fd⟩ := mem_monicIrredFinsetK_iff.mp hf
      exact mem_filter.mpr ⟨mem_monics.mpr ⟨fm,fd⟩,rough_prime fm fi (fd.symm ▸ nz)⟩
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
      obtain ⟨pm,pi,qm,qi⟩ := primePairs_data hb
      obtain ⟨pz,qz,eq⟩ := (mem_filter.mp hb).2
      exact mem_filter.mpr ⟨mem_monics.mpr ⟨pm.mul qm,(pm.natDegree_mul qm).trans eq⟩,
        rough_prime_mul pm qm pi qi pz qz⟩

private theorem prime_disjoint_pairs {n z : ℕ} :
    Disjoint (monicIrredFinsetK K n)
      ((primePairs (K:=K) n z).image (fun b=>b.1*b.2)) := by
  rw [disjoint_left]
  intro F hF h
  obtain ⟨b,hb,rfl⟩ := mem_image.mp h
  obtain ⟨_,pi,_,qi⟩ := primePairs_data hb
  rcases ((mem_monicIrredFinsetK_iff.mp hF).2.1.isUnit_or_isUnit rfl) with h|h
  · exact pi.not_isUnit h
  · exact qi.not_isUnit h

/-- Exact identity for the actual three rough populations, after any
weight (in particular a fixed Hayes class indicator or character). -/
theorem weighted_rough_identity {n z : ℕ} (hn : 0<n) (nz : z≤n) (cap : n<3*z)
    (s : Population) (w : K[X] → ℂ) :
    let S := primePairs (K:=K) n z
    let π := fun b : K[X] × K[X] => b.1*b.2
    let D := (S.filter (fun b => b.1=b.2)).image π
    2*(∑ F∈roughMonics n z,signWeight s F*w F) =
      2*primeSign s*(∑ P∈monicIrredFinsetK K n,w P) +
        (∑ b∈S,w (π b)) + diagSign s*(∑ F∈D,w F) := by
  dsimp only
  let S := primePairs (K:=K) n z
  let π := fun b : K[X] × K[X] => b.1*b.2
  let T := S.image π
  let D := (S.filter (fun b=>b.1=b.2)).image π
  change 2*(∑ F∈roughMonics n z,signWeight s F*w F) =
    2*primeSign s*(∑ P∈monicIrredFinsetK K n,w P) +
      (∑ b∈S,w (π b)) + diagSign s*(∑ F∈D,w F)
  have hpop := rough_population (K:=K) hn nz cap
  rw [hpop,sum_union (prime_disjoint_pairs (K:=K))]
  have primepart :
      (∑ F∈monicIrredFinsetK K n,signWeight s F*w F) =
        primeSign s*(∑ P∈monicIrredFinsetK K n,w P) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro P hP
    rw [signWeight_prime s (mem_monicIrredFinsetK_iff.mp hP).2.1]
  rw [primepart]
  have memD {b : K[X] × K[X]} (hb : b∈S) : π b∈D ↔ b.1=b.2 := by
    constructor
    · rintro h
      obtain ⟨c,hc,e⟩ := mem_image.mp h
      obtain ⟨hc,cd⟩ := mem_filter.mp hc
      obtain ⟨c1,ci,c2,_⟩ := primePairs_data hc
      obtain ⟨b1,bi,b2,bj⟩ := primePairs_data hb
      rcases two_products_unique c1 c2 b1 b2 ci bi bj e with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · simpa [h₁,h₂] using cd
      · simpa [h₁,h₂,eq_comm] using cd
    · intro e
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,e⟩,rfl⟩
  have pairSign (F : K[X]) (hF : F∈T) :
      signWeight s F = (if s=.moebius ∧ F∈D then 0 else 1) := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hF
    obtain ⟨bm,bi,cm,ci⟩ := primePairs_data hb
    have sg := two_prime_signs bm cm bi ci
    cases s
    · simp [signWeight]
    · simp only [signWeight,π,sg.1,true_and]
      have e : b.1*b.2∈D ↔ b.1=b.2 := memD hb
      by_cases eq : b.1=b.2
      · rw [ite_eq_left eq,ite_eq_left (e.mpr eq)]
        norm_num
      · rw [ite_eq_right eq,ite_eq_right (fun h=>eq (e.mp h))]
        norm_num
    · simp [signWeight,π,sg.2]
  have raw := ordered_pairs_correction S (fun _ h => primePairs_data h)
    (fun _ h => primePairs_swap h) w
  dsimp only at raw
  change (∑ b∈S,w (π b)) = 2*(∑ F∈T,w F)-(∑ F∈D,w F) at raw
  have Tsub : D⊆T := image_subset_image (filter_subset ..)
  have sumD : (∑ F∈T,if F∈D then w F else 0) = ∑ F∈D,w F := by
    rw [←sum_filter]
    congr 1
    ext F
    simp only [mem_filter]
    exact ⟨And.right,fun h=>⟨Tsub h,h⟩⟩
  change 2*(primeSign s*(∑ P∈monicIrredFinsetK K n,w P)+
      ∑ F∈T,signWeight s F*w F)=_
  have weighted : (∑ F∈T,signWeight s F*w F) = (∑ F∈T,w F) -
      if s=.moebius then (∑ F∈D,w F) else 0 := by
    by_cases sm : s=.moebius
    · rw [ite_eq_left sm,←sumD,←sum_sub_distrib]
      apply sum_congr rfl
      intro F hF
      rw [pairSign F hF]
      by_cases hm : F∈D <;> simp [sm,hm]
    · rw [ite_eq_right sm,sub_zero]
      apply sum_congr rfl
      intro F hF
      rw [pairSign F hF]
      simp [sm]
  rw [weighted,raw]
  cases s <;> simp [diagSign] <;> ring

/-- Actual pair sum, separated over the first prime degree. -/
theorem pair_degree_convolution (n z : ℕ) (w : K[X] → ℂ)
    (mulW : ∀ P Q : K[X], P.Monic → Q.Monic → w (P*Q)=w P*w Q) :
    (∑ b∈primePairs n z,w (b.1*b.2)) =
      ∑ d∈(range (n+1)).filter (fun d => z≤d ∧ z≤n-d),
        degreePrime w d * degreePrime w (n-d) := by
  let S := primePairs (K:=K) n z
  let D := (range (n+1)).filter (fun d => z≤d ∧ z≤n-d)
  let deg := fun b : K[X] × K[X] => b.1.natDegree
  have hd (b : K[X] × K[X]) (h : b∈S) : deg b∈D := by
    obtain ⟨pz,qz,e⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [deg];omega),
      pz,by dsimp [deg];omega⟩
  change (∑ b∈S,w (b.1*b.2)) = ∑ d∈D,degreePrime w d * degreePrime w (n-d)
  rw [←sum_fiberwise_of_maps_to (s:=S) (t:=D) (g:=deg) hd]
  apply sum_congr rfl
  intro d hD
  obtain ⟨dlt,z₁,z₂⟩ := mem_filter.mp hD
  have dlt' := mem_range.mp dlt
  have hf : S.filter (fun b => deg b=d) =
      (monicIrredFinsetK K d) ×ˢ (monicIrredFinsetK K (n-d)) := by
    ext b
    constructor
    · intro h
      obtain ⟨hs,d₁⟩ := mem_filter.mp h
      obtain ⟨pm,pi,qm,qi⟩ := primePairs_data hs
      have sum := ((mem_filter.mp hs).2).2.2
      change b.1.natDegree=d at d₁
      exact mem_product.mpr ⟨mem_monicIrredFinsetK_iff.mpr ⟨pm,pi,d₁⟩,
        mem_monicIrredFinsetK_iff.mpr ⟨qm,qi,by omega⟩⟩
    · intro h
      obtain ⟨h₁,h₂⟩ := mem_product.mp h
      obtain ⟨pm,pi,dp⟩ := mem_monicIrredFinsetK_iff.mp h₁
      obtain ⟨qm,qi,dq⟩ := mem_monicIrredFinsetK_iff.mp h₂
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_primesUpTo.mpr ⟨pm,pi,by omega⟩,mem_primesUpTo.mpr ⟨qm,qi,by omega⟩⟩,
        by rw [dp,dq]; exact ⟨z₁,z₂,by omega⟩⟩,dp⟩
  rw [hf,degreePrime,degreePrime,sum_mul,sum_product]
  apply sum_congr rfl
  intro P hP
  rw [mul_sum]
  apply sum_congr rfl
  intro Q hQ
  exact mulW P Q (mem_monicIrredFinsetK_iff.mp hP).1
    (mem_monicIrredFinsetK_iff.mp hQ).1

private theorem diag_card_le (n z : ℕ) :
    (((primePairs (K:=K) n z).filter (fun b=> b.1=b.2)).image
      (fun b=>b.1*b.2)).card ≤ (qK K)^(n/2) := by
  let S := (primePairs (K:=K) n z).filter (fun b=>b.1=b.2)
  have hsub : S.image (fun b=>b.1*b.2) ⊆ (monics (K:=K) (n/2)).image (fun P=>P*P) := by
    intro F hF
    obtain ⟨b,hb,eq⟩ := mem_image.mp hF
    obtain ⟨bs,pq⟩ := mem_filter.mp hb
    obtain ⟨pm,_,_,_⟩ := primePairs_data bs
    have sum := ((mem_filter.mp bs).2).2.2
    change b.1.natDegree+b.2.natDegree=n at sum
    have pd := congrArg natDegree pq
    exact mem_image.mpr ⟨b.1,mem_monics.mpr ⟨pm,by omega⟩,by simpa [pq] using eq⟩
  have card : (monics (K:=K) (n/2)).card ≤ (qK K)^(n/2) := by
    unfold monics
    exact card_image_le.trans (by simp [card_monicDegK])
  exact (card_le_card hsub).trans (card_image_le.trans card)

omit [Fintype K] in
theorem valueOnMonics_mul (v : Part53RayEuler.MonicWeight K)
    (P Q : K[X]) (pm : P.Monic) (qm : Q.Monic) :
    Part53RayPrime.valueOnMonics v (P*Q) =
      Part53RayPrime.valueOnMonics v P * Part53RayPrime.valueOnMonics v Q := by
  simpa only [Part53RayPrime.valueOnMonics,dite_eq_left pm,dite_eq_left qm,
    dite_eq_left (pm.mul qm)] using v.mul pm qm

/-- Relative prime-row bounds control the actual rough signed population,
with the diagonal bounded independently. The characters' prime-row budget
is supplied separately by fixed_nonprincipal_prime_bound. -/
theorem actual_rough_bound {n z : ℕ} (hz : 0<z) (nz : z≤n) (cap : n<3*z)
    (s : Population) (w : K[X]→ℂ)
    (mulW : ∀ P Q : K[X], P.Monic → Q.Monic → w (P*Q)=w P*w Q)
    (unit : ∀ P : K[X], P.Monic → ‖w P‖≤1)
    {δ q : ℝ} (hδ : 0≤δ) (hq : 0≤q)
    (row : ∀ d, z≤d → d≤n → ‖degreePrime w d‖ ≤ δ*q^d/(d:ℝ)) :
    ‖2*(∑ F∈roughMonics n z,signWeight s F*w F)‖ ≤
      2*(δ*q^n/(n:ℝ)) + (n+1:ℝ)*(δ/(z:ℝ))^2*q^n + (qK K:ℝ)^(n/2) := by
  rw [weighted_rough_identity (hz.trans_le nz) nz cap s w]
  dsimp only
  let S := primePairs (K:=K) n z
  let π := fun b : K[X] × K[X] => b.1*b.2
  let D := (S.filter (fun b=>b.1=b.2)).image π
  have prime : ‖2*primeSign s*(∑ P∈monicIrredFinsetK K n,w P)‖ ≤
      2*(δ*q^n/(n:ℝ)) := by
    rw [norm_mul,norm_mul]
    have one : ‖primeSign s‖=1 := by cases s <;> simp [primeSign]
    rw [one,mul_one, show ‖(2:ℂ)‖=2 by norm_num]
    exact mul_le_mul_of_nonneg_left (row n nz le_rfl) (by norm_num)
  have pair : ‖∑ b∈S,w (π b)‖ ≤ (n+1:ℝ)*(δ/(z:ℝ))^2*q^n := by
    rw [pair_degree_convolution n z w mulW]
    let J := (range (n+1)).filter (fun d=>z≤d ∧ z≤n-d)
    have jrow (d : ℕ) (h : d∈J) :
        ‖degreePrime w d * degreePrime w (n-d)‖ ≤ (δ/(z:ℝ))^2*q^n := by
      obtain ⟨dlt,zd,znd⟩ := mem_filter.mp h
      have dn : d≤n := Nat.le_of_lt_succ (mem_range.mp dlt)
      have cz : (0:ℝ)<z := by exact_mod_cast hz
      have bound (j : ℕ) (zj : z≤j) (jn : j≤n) :
          ‖degreePrime w j‖ ≤ (δ/(z:ℝ))*q^j := by
        rw [div_mul_eq_mul_div]
        exact (row j zj jn).trans
          (div_le_div_of_nonneg_left (by positivity) cz (by exact_mod_cast zj))
      rw [norm_mul]
      calc
        _ ≤ ((δ/(z:ℝ))*q^d)*((δ/(z:ℝ))*q^(n-d)) :=
          mul_le_mul (bound d zd dn) (bound (n-d) znd (Nat.sub_le ..))
            (norm_nonneg _) (by positivity)
        _ = (δ/(z:ℝ))^2*q^(d+(n-d)) := by rw [pow_add]; ring
        _ = _ := by rw [Nat.add_sub_of_le dn]
    apply (norm_sum_le _ _).trans
    refine (sum_le_sum jrow).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_assoc]
    have jcard : (J.card:ℝ)≤n+1 := by
      exact_mod_cast (card_filter_le _ _).trans (by simp : (range (n+1)).card≤n+1)
    exact mul_le_mul_of_nonneg_right jcard (by positivity)
  have diag : ‖diagSign s*(∑ F∈D,w F)‖ ≤ (qK K:ℝ)^(n/2) := by
    rw [norm_mul,show ‖diagSign s‖=1 by cases s <;> simp [diagSign],one_mul]
    apply (norm_sum_le _ _).trans
    have zD (F : K[X]) (hF : F∈D) : ‖w F‖ ≤ 1 := by
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hF
      obtain ⟨pm,_,qm,_⟩ := primePairs_data (mem_filter.mp hb).1
      exact unit _ (pm.mul qm)
    refine (sum_le_sum zD).trans ?_
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast diag_card_le (K:=K) n z
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add prime pair)) diag)

open Part53RaySeries Part53RayEuler Part53RayPolynomial

/-- Actual nonprincipal rough character estimate for one fixed ray group.
The single decay base is strictly less than one and is independent of n,z.
The same estimate treats rough, Möbius, and Liouville. -/
theorem fixed_rough_nonprincipal [CharP K 2] {M : K[X]} (hm : M.Monic) {k : ℕ}
    (chi : Ray M k→*ℂ) (non : ∃ g,chi g≠1) :
    ∃ b : ℝ, 0≤b ∧ b<1 ∧ ∀ n z : ℕ, 0<z → z≤n → n<3*z →
      ∀ s : Population,
      let q : ℝ := qK K
      let δ : ℝ := (((rayPolynomial M k chi).natDegree:ℝ)+(n:ℝ))*b^z
      ‖2*(∑ F∈roughMonics n z,
          signWeight s F * Part53RayPrime.valueOnMonics (rayWeight M k chi) F)‖ ≤
        2*(δ*q^n/(n:ℝ))+(n+1:ℝ)*(δ/(z:ℝ))^2*q^n+q^(n/2) := by
  obtain ⟨R,R0,Rq,bound⟩ := Part53FixedRayPrime.fixed_nonprincipal_prime_bound hm chi non
  let q : ℝ := qK K
  have q2 : 2≤q := by dsimp [q]; exact_mod_cast two_le_qK (K:=K)
  have q0 : 0<q := by linarith
  have q1 : 1<q := by linarith
  have sq_lt : Real.sqrt q<q := by
    by_contra! h
    have e := mul_self_le_mul_self q0.le h
    have sq := Real.sq_sqrt q0.le
    nlinarith [mul_pos q0 (sub_pos.mpr q1)]
  let T := max R (Real.sqrt q)
  have T0 : 0≤T := R0.trans (le_max_left ..)
  have Tq : T<q := max_lt Rq sq_lt
  let b := T/q
  have b0 : 0≤b := div_nonneg T0 q0.le
  have b1 : b<1 := (div_lt_one q0).2 Tq
  refine ⟨b,b0,b1,fun n z hz nz cap s=>?_⟩
  dsimp only
  let v := rayWeight M k chi
  let w := Part53RayPrime.valueOnMonics v
  let C : ℝ := (rayPolynomial M k chi).natDegree
  let δ := (C+(n:ℝ))*b^z
  change ‖2*(∑ F∈roughMonics n z, signWeight s F*w F)‖ ≤
    2*(δ*q^n/(n:ℝ))+(n+1:ℝ)*(δ/(z:ℝ))^2*q^n+q^(n/2)
  refine actual_rough_bound hz nz cap s w (valueOnMonics_mul v) ?_
    (by positivity) q0.le ?_
  · intro P pm
    change ‖Part53RayPrime.valueOnMonics (rayWeight M k chi) P‖≤1
    unfold Part53RayPrime.valueOnMonics
    rw [dite_eq_left pm]
    exact norm_rayValue_le hm k chi P pm
  · intro d zd dn
    have dp := hz.trans_le zd
    have d0 : (0:ℝ)<d := by exact_mod_cast dp
    have bnd := bound d dp
    rw [norm_mul,Complex.norm_natCast] at bnd
    apply (le_div_iff₀ d0).mpr
    rw [mul_comm]
    have dlo : (d:ℝ)≤n := by exact_mod_cast dn
    have p₁ : R^d≤T^d := pow_le_pow_left₀ R0 (le_max_left ..) _
    have p₂ : (Real.sqrt q)^d≤T^d := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right ..) _
    have c0 : 0≤C := Nat.cast_nonneg _
    calc
      _ ≤ C*R^d+(d:ℝ)*(Real.sqrt q)^d := bnd
      _ ≤ C*T^d+(n:ℝ)*T^d := add_le_add (mul_le_mul_of_nonneg_left p₁ c0)
        (mul_le_mul dlo p₂ (by positivity) (by positivity))
      _ = (C+(n:ℝ))*b^d*q^d := by
        rw [←add_mul, mul_assoc]
        congr 1
        rw [←mul_pow,div_mul_cancel₀ _ q0.ne']
      _ ≤ δ*q^d := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one b0 b1.le zd) (by positivity)

/-- Genuine class indicator for a rough population. -/
def rayClass {M : K[X]} {k : ℕ} (g : Ray M k) (P : K[X]) : ℂ :=
  if hp : P.Monic then if point M k P.natDegree ⟨P,hp,rfl⟩=some g then 1 else 0 else 0

/-- If the cutoff exceeds the finite modulus degree, the principal ray
weight is exactly one throughout the actual rough population. -/
theorem unit_on_rough {M : K[X]} (hm : M.Monic) {n z : ℕ}
    (hn : 0<n) (nz : z≤n) (cap : n<3*z) (small : M.natDegree<z)
    {F : K[X]} (f : F∈roughMonics (K:=K) n z) : IsCoprime F M := by
  have pr {P : K[X]} (pi : Irreducible P) (pz : z≤P.natDegree) : IsCoprime P M :=
    pi.coprime_iff_not_dvd.mpr (fun d=>by
      have hd := natDegree_le_of_dvd d hm.ne_zero
      omega)
  rw [rough_population hn nz cap] at f
  rcases mem_union.mp f with f|f
  · obtain ⟨_,pi,pd⟩ := mem_monicIrredFinsetK_iff.mp f
    exact pr pi (pd.symm ▸ nz)
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp f
    obtain ⟨_,pi,_,qi⟩ := primePairs_data hb
    obtain ⟨pz,qz,_⟩ := (mem_filter.mp hb).2
    exact (pr pi pz).mul_left (pr qi qz)

/-- Exact absolute principal term in the actual rough classes after
Ray inversion. The numerator is total rough/μ/λ mass, not a placeholder. -/
theorem exact_rough_class {M : K[X]} (hm : M.Monic) {k n z : ℕ}
    (hn : 0<n) (nz : z≤n) (cap : n<3*z) (small : M.natDegree<z)
    [Fintype (Ray M k)] [Fintype (MulChar (Ray M k) ℂ)]
    (g : Ray M k) (s : Population) :
    (∑ F∈roughMonics (K:=K) n z,signWeight s F*rayClass g F) -
      (∑ F∈roughMonics (K:=K) n z,signWeight s F)/(Fintype.card (Ray M k):ℂ) =
      ∑ chi∈(univ : Finset (MulChar (Ray M k) ℂ)).erase 1,
        (chi g⁻¹/(Fintype.card (Ray M k):ℂ)) *
          (∑ F∈roughMonics (K:=K) n z,signWeight s F *
            Part53RayPrime.valueOnMonics (rayWeight M k chi.toMonoidHom) F) := by
  let phase (y : Ray M k) : ℂ := if y=g then 1 else 0
  have C (chi : MulChar (Ray M k) ℂ) :
      Part53RayInversion.rayCoefficient phase chi=chi g⁻¹/(Fintype.card (Ray M k):ℂ) := by
    unfold Part53RayInversion.rayCoefficient
    simp only [phase,ite_mul,one_mul,zero_mul]
    rw [←sum_filter]
    have e : (univ.filter (fun y : Ray M k=>y=g))={g} := by ext y; simp
    rw [e,sum_singleton]
  have inv (P : K[X]) :
      rayClass g P=∑ chi : MulChar (Ray M k) ℂ,Part53RayInversion.rayCoefficient phase chi *
        Part53RayPrime.valueOnMonics (rayWeight M k chi.toMonoidHom) P := by
    by_cases hp : P.Monic
    · unfold rayClass Part53RayPrime.valueOnMonics
      simp only [dite_eq_left hp,rayWeight,rayValue]
      generalize he : point M k P.natDegree ⟨P,hp,rfl⟩ = pt
      change (if pt=some g then (1:ℂ) else 0) = ∑ chi : MulChar (Ray M k) ℂ,
        Part53RayInversion.rayCoefficient phase chi * pt.elim 0 chi
      cases pt with
      | none => simp
      | some y =>
        simp only [Option.some.injEq,Option.elim_some]
        exact (Part53RayInversion.inversion phase y).symm
    · simp [rayClass,Part53RayPrime.valueOnMonics,hp]
  simp_rw [inv,C,mul_sum]
  rw [sum_comm]
  have reindex (chi : MulChar (Ray M k) ℂ) :
      (∑ P∈roughMonics (K:=K) n z,signWeight s P*(chi g⁻¹/(Fintype.card (Ray M k):ℂ)*
        Part53RayPrime.valueOnMonics (rayWeight M k chi.toMonoidHom) P)) =
      (chi g⁻¹/(Fintype.card (Ray M k):ℂ))*(∑ P∈roughMonics (K:=K) n z,signWeight s P*
        Part53RayPrime.valueOnMonics (rayWeight M k chi.toMonoidHom) P) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro P _
    ring
  simp_rw [reindex,←mul_sum]
  let A (chi : MulChar (Ray M k) ℂ) :=
    (chi g⁻¹/(Fintype.card (Ray M k):ℂ))*(∑ P∈roughMonics (K:=K) n z,signWeight s P*
        Part53RayPrime.valueOnMonics (rayWeight M k chi.toMonoidHom) P)
  change (∑ chi,A chi)-_=∑ chi∈univ.erase 1,A chi
  rw [←sum_erase_add univ A (mem_univ 1)]
  have main : A 1=(∑ F∈roughMonics (K:=K) n z,signWeight s F)/(Fintype.card (Ray M k):ℂ) := by
    have one : ((1 : MulChar (Ray M k) ℂ).toMonoidHom) = 1 := by
      ext x
      exact MulChar.one_apply (Group.isUnit x)
    have hp (F : K[X]) (hF : F∈roughMonics (K:=K) n z) : Part53RayPrime.valueOnMonics
        (rayWeight M k (1 : Ray M k→*ℂ)) F=1 := by
      have mon := (mem_monics.mp (mem_filter.mp hF).1).1
      have cop := unit_on_rough hm hn nz cap small hF
      simp only [Part53RayPrime.valueOnMonics,dite_eq_left mon]
      exact (Part53RayPrincipal.value_one M k mon).trans (ite_eq_left cop)
    have hg : (1:MulChar (Ray M k) ℂ) g⁻¹=1 := MulChar.one_apply (Group.isUnit g⁻¹)
    unfold A
    rw [hg,one]
    simp_rw [mul_comm (1/(Fintype.card (Ray M k):ℂ))]
    congr 1
    · apply sum_congr rfl
      intro F hF
      rw [hp F hF,mul_one]
    · rw [one_div]
  rw [main,add_sub_cancel_right]

/-- Actual fixed-box absolute class error for rough counts, Möbius, and
Liouville when the population has at most two prime factors. Each of the
finitely many nonprincipal characters has its own strict decay base. -/
theorem fixed_rough_class_bound [CharP K 2] {M : K[X]} (hm : M.Monic) {k : ℕ}
    [Fintype (Ray M k)] [Fintype (MulChar (Ray M k) ℂ)] :
    ∃ B : MulChar (Ray M k) ℂ→ℝ,
      (∀ chi, 0≤B chi ∧ B chi<1) ∧
      ∀ n z : ℕ, 0<z → z≤n → n<3*z → M.natDegree<z →
      ∀ (s : Population) (g : Ray M k),
      ‖2*((∑ F∈roughMonics (K:=K) n z,signWeight s F*rayClass g F) -
        (∑ F∈roughMonics (K:=K) n z,signWeight s F)/(Fintype.card (Ray M k):ℂ))‖ ≤
      (∑ chi∈(univ : Finset (MulChar (Ray M k) ℂ)).erase 1,
        let q : ℝ := qK K
        let δ : ℝ := (((rayPolynomial M k chi.toMonoidHom).natDegree:ℝ)+(n:ℝ))*(B chi)^z
        2*(δ*q^n/(n:ℝ))+(n+1:ℝ)*(δ/(z:ℝ))^2*q^n+q^(n/2))/
          (Fintype.card (Ray M k):ℝ) := by
  let I := MulChar (Ray M k) ℂ
  have non (chi : I) (h : chi≠1) : ∃ g,chi.toMonoidHom g≠1 := by
    by_contra! b
    apply h
    apply MulChar.ext
    intro a
    exact (b a).trans (MulChar.one_apply a.isUnit).symm
  let B (chi : I) :=
    if h : chi≠1 then Classical.choose (fixed_rough_nonprincipal hm _ (non chi h)) else 0
  have good (chi : I) (h : chi≠1) :=
    Classical.choose_spec (fixed_rough_nonprincipal hm _ (non chi h))
  refine ⟨B,fun chi=>?_,fun n z hz nz cap small s g=>?_⟩
  · by_cases h : chi≠1
    · simp only [B,dite_eq_left h]
      exact ⟨(good chi h).1,(good chi h).2.1⟩
    · have e : chi=1 := not_ne_iff.mp h
      subst chi
      simp [B]
  · rw [exact_rough_class hm (hz.trans_le nz) nz cap small g s,mul_sum]
    apply (norm_sum_le _ _).trans
    rw [sum_div]
    apply sum_le_sum
    intro chi hc
    have h := (mem_erase.mp hc).1
    have est := (good chi h).2.2 n z hz nz cap s
    let A := ∑ F∈roughMonics (K:=K) n z,signWeight s F *
      Part53RayPrime.valueOnMonics (rayWeight M k chi.toMonoidHom) F
    let D : ℝ := Fintype.card (Ray M k)
    have D0 : 0≤D := Nat.cast_nonneg _
    have nχ (g : Ray M k) : ‖chi g‖=1 := by
      apply Complex.norm_eq_one_of_pow_eq_one (n:=Fintype.card (Ray M k))
      · rw [←map_pow,pow_card_eq_one,map_one]
      · exact Fintype.card_ne_zero
    change ‖2*(chi g⁻¹/(Fintype.card (Ray M k):ℂ)*A)‖ ≤ _
    rw [show 2*(chi g⁻¹/(Fintype.card (Ray M k):ℂ)*A) =
      (2*A)*(chi g⁻¹/(Fintype.card (Ray M k):ℂ)) by ring,
      norm_mul,norm_div,nχ,Complex.norm_natCast,mul_one_div]
    apply div_le_div_of_nonneg_right _ D0
    simpa only [B,dite_eq_left h,A] using est

end
end SuperPolyChar2.Part53FixedRoughBinPrime
#print axioms SuperPolyChar2.Part53FixedRoughBinPrime.prime_or_two

#print axioms SuperPolyChar2.Part53FixedRoughBinPrime.rough_population
#print axioms SuperPolyChar2.Part53FixedRoughBinPrime.weighted_rough_identity
#print axioms SuperPolyChar2.Part53FixedRoughBinPrime.pair_degree_convolution
#print axioms SuperPolyChar2.Part53FixedRoughBinPrime.actual_rough_bound
#print axioms SuperPolyChar2.Part53FixedRoughBinPrime.fixed_rough_nonprincipal
#print axioms SuperPolyChar2.Part53FixedRoughBinPrime.exact_rough_class
#print axioms SuperPolyChar2.Part53FixedRoughBinPrime.fixed_rough_class_bound
