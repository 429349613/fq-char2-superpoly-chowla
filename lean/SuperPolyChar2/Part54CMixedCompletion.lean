import SuperPolyChar2.Part33aSelberg1DApModQ
import SuperPolyChar2.Part46l5ResidueCounts

/-! # Complete long side of a polynomial modular hyperbola -/
namespace SuperPolyChar2.Part54CMixedCompletion

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Part33a Part47e
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]

attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

noncomputable def affineUnitCount (N : ℕ) (Q C m : K[X]) : ℕ :=
  (univ.filter fun x : MonicDegK K N => IsCoprime (Q*x.1+C) m).card

noncomputable def rowCount (B : ℕ) (R D m t u : K[X]) : ℕ :=
  (univ.filter fun y : MonicDegK K B => m ∣ u*(R*y.1+D)-t).card

noncomputable def hyperbolaCount (A B : ℕ) (Q C R D m t : K[X]) : ℕ :=
  ∑ x : MonicDegK K A, rowCount B R D m t (Q*x.1+C)

theorem rowCount_eq {B : ℕ} {R D m t u : K[X]} (hm : m.Monic) (hB : m.natDegree≤B)
    (hR : IsCoprime R m) (ht : IsCoprime t m) :
    rowCount B R D m t u = if IsCoprime u m then qK K^(B-m.natDegree) else 0 := by
  unfold rowCount
  by_cases hu : IsCoprime u m
  · rw [ite_eq_left hu]
    simp_rw [show ∀ y : K[X], u*(R*y+D)-t=(u*R)*y+(u*D-t) by intro;ring]
    exact card_monicDegK_ap_dvd hm (hu.mul_left hR) hB
  · rw [ite_eq_right hu]
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro y _ hy
    have eq : AdjoinRoot.mk m (u*(R*y.1+D)) = AdjoinRoot.mk m t :=
      AdjoinRoot.mk_eq_mk.mpr hy
    have ht' := (Part46l5.unit_mk_iff m t).mpr ht
    rw [←eq, map_mul] at ht'
    exact hu ((Part46l5.unit_mk_iff m u).mp (isUnit_of_mul_isUnit_left ht'))

theorem hyperbolaCount_eq {A B : ℕ} {Q C R D m t : K[X]} (hm : m.Monic)
    (hB : m.natDegree≤B) (hR : IsCoprime R m) (ht : IsCoprime t m) :
    hyperbolaCount A B Q C R D m t =
      qK K^(B-m.natDegree) * affineUnitCount A Q C m := by
  unfold hyperbolaCount affineUnitCount
  simp_rw [rowCount_eq hm hB hR ht]
  rw [mul_comm]
  calc
    _ = ∑ _x ∈ (univ.filter fun x : MonicDegK K A => IsCoprime (Q*x.1+C) m),
        qK K^(B-m.natDegree) := by rw [sum_filter]
    _ = _ := by simp

noncomputable def affineDvdCount (N : ℕ) (Q C d : K[X]) : ℕ :=
  (univ.filter fun x : MonicDegK K N => d ∣ Q*x.1+C).card

theorem affineDvd_error {N : ℕ} {Q C d : K[X]} (hd : d.Monic) (hq : IsCoprime Q d) :
    |(affineDvdCount N Q C d : ℝ) - (qK K:ℝ)^N/(qK K:ℝ)^d.natDegree| ≤ 1 := by
  have qp : (0:ℝ)<qK K := by exact_mod_cast Fintype.card_pos (α:=K)
  by_cases H : d.natDegree ≤ N
  · unfold affineDvdCount
    rw [card_monicDegK_ap_dvd hd hq H]
    push_cast
    have eq : (qK K:ℝ)^(N-d.natDegree) = (qK K:ℝ)^N/(qK K:ℝ)^d.natDegree :=
      (eq_div_iff (pow_ne_zero _ qp.ne')).mpr (by rw [←pow_add, Nat.sub_add_cancel H])
    rw [eq, sub_self, abs_zero]
    norm_num
  · have lo := Nat.cast_nonneg (α:=ℝ) (affineDvdCount N Q C d)
    have hi : (affineDvdCount N Q C d : ℝ)≤1 := by
      exact_mod_cast card_monicDegK_ap_dvd_le_one (N:=N) (C:=C) hd hq (by omega)
    have lp : 0≤(qK K:ℝ)^N/(qK K:ℝ)^d.natDegree := by positivity
    have hp : (qK K:ℝ)^N/(qK K:ℝ)^d.natDegree≤1 := by
      apply (div_le_one (pow_pos qp _)).mpr
      exact pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α:=K)) (by omega)
    exact abs_le.mpr ⟨by linarith,by linarith⟩

omit [Fintype K] in
private theorem coprime_indicator (S : Finset K[X])
    (pr : ∀ p∈S, p.Monic ∧ Irreducible p) (F : K[X]) :
    (if IsCoprime F (∏ p∈S, p) then (1:ℝ) else 0) =
      ∑ T ∈ S.powerset, (-1:ℝ)^T.card * (if (∏ p∈T, p) ∣ F then 1 else 0) := by
  let V := S.filter (· ∣ F)
  have eq : (S.powerset.filter fun T => (∏ p∈T,p)∣F) = V.powerset := by
    ext T
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      have sub := mem_powerset.mp h₁
      have dv := (prod_monic_primes_dvd_iff_K (fun p hp=> (pr p (sub hp)).1)
        (fun p hp=> (pr p (sub hp)).2.prime) F).mp h₂
      exact mem_powerset.mpr (fun p hp=>mem_filter.mpr ⟨sub hp,dv p hp⟩)
    · intro h
      have sub := mem_powerset.mp h
      have st : T ⊆ S := sub.trans (filter_subset _ _)
      exact mem_filter.mpr ⟨mem_powerset.mpr st,
        (prod_monic_primes_dvd_iff_K (fun p hp=> (pr p (st hp)).1)
          (fun p hp=> (pr p (st hp)).2.prime) F).mpr (fun p hp=>(mem_filter.mp (sub hp)).2)⟩
  have cop : IsCoprime F (∏ p∈S, p) ↔ V=∅ := by
    rw [filter_eq_empty_iff]
    constructor
    · intro hu p hp
      exact (pr p hp).2.coprime_iff_not_dvd.mp (hu.of_prod_right p hp).symm
    · intro hv
      exact IsCoprime.prod_right fun p hp =>
        ((pr p hp).2.coprime_iff_not_dvd.mpr (hv hp)).symm
  simp_rw [mul_ite, mul_one, mul_zero, ←sum_filter, eq]
  rw [cop]
  have one : (∑ T ∈ V.powerset, (-1:ℝ)^T.card) = ∏ _p∈V, ((1:ℝ)+(-1)) := by
    rw [prod_one_add]
    simp only [prod_const]
  rw [one]
  by_cases he : V=∅
  · simp [he]
  · obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr he
    rw [ite_eq_right he]
    exact (prod_eq_zero hp (by norm_num)).symm

/-- A finite squarefree divisor expansion for the affine short-side units. -/
theorem affineUnit_expansion (N : ℕ) (Q C : K[X]) (S : Finset K[X])
    (pr : ∀ p∈S, p.Monic ∧ Irreducible p) :
    (affineUnitCount N Q C (∏ p∈S,p) : ℝ) =
      ∑ T ∈ S.powerset, (-1:ℝ)^T.card * affineDvdCount N Q C (∏ p∈T,p) := by
  unfold affineUnitCount affineDvdCount
  simp_rw [←sum_boole]
  simp_rw [coprime_indicator S pr, sum_comm (s:=univ), mul_sum]

/-- An affine full residue block contains one representative of each unit. -/
theorem affineUnit_full_eq {Q C m : K[X]} (hm : m.Monic) (hq : IsCoprime Q m) :
    affineUnitCount m.natDegree Q C m = residueUnitCount m := by
  classical
  let _ : Fintype (AdjoinRoot m) := Fintype.ofEquiv (Fin m.natDegree → K)
    (AdjoinRoot.powerBasisAux' hm).equivFun.toEquiv.symm
  let _ : Fintype (AdjoinRoot m)ˣ := Fintype.ofFinite _
  unfold affineUnitCount
  rw [Part46l5.residue_unit_count_eq_card_units hm,Nat.card_eq_fintype_card,←card_univ]
  refine card_bij (fun x hx=>((Part46l5.unit_mk_iff _ _).mpr (mem_filter.mp hx).2).unit)
    (fun _ _=>mem_univ _) ?_ ?_
  · intro x hx y hy hxy
    have eq : AdjoinRoot.mk m (Q*x.1+C) = AdjoinRoot.mk m (Q*y.1+C) := by
      simpa only [IsUnit.unit_spec] using congrArg (fun u : (AdjoinRoot m)ˣ => (u:AdjoinRoot m)) hxy
    let T := univ.filter (fun z : MonicDegK K m.natDegree => m ∣ Q*z.1+(C-(Q*y.1+C)))
    have hT : T.card ≤ 1 := card_monicDegK_ap_dvd_le_one hm hq le_rfl
    apply (card_le_one.mp hT)
    · exact mem_filter.mpr ⟨mem_univ _,by
        rw [show Q*x.1+(C-(Q*y.1+C)) = (Q*x.1+C)-(Q*y.1+C) by ring]
        exact AdjoinRoot.mk_eq_mk.mp eq⟩
    · exact mem_filter.mpr ⟨mem_univ _,by
        rw [show Q*y.1+(C-(Q*y.1+C)) = 0 by ring]
        exact dvd_zero _⟩
  · intro u _
    obtain ⟨a,ha⟩ := AdjoinRoot.mk_surjective (u:AdjoinRoot m)
    let T := univ.filter (fun z : MonicDegK K m.natDegree => m ∣ Q*z.1+(C-a))
    have hT : T.card = 1 := by
      dsimp only [T]
      rw [card_monicDegK_ap_dvd hm hq le_rfl,Nat.sub_self,pow_zero]
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<T.card)
    have eq : AdjoinRoot.mk m (Q*x.1+C) = (u:AdjoinRoot m) := by
      rw [←ha,AdjoinRoot.mk_eq_mk]
      have D := (mem_filter.mp hx).2
      rwa [show Q*x.1+C-a = Q*x.1+(C-a) by ring]
    refine ⟨x,mem_filter.mpr ⟨mem_univ _,(Part46l5.unit_mk_iff _ _).mp (eq ▸ u.isUnit)⟩,?_⟩
    apply Units.ext
    simpa only [IsUnit.unit_spec] using eq

/-- Möbius on the finite squarefree divisor lattice: each divisor
costs at most one count. The main term uses the actual quotient totient. -/
theorem affineUnit_error {N : ℕ} {Q C : K[X]} (S : Finset K[X])
    (pr : ∀ p∈S, p.Monic ∧ Irreducible p)
    (hq : IsCoprime Q (∏ p∈S,p)) :
    let m := ∏ p∈S,p
    |(affineUnitCount N Q C m : ℝ) -
        (qK K:ℝ)^N/(qK K:ℝ)^m.natDegree * (residueUnitCount m:ℝ)| ≤ 2^S.card := by
  intro m
  have hm : m.Monic := monic_prod_of_monic _ _ (fun p hp=>(pr p hp).1)
  have qp : (0:ℝ)<qK K := by exact_mod_cast Fintype.card_pos (α:=K)
  rw [←affineUnit_full_eq hm hq]
  change |(affineUnitCount N Q C (∏ p∈S,p) : ℝ) -
    ((qK K:ℝ)^N/(qK K:ℝ)^m.natDegree) *
      (affineUnitCount m.natDegree Q C (∏ p∈S,p) : ℝ)| ≤ _
  rw [affineUnit_expansion N Q C S pr, affineUnit_expansion m.natDegree Q C S pr,
    mul_sum, ←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _T ∈ S.powerset, (1:ℝ) := by
      apply sum_le_sum
      intro T hT
      let d := ∏ p∈T,p
      have sub := mem_powerset.mp hT
      have ddvd : d∣m := prod_dvd_prod_of_subset _ _ _ sub
      have dcop := hq.of_isCoprime_of_dvd_right ddvd
      have hd : d.Monic := monic_prod_of_monic _ _ (fun p hp=>(pr p (sub hp)).1)
      have dsmall := natDegree_le_of_dvd ddvd hm.ne_zero
      have full : (affineDvdCount m.natDegree Q C d : ℝ) =
          (qK K:ℝ)^(m.natDegree-d.natDegree) := by
        unfold affineDvdCount
        rw [card_monicDegK_ap_dvd hd dcop dsmall,Nat.cast_pow]
      have norm : (qK K:ℝ)^N/(qK K:ℝ)^m.natDegree *
          (qK K:ℝ)^(m.natDegree-d.natDegree) = (qK K:ℝ)^N/(qK K:ℝ)^d.natDegree := by
        rw [←Nat.sub_add_cancel dsmall, pow_add]
        have ne : (qK K:ℝ)^(m.natDegree-d.natDegree) ≠ 0 := pow_ne_zero _ qp.ne'
        field_simp
        rw [Nat.add_sub_cancel]
      change |(-1:ℝ)^T.card * affineDvdCount N Q C d -
        (qK K:ℝ)^N/(qK K:ℝ)^m.natDegree *
          ((-1:ℝ)^T.card * affineDvdCount m.natDegree Q C d)| ≤ 1
      rw [full, show ∀ a b c e : ℝ, a*b-c*(a*e)=a*(b-c*e) by intros; ring,
        norm,abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact affineDvd_error hd dcop
    _ = _ := by simp [card_powerset]

/-- Mixed completion: exact main term and the long-side factor
times the number of squarefree divisors. -/
theorem hyperbola_mixed_error {A B : ℕ} {Q C R D t : K[X]} (S : Finset K[X])
    (pr : ∀ p∈S, p.Monic ∧ Irreducible p) :
    let m := ∏ p∈S,p
    m.natDegree ≤ B → IsCoprime Q m → IsCoprime R m → IsCoprime t m →
    |(hyperbolaCount A B Q C R D m t : ℝ) -
      (qK K:ℝ)^(B-m.natDegree) *
        ((qK K:ℝ)^A/(qK K:ℝ)^m.natDegree * (residueUnitCount m:ℝ))| ≤
      (qK K:ℝ)^(B-m.natDegree) * 2^S.card := by
  intro m hB hQ hR ht
  have hm : m.Monic := monic_prod_of_monic _ _ (fun p hp=>(pr p hp).1)
  rw [hyperbolaCount_eq hm hB hR ht,Nat.cast_mul,Nat.cast_pow,←mul_sub,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (qK K:ℝ)^(B-m.natDegree))]
  exact mul_le_mul_of_nonneg_left (affineUnit_error S pr hQ) (by positivity)

end SuperPolyChar2.Part54CMixedCompletion

#print axioms SuperPolyChar2.Part54CMixedCompletion.hyperbolaCount_eq
#print axioms SuperPolyChar2.Part54CMixedCompletion.affineDvd_error
#print axioms SuperPolyChar2.Part54CMixedCompletion.affineUnit_full_eq
#print axioms SuperPolyChar2.Part54CMixedCompletion.affineUnit_expansion
#print axioms SuperPolyChar2.Part54CMixedCompletion.hyperbola_mixed_error
