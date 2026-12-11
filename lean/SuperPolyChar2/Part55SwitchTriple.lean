import SuperPolyChar2.Part55SwitchWindow
import SuperPolyChar2.Part55ChenWeighted

/-! # Actual marked switched triples and their degree window -/
namespace SuperPolyChar2.Part55SwitchTriple

open Polynomial Finset UniqueFactorizationMonoid
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A Char2Chowla.Part27b1A
open Part55Chen Part55SwitchSieveAssembly Part55SwitchWeightedBV
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1200

/-- The actual Chen marked triple has a unique band prime, and exactly
two large prime factors counted with multiplicity. -/
theorem tripleStar_factorization {z y : ℕ} {F : K[X]}
    (hm : F.Monic) (hs : tripleStar z y F) :
    ∃ p q r : K[X], p.Monic ∧ Irreducible p ∧ q.Monic ∧ Irreducible q ∧
      r.Monic ∧ Irreducible r ∧ z≤p.natDegree ∧ p.natDegree<y ∧
      y≤q.natDegree ∧ y≤r.natDegree ∧ F=p*q*r := by
  classical
  obtain ⟨rough,cf,cb,nodup⟩ := hs
  obtain ⟨p,hpband⟩ := card_eq_one.mp cb
  have pp : p∈polyBand z y F := by rw [hpband]; simp
  have pp' : p∈normalizedFactors F ∧ z≤p.natDegree ∧ p.natDegree<y := by
    simpa only [polyBand,Multiset.mem_toFinset,Multiset.mem_filter] using pp
  have er : ((normalizedFactors F).erase p).card=2 := by
    rw [Multiset.card_erase_of_mem pp'.1,cf]
    decide
  obtain ⟨q,r,R⟩ := Multiset.card_eq_two.mp er
  have eqf : normalizedFactors F = p ::ₘ ({q,r}:Multiset K[X]) := by
    rw [←R,Multiset.cons_erase pp'.1]
  have qq : q∈normalizedFactors F := by rw [eqf]; simp
  have rr : r∈normalizedFactors F := by rw [eqf]; simp
  have ht (t : K[X]) (ht : t∈({q,r}:Multiset K[X])) : y≤t.natDegree := by
    by_contra bad
    have tf : t∈normalizedFactors F := by rw [eqf]; exact Multiset.mem_cons_of_mem ht
    have band : z≤t.natDegree ∧ t.natDegree<y := ⟨rough t tf,lt_of_not_ge bad⟩
    have tp : t=p := by
      have j : t∈polyBand z y F := by
        change t ∈ ((normalizedFactors F).filter _).toFinset
        exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨tf,band⟩)
      rwa [hpband,mem_singleton] at j
    have nd := nodup
    rw [eqf] at nd
    have fe : (p ::ₘ ({q,r}:Multiset K[X])).filter (fun a : K[X] => z≤a.natDegree ∧ a.natDegree<y) =
        p ::ₘ (({q,r}:Multiset K[X]).filter (fun a : K[X] => z≤a.natDegree ∧ a.natDegree<y)) :=
      Multiset.filter_cons_of_pos _ pp'.2
    rw [fe,Multiset.nodup_cons] at nd
    apply nd.1
    have E : t∈({q,r}:Multiset K[X]).filter (fun a : K[X] => z≤a.natDegree ∧ a.natDegree<y) :=
      Multiset.mem_filter.mpr ⟨ht,band⟩
    rwa [tp] at E
  have pf := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp pp'.1
  have qf := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp qq
  have rf := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp rr
  refine ⟨p,q,r,pf.2.1,pf.1,qf.2.1,qf.1,rf.2.1,rf.1,pp'.2.1,pp'.2.2,
    ht q (by simp),ht r (by simp),?_⟩
  calc F = (normalizedFactors F).prod := (prod_normalizedFactors_monic hm).symm
       _ = p*q*r := by rw [eqf]; simp [mul_assoc]

/-- In the repeated high-factor case, the original rough product is
divisible by a high prime square. The low factor is never repeated. -/
theorem tripleStar_split {z y : ℕ} {F : K[X]} (hm : F.Monic) (hs : tripleStar z y F) :
    (∃ q : K[X], q.Monic ∧ Irreducible q ∧ y≤q.natDegree ∧ q^2∣F) ∨
    (∃ p q r : K[X], p.Monic ∧ Irreducible p ∧ q.Monic ∧ Irreducible q ∧
      r.Monic ∧ Irreducible r ∧ z≤p.natDegree ∧ p.natDegree<y ∧
      y≤q.natDegree ∧ y≤r.natDegree ∧ q≠r ∧ F=p*q*r) := by
  obtain ⟨p,q,r,pm,pi,qm,qi,rm,ri,pz,py,qy,ry,ef⟩ := tripleStar_factorization hm hs
  by_cases e : q=r
  · left
    refine ⟨q,qm,qi,qy,⟨p,?_⟩⟩
    rw [ef,←e]
    ring
  · exact Or.inr ⟨p,q,r,pm,pi,qm,qi,rm,ri,pz,py,qy,ry,e,ef⟩

/-- a is the unique low degree, b and c are the two high degrees. -/
noncomputable def window (n z y : ℕ) : Finset (ℕ × ℕ) :=
  (Ico z y ×ˢ Icc y n).filter (fun ab => ab.1+ab.2+y≤n)

def lastDegree (n : ℕ) (ab : ℕ × ℕ) : ℕ := n-ab.1-ab.2

theorem window_spec {n z y : ℕ} {ab : ℕ × ℕ} (hm : ab∈window n z y) :
    z≤ab.1 ∧ ab.1<y ∧ y≤ab.2 ∧ y≤lastDegree n ab ∧
      ab.1+ab.2+lastDegree n ab=n := by
  obtain ⟨p,q⟩ := mem_filter.mp hm
  obtain ⟨a,b⟩ := mem_product.mp p
  have H := mem_Ico.mp a
  have I := mem_Icc.mp b
  exact ⟨H.1,H.2,I.1,by unfold lastDegree;omega,by unfold lastDegree;omega⟩

theorem window_card (n z y : ℕ) : (window n z y).card ≤ (n+1)^2 := by
  have sb : window n z y ⊆ range (n+1) ×ˢ range (n+1) := by
    intro ab h
    have a := (window_spec h).2.2.2.2
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  apply (card_le_card sb).trans
  simp only [card_product,card_range,pow_two,le_refl]

noncomputable def noHighRepeat (y : ℕ) (F : K[X]) : Prop :=
  ¬ ∃ p : K[X], p.Monic ∧ Irreducible p ∧ y≤p.natDegree ∧ p^2 ∣ F

noncomputable def goodMarked (n z y : ℕ) (h : K[X]) : Finset K[X] :=
  (monicIrredFinsetK K n).filter (fun P =>
    tripleStar z y (P+h) ∧ noHighRepeat y (P+h))

noncomputable def switchedRows (n z y zsw : ℕ) (h : K[X]) :
    Finset ((_ab : ℕ × ℕ) × ((K[X] × K[X]) × K[X])) :=
  (window n z y).sigma (fun ab =>
    (triples K ab.1 ab.2 (lastDegree n ab)).filter
      (fun x => ∀ p ∈ sievePlaces zsw h, ¬ p ∣ tripleProduct x-h))

/-- Every admissible squarefree marked product yields two distinct
ordered switched tuples; the low prime remains first in both. -/
theorem switched_distinct_injection (n z y zsw : ℕ) (h : K[X])
    (hn : h.natDegree<n) (sz : zsw≤n) :
    2*(goodMarked n z y h).card ≤ ∑ ab∈window n z y,
      siftedCount ab.1 ab.2 (lastDegree n ab) zsw h := by
  classical
  let Good := goodMarked n z y h
  have input (P : ↥Good) :
      P.1.Monic ∧ Irreducible P.1 ∧ P.1.natDegree=n ∧ tripleStar z y (P.1+h) ∧
        noHighRepeat y (P.1+h) := by
    obtain ⟨p,hp⟩ := mem_filter.mp P.2
    exact ⟨(mem_monicIrredFinsetK_iff.mp p).1,(mem_monicIrredFinsetK_iff.mp p).2.1,
      (mem_monicIrredFinsetK_iff.mp p).2.2,hp⟩
  have deglt (P : ↥Good) : h.degree<P.1.degree := by
    rw [degree_eq_natDegree (input P).1.ne_zero,(input P).2.2.1]
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast hn)
  have targetDeg (P : ↥Good) : (P.1+h).natDegree=n := by
    rw [natDegree_add_eq_left_of_degree_lt (deglt P),(input P).2.2.1]
  have factors (P : ↥Good) :
      ∃ p q r : K[X], p.Monic ∧ Irreducible p ∧ q.Monic ∧ Irreducible q ∧
        r.Monic ∧ Irreducible r ∧ z≤p.natDegree ∧ p.natDegree<y ∧
        y≤q.natDegree ∧ y≤r.natDegree ∧ q≠r ∧ P.1+h=p*q*r := by
    have mo := (input P).1.add_of_left (deglt P)
    exact (tripleStar_split mo (input P).2.2.2.1).resolve_left (input P).2.2.2.2
  choose p q r pm pi qm qi rm ri pz py qy ry qr mul using factors
  let hi₁ (P : ↥Good) (i : Fin 2) := if i=0 then q P else r P
  let hi₂ (P : ↥Good) (i : Fin 2) := if i=0 then r P else q P
  let trip (P : ↥Good) (i : Fin 2) := ((p P,hi₁ P i),hi₂ P i)
  let key (P : ↥Good) (i : Fin 2) := ((p P).natDegree,(hi₁ P i).natDegree)
  have high (P : ↥Good) (i : Fin 2) :
      (hi₁ P i).Monic ∧ Irreducible (hi₁ P i) ∧ y≤(hi₁ P i).natDegree ∧
      (hi₂ P i).Monic ∧ Irreducible (hi₂ P i) ∧ y≤(hi₂ P i).natDegree := by
    by_cases e : i=0
    · simp only [hi₁,hi₂,e,ite_true]
      exact ⟨qm P,qi P,qy P,rm P,ri P,ry P⟩
    · simp only [hi₁,hi₂,e,ite_false]
      exact ⟨rm P,ri P,ry P,qm P,qi P,qy P⟩
  have pe (P : ↥Good) (i : Fin 2) : tripleProduct (trip P i)=P.1+h := by
    unfold trip tripleProduct
    by_cases e : i=0
    · simp only [hi₁,hi₂,e,ite_true,mul P]
    · simpa only [hi₁,hi₂,e,ite_false,mul_right_comm] using (mul P).symm
  have degrees (P : ↥Good) (i : Fin 2) :
      (p P).natDegree+(hi₁ P i).natDegree+(hi₂ P i).natDegree=n := by
    have D := congrArg Polynomial.natDegree (pe P i)
    change ((p P)*(hi₁ P i)*(hi₂ P i)).natDegree=(P.1+h).natDegree at D
    rw [((pm P).mul (high P i).1).natDegree_mul (high P i).2.2.2.1,
      (pm P).natDegree_mul (high P i).1,targetDeg P] at D
    exact D
  have inRows (P : ↥Good) (i : Fin 2) : (⟨key P i,trip P i⟩ : (_ab : ℕ × ℕ) × ((K[X] × K[X]) × K[X]))∈switchedRows n z y zsw h := by
    have H := high P i
    have D := degrees P i
    have k : key P i∈window n z y := by
      apply mem_filter.mpr
      have bb : (hi₁ P i).natDegree≤n := by omega
      refine ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨pz P,py P⟩,mem_Icc.mpr ⟨H.2.2.1,bb⟩⟩,?_⟩
      dsimp [key]
      omega
    have cEq : lastDegree n (key P i)=(hi₂ P i).natDegree := by dsimp [lastDegree,key]; omega
    refine mem_sigma.mpr ⟨k,mem_filter.mpr ⟨?_,?_⟩⟩
    · exact mem_product.mpr ⟨mem_product.mpr
        ⟨mem_monicIrredFinsetK_iff.mpr ⟨pm P,pi P,rfl⟩,
         mem_monicIrredFinsetK_iff.mpr ⟨H.1,H.2.1,rfl⟩⟩,
       mem_monicIrredFinsetK_iff.mpr ⟨H.2.2.2.1,H.2.2.2.2.1,cEq.symm⟩⟩
    · refine prime_survives sz h (trip P i) ?_ ?_
      · rw [pe P i,add_sub_cancel_right]
        exact (input P).2.1
      · rw [pe P i,add_sub_cancel_right]
        exact (input P).2.2.1
  let lift : ↥Good × Fin 2 → ↥(switchedRows n z y zsw h) := fun x =>
    ⟨⟨key x.1 x.2,trip x.1 x.2⟩,inRows x.1 x.2⟩
  have inj : Function.Injective lift := by
    rintro ⟨P,i⟩ ⟨Q,j⟩ e
    have rows := congrArg (fun v : ↥(switchedRows n z y zsw h) => v.1.2) e
    have pq : P=Q := Subtype.ext (add_right_cancel (by
      rw [←pe P i,←pe Q j]
      rw [show trip P i = trip Q j from rows]))
    subst Q
    have ij : i=j := by
      have ee := congrArg Prod.snd (show trip P i = trip P j from rows)
      by_cases ii : i=0 <;> by_cases jj : j=0
      · exact ii.trans jj.symm
      · have bad : r P = q P := by simpa only [trip,hi₂,ii,jj,ite_true,ite_false] using ee
        exact ((qr P) bad.symm).elim
      · have bad : q P = r P := by simpa only [trip,hi₂,ii,jj,ite_true,ite_false] using ee
        exact ((qr P) bad).elim
      · exact Fin.ext (by
          have iu := i.isLt
          have ju := j.isLt
          have i0 : i.val≠0 := fun e => ii (Fin.ext e)
          have j0 : j.val≠0 := fun e => jj (Fin.ext e)
          omega)
    exact Prod.ext rfl ij
  have E := Fintype.card_le_of_injective lift inj
  change 2*Good.card ≤ _
  have H : (switchedRows n z y zsw h).card =
      ∑ ab∈window n z y,siftedCount ab.1 ab.2 (lastDegree n ab) zsw h := by
    rw [switchedRows,card_sigma]
    rfl
  rw [←H]
  simpa [Fintype.card_prod,mul_comm] using E

noncomputable def repeatRows (n y : ℕ) (h : K[X]) : Finset K[X] :=
  (Icc y (n/2)).biUnion (fun d => (monicIrredFinsetK K d).biUnion (fun P =>
    (monicIrredFinsetK K n).filter (fun Q => P^2∣Q+h)))

private theorem iq_size (K : Type*) [Field K] [Fintype K] (d : ℕ) :
    Iq K d ≤ qK K^d := by
  change (monicIrredFinsetK K d).card ≤ _
  calc _ ≤ ((univ : Finset (MonicDegK K d)).image Subtype.val).card := by
         apply card_le_card
         intro P hP
         obtain ⟨pm,_,pd⟩ := mem_monicIrredFinsetK_iff.mp hP
         exact mem_image.mpr ⟨⟨P,pm,pd⟩,mem_univ _,rfl⟩
       _ = _ := by rw [card_image_of_injective _ Subtype.val_injective,card_univ,card_monicDegK]

/-- Repeated high factors have an exponentially smaller total count,
without assuming that the marked product is squarefree. -/
theorem repeat_rows_bound (n y : ℕ) (h : K[X]) :
    ((repeatRows n y h).card:ℝ) ≤ 2*(qK K:ℝ)^(n-y) := by
  let q : ℝ := qK K
  have q2 : 2≤q := qK_cast_ge_two
  have qp : 0<q := by linarith
  have AP (d : ℕ) (hd : d∈Icc y (n/2)) (P : K[X]) (hp : P∈monicIrredFinsetK K d) :
      ((monicIrredFinsetK K n).filter (fun Q => P^2∣Q+h)).card ≤ qK K^(n-2*d) := by
    obtain ⟨pm,_,pg⟩ := mem_monicIrredFinsetK_iff.mp hp
    let A := (univ : Finset (MonicDegK K n)).filter (fun Q => P^2∣1*Q.1+h)
    have sub : (monicIrredFinsetK K n).filter (fun Q => P^2∣Q+h) ⊆ A.image Subtype.val := by
      intro Q hQ
      obtain ⟨qh,hq⟩ := mem_filter.mp hQ
      obtain ⟨qm,_,qd⟩ := mem_monicIrredFinsetK_iff.mp qh
      exact mem_image.mpr ⟨⟨Q,qm,qd⟩,mem_filter.mpr ⟨mem_univ _,by simpa using hq⟩,rfl⟩
    have deg : (P^2).natDegree=2*d := by rw [pm.natDegree_pow,pg]
    have cc := Part33a.card_monicDegK_ap_dvd (N:=n) (Q:=1) (C:=h) (pm.pow 2)
      isCoprime_one_left (show (P^2).natDegree≤n by
        rw [deg]; have h:= (mem_Icc.mp hd).2; omega)
    have le := card_le_card sub
    rw [card_image_of_injective _ Subtype.val_injective,show A.card=qK K^(n-2*d) by
      rw [deg] at cc; exact cc] at le
    exact le
  have layer (d : ℕ) (hd : d∈Icc y (n/2)) :
      ((monicIrredFinsetK K d).biUnion (fun P =>
        (monicIrredFinsetK K n).filter (fun Q => P^2∣Q+h))).card ≤ qK K^(n-d) := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun p hp=>AP d hd p hp)).trans
    rw [sum_const,nsmul_eq_mul]
    have de : d+(n-2*d)=n-d := by have h := (mem_Icc.mp hd).2; omega
    rw [←de,pow_add]
    exact Nat.mul_le_mul_right _ (iq_size K d)
  have B : ((repeatRows n y h).card:ℝ) ≤ ∑ d∈Icc y (n/2),q^(n-d) := by
    dsimp [q]
    exact_mod_cast (card_biUnion_le.trans (sum_le_sum layer) : (repeatRows n y h).card ≤ _)
  apply B.trans
  have geom0 : 0≤q⁻¹ := by positivity
  have geom1 : q⁻¹<1 := inv_lt_one_of_one_lt₀ (by linarith)
  have G := hasSum_geometric_of_lt_one geom0 geom1
  calc _ = q^(n-y) * ∑ j∈(Icc y (n/2)).image (fun d=>d-y),(q⁻¹)^j := by
        rw [mul_sum,sum_image (show (↑(Icc y (n/2)) : Set ℕ).InjOn (fun d=>d-y) from by
          intro a ha b hb e
          have A := (mem_Icc.mp ha).1
          have B := (mem_Icc.mp hb).1
          change a-y=b-y at e
          omega)]
        refine sum_congr rfl (fun d hd => ?_)
        have de : (n-d)+(d-y)=n-y := by
          obtain ⟨a,b⟩ := mem_Icc.mp hd
          omega
        rw [←de,pow_add,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_pos qp _).ne',mul_one]
       _ ≤ q^(n-y)*(1-q⁻¹)⁻¹ := mul_le_mul_of_nonneg_left
          ((G.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq G.tsum_eq) (by positivity)
       _ ≤ _ := by
          rw [mul_comm]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have rr : q⁻¹≤(2:ℝ)⁻¹ := (inv_le_inv₀ qp (by norm_num)).mpr q2
          have H : (1/2:ℝ)≤1-q⁻¹ := by linarith
          have LL := (inv_le_inv₀ (show 0<1-q⁻¹ by linarith) (show 0<(1/2:ℝ) by norm_num)).mpr H
          norm_num at LL
          exact LL

noncomputable def marked (n z y : ℕ) (h : K[X]) : Finset K[X] :=
  (monicIrredFinsetK K n).filter (fun P => tripleStar z y (P+h))

/-- Multiplicity-correct complete marked count: factor 1/2 for the two
ordered large primes, plus only an exponentially small repeated term. -/
theorem marked_switch_upper (n z y zsw : ℕ) (h : K[X]) (hn : h.natDegree<n) (sz : zsw≤n) :
    ((marked n z y h).card:ℝ) ≤
      (1/2:ℝ)*∑ ab∈window n z y,(siftedCount ab.1 ab.2 (lastDegree n ab) zsw h:ℝ) +
        2*(qK K:ℝ)^(n-y) := by
  have sb : marked n z y h ⊆ goodMarked n z y h ∪ repeatRows n y h := by
    intro P hp
    obtain ⟨pP,pS⟩ := mem_filter.mp hp
    by_cases e : noHighRepeat y (P+h)
    · exact mem_union_left _ (mem_filter.mpr ⟨pP,pS,e⟩)
    · apply mem_union_right _
      obtain ⟨Q,qm,qi,qy,qd⟩ := not_not.mp e
      obtain ⟨pm,_,pn⟩ := mem_monicIrredFinsetK_iff.mp pP
      have lt : h.degree < P.degree := by
        rw [degree_eq_natDegree pm.ne_zero,pn]
        exact degree_le_natDegree.trans_lt (by exact_mod_cast hn)
      have G := pm.add_of_left lt
      have deg : (P+h).natDegree=n := by rw [natDegree_add_eq_left_of_degree_lt lt,pn]
      have le := natDegree_le_of_dvd qd G.ne_zero
      rw [qm.natDegree_pow,deg] at le
      exact mem_biUnion.mpr ⟨Q.natDegree,mem_Icc.mpr ⟨qy,by omega⟩,
        mem_biUnion.mpr ⟨Q,mem_monicIrredFinsetK_iff.mpr ⟨qm,qi,rfl⟩,mem_filter.mpr ⟨pP,qd⟩⟩⟩
  have card := (card_le_card sb).trans (card_union_le _ _)
  have cardr : ((marked n z y h).card:ℝ) ≤ (goodMarked n z y h).card+(repeatRows n y h).card := by
    exact_mod_cast card
  have part := switched_distinct_injection n z y zsw h hn sz
  have cr : (2:ℝ)*(goodMarked n z y h).card ≤
      ∑ ab∈window n z y,(siftedCount ab.1 ab.2 (lastDegree n ab) zsw h:ℝ) := by exact_mod_cast part
  linarith only [cardr,cr,repeat_rows_bound n y h]

noncomputable def windowMass (K : Type*) [Field K] [Fintype K] (n z y : ℕ) : ℝ :=
  ∑ ab∈window n z y,(Iq K ab.1:ℝ)*Iq K ab.2*Iq K (lastDegree n ab)

noncomputable def inverseDegreeMass (n z y : ℕ) : ℝ :=
  ((n:ℝ)/2)*∑ ab∈window n z y, 1/((ab.1:ℝ)*ab.2*lastDegree n ab)

noncomputable def uniformSwitchedError (K : Type*) [Field K] [Fintype K] (n R T : ℕ) : ℝ :=
  Real.sqrt (7*((R:ℝ)+1)^65*(qK K:ℝ)^n *
    (Real.exp 3*((R:ℝ)+1)^2*
     ((T:ℝ)+((n:ℝ)+1)^4+(n:ℝ)+2+6*(R:ℝ)+3*(R:ℝ)^2+(R:ℝ)^3)*
       (qK K:ℝ)^(n-T)))

/-- Real normalization of the ordered degree-window prime mass, using
only the exact finite-field upper bound d Iq(d)≤q^d. -/
theorem window_mass_le (n z y : ℕ) (zp : 0<z) (_yz : z≤y) :
    windowMass K n z y ≤ (qK K:ℝ)^n*
      ∑ ab∈window n z y, 1/((ab.1:ℝ)*ab.2*lastDegree n ab) := by
  rw [windowMass,mul_sum]
  refine sum_le_sum (fun ab hab => ?_)
  obtain ⟨za,_,yb,yc,deg⟩ := window_spec hab
  let q : ℝ := qK K
  have primes (a : ℕ) (ha : 0<a) : (Iq K a:ℝ) ≤ q^a/a := by
    apply (le_div_iff₀ (by exact_mod_cast ha)).mpr
    rw [mul_comm]
    dsimp [q]
    exact_mod_cast Iq_upper_bound (K:=K) ha
  have A : 0<ab.1 := by omega
  have B : 0<ab.2 := by omega
  have C : 0<lastDegree n ab := by omega
  have M1 := mul_le_mul (primes _ A) (primes _ B) (by positivity)
    (div_nonneg (by positivity) (by positivity))
  have M2 := mul_le_mul M1 (primes _ C) (by positivity)
    (mul_nonneg (div_nonneg (by positivity) (by positivity))
      (div_nonneg (by positivity) (by positivity)))
  apply M2.trans_eq
  change _ = q^n*(1/((ab.1:ℝ)*ab.2*lastDegree n ab))
  have qpow : q^n = q^ab.1*q^ab.2*q^(lastDegree n ab) := by rw [←pow_add,←pow_add,deg]
  rw [qpow,div_mul_div_comm,div_mul_div_comm,one_div]
  ring


/-- Marked P3-star counts with the actual switched Selberg profile and
a uniform weighted BV error for the whole degree window. -/
theorem marked_actual_upper {n z y zsw R T L : ℕ} (h : K[X])
    (hn : h.natDegree<n) (sz : zsw≤n) (z0 : 0<z) (yz : z≤y)
    (levRoom : 2*L ≤ R) (t2 : 2≤T) (room : 6*T≤z) (cube : T^3≤z)
    (lg : 224*Real.log (qK K) ≤ T) (tz : 2*T≤z)
    (tn : 100000*T≤n) (lev : 100000*R≤49999*n) :
    ((marked n z y h).card:ℝ) ≤
      ((qK K:ℝ)^n/n)/(profile zsw L h) * inverseDegreeMass n z y +
      ((n:ℝ)+1)^2/2*uniformSwitchedError K n R T +
        2*(qK K:ℝ)^(n-y) := by
  let J := profile zsw L h
  let E := uniformSwitchedError K n R T
  have Jp : 0<J := (support_profile_weights zsw L h).1
  have E0 : 0≤E := Real.sqrt_nonneg _
  have row (ab : ℕ×ℕ) (ha : ab∈window n z y) :
      (siftedCount ab.1 ab.2 (lastDegree n ab) zsw h:ℝ) ≤
      ((Iq K ab.1:ℝ)*Iq K ab.2*Iq K (lastDegree n ab))/J+E := by
    obtain ⟨za,_,yb,yc,deg⟩ := window_spec ha
    have qb := actual_switch_upper (z:=zsw) (a:=ab.1) (b:=ab.2) (c:=lastDegree n ab) h
      levRoom t2 (room.trans za) (cube.trans za) lg deg za (yz.trans yb) (yz.trans yc) tz tn lev
    apply qb.trans
    apply add_le_add_right
    dsimp [E,uniformSwitchedError]
    apply Real.sqrt_le_sqrt
    have ha' : (ab.1:ℝ)≤n := by exact_mod_cast (show ab.1≤n by omega)
    gcongr
  have mm := sum_le_sum (fun ab ha => row ab ha)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_div] at mm
  change (∑ ab∈window n z y,(siftedCount ab.1 ab.2 (lastDegree n ab) zsw h:ℝ)) ≤
    windowMass K n z y/J+((window n z y).card:ℝ)*E at mm
  have upper := marked_switch_upper n z y zsw h hn sz
  have card : ((window n z y).card:ℝ)≤((n:ℝ)+1)^2 := by exact_mod_cast window_card n z y
  have cap := div_le_div_of_nonneg_right (window_mass_le (K:=K) n z y z0 yz) Jp.le
  have HA : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  calc _ ≤ _ := upper
       _ ≤ (1/2:ℝ)*(windowMass K n z y/J+((window n z y).card:ℝ)*E) +
             2*(qK K:ℝ)^(n-y) := by gcongr
       _ ≤ (1/2:ℝ)*(((qK K:ℝ)^n*
            ∑ ab∈window n z y,1/((ab.1:ℝ)*ab.2*lastDegree n ab))/J+((n:ℝ)+1)^2*E) +
             2*(qK K:ℝ)^(n-y) := by
           refine add_le_add_left (mul_le_mul_of_nonneg_left
             (add_le_add cap (mul_le_mul_of_nonneg_right card E0)) (by norm_num)) _
       _ = _ := by
         unfold inverseDegreeMass
         change _ = ((qK K:ℝ)^n/n)/J * _ + ((n:ℝ)+1)^2/2*E + _
         field_simp [HA,Jp.ne']

end SuperPolyChar2.Part55SwitchTriple

#print axioms SuperPolyChar2.Part55SwitchTriple.tripleStar_factorization
#print axioms SuperPolyChar2.Part55SwitchTriple.switched_distinct_injection
#print axioms SuperPolyChar2.Part55SwitchTriple.repeat_rows_bound
#print axioms SuperPolyChar2.Part55SwitchTriple.marked_actual_upper
