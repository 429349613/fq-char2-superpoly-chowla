import SuperPolyChar2.Part55SwitchArithmetic
import SuperPolyChar2.Part32c2TwoVarSelbergSieve

/-! # Part55: switched one-dimensional polynomial Selberg sieve
This file uses an actual polynomial square weight. Its profile is the finite
Selberg sum, not an asserted value of a real integral.
-/

namespace SuperPolyChar2.Part55SwitchSieveAssembly

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part48b Part36b1a Part46l5 Part47e Part48e Part55SwitchArithmetic
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false

attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

noncomputable def sievePlaces (z : ℕ) (h : K[X]) : Finset K[X] :=
  (smoothPrimesK K z).filter (fun p => p.natDegree < z ∧ ¬ p ∣ h ∧ 1 < residueUnitCount p)

noncomputable def localDensity (p : K[X]) : ℝ := (residueUnitCount p : ℝ)⁻¹

noncomputable def supports (z L : ℕ) (h : K[X]) : Finset (Finset K[X]) :=
  (sievePlaces z h).powerset.filter (fun S => (∑ p ∈ S, p.natDegree) ≤ L)

noncomputable def divisor (S : Finset K[X]) : K[X] := ∏ p ∈ S, p

noncomputable def profile (z L : ℕ) (h : K[X]) : ℝ :=
  ∑ S ∈ supports z L h, (∏ p ∈ S, ((localDensity p)⁻¹-1))⁻¹

private theorem place_facts {z : ℕ} {h p : K[X]} (hp : p ∈ sievePlaces z h) :
    p.Monic ∧ Irreducible p ∧ p.natDegree < z ∧ ¬ p ∣ h ∧ 1 < residueUnitCount p := by
  obtain ⟨f,g⟩ := mem_filter.mp hp
  exact ⟨(mem_smoothPrimesK_iff.mp f).1,(mem_smoothPrimesK_iff.mp f).2.1,g⟩

theorem support_profile_weights (z L : ℕ) (h : K[X]) :
    0 < profile z L h ∧ ∃ lam : Finset K[X] → ℝ, lam ∅ = 1 ∧
      (∑ S ∈ supports z L h, ∑ T ∈ supports z L h,
        lam S * lam T * ∏ p ∈ S ∪ T, localDensity p) = (profile z L h)⁻¹ := by
  exact Part32c.genSelberg_optimal_form (sievePlaces z h) L localDensity (fun p hp => by
    have v : (1:ℝ)<residueUnitCount p := by exact_mod_cast (place_facts hp).2.2.2.2
    exact ⟨inv_pos.mpr (by linarith),inv_lt_one_of_one_lt₀ v⟩)

private theorem product_facts {z : ℕ} {h : K[X]} {S : Finset K[X]}
    (hs : S ⊆ sievePlaces z h) :
    (divisor S).Monic ∧ Squarefree (divisor S) ∧ IsCoprime h (divisor S) ∧
      (divisor S).natDegree = ∑ p ∈ S, p.natDegree := by
  have hm p (hp : p ∈ S) := (place_facts (hs hp)).1
  have hi p (hp : p ∈ S) := (place_facts (hs hp)).2.1.prime
  exact ⟨monic_prod_of_monic S id hm, (Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp u hu hn => ((hi p hp).irreducible.coprime_iff_not_dvd.mpr (fun dv =>
        hn (monic_prime_dvd_prime_eq (hm p hp) (hm u hu) (hi p hp) (hi u hu) dv))).isRelPrime)
      (fun p hp => (hi p hp).irreducible.squarefree)),
    IsCoprime.prod_right (fun p hp => ((hi p hp).coprime_iff_not_dvd.mpr
      (place_facts (hs hp)).2.2.2.1).symm),natDegree_prod_of_monic S id hm⟩

theorem product_density {z : ℕ} {h : K[X]} {S : Finset K[X]}
    (hs : S ⊆ sievePlaces z h) :
    (∏ p ∈ S, localDensity p) = (residueUnitCount (divisor S):ℝ)⁻¹ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty,show divisor (∅ : Finset K[X]) = 1 by simp [divisor],
      residueUnitCount,filter_true_of_mem (fun _ _ => isCoprime_one_right),card_univ,
      card_degreeLTK,natDegree_one,pow_zero,Nat.cast_one,inv_one]
  | @insert p S hp ih =>
    have hs' : S ⊆ sievePlaces z h := fun _ hx => hs (mem_insert_of_mem hx)
    have pp := place_facts (hs (mem_insert_self p S))
    have cp : IsCoprime p (divisor S) := IsCoprime.prod_right (fun u hu => pp.2.1.coprime_iff_not_dvd.mpr (by
      intro du
      exact hp ((monic_prime_dvd_prime_eq pp.1 (place_facts (hs' hu)).1 pp.2.1.prime
        (place_facts (hs' hu)).2.1.prime du) ▸ hu)))
    have eq : divisor (insert p S) = p * divisor S := by simp [divisor,prod_insert hp]
    rw [prod_insert hp, ih hs', eq, residue_unit_mul pp.1
      (product_facts hs').1 cp, Nat.cast_mul, mul_inv]
    rfl

noncomputable def triples (K : Type*) [Field K] [Fintype K] (a b c : ℕ) :
    Finset ((K[X] × K[X]) × K[X]) :=
  (monicIrredFinsetK K a ×ˢ monicIrredFinsetK K b) ×ˢ monicIrredFinsetK K c

noncomputable def tripleProduct (x : (K[X] × K[X]) × K[X]) : K[X] := x.1.1*x.1.2*x.2

noncomputable def siftedCount (a b c z : ℕ) (h : K[X]) : ℕ :=
  ((triples K a b c).filter (fun x => ∀ p ∈ sievePlaces z h, ¬p ∣ tripleProduct x - h)).card

private noncomputable def mass (K : Type*) [Field K] [Fintype K] (a b c : ℕ) : ℝ :=
  (Iq K a:ℝ) * Iq K b * Iq K c

private theorem discrepancy_real (a b c : ℕ) (m h : K[X]) :
    |(switchedCount a b c m h:ℝ)-mass K a b c/(residueUnitCount m:ℝ)| =
      switchedDiscrepancy a b c m h := by
  unfold switchedDiscrepancy mass
  rw [← Real.norm_eq_abs]
  calc _ = ‖((↑(switchedCount a b c m h) - ↑(Iq K a) * ↑(Iq K b) * ↑(Iq K c) / ↑(residueUnitCount m) : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
       _ = _ := by push_cast; rfl

theorem unrestricted_card (a b c : ℕ) :
    ((triples K a b c).card:ℝ) = mass K a b c := by
  unfold triples mass
  simp only [card_product,Nat.cast_mul]
  rfl

/-- An actual square Selberg majorant of the switched sifted sequence. The error
is attached to each product modulus from the two support sets. -/
theorem sieve_bound (a b c z L : ℕ) (h : K[X]) :
    ∃ lam : Finset K[X] → ℝ, lam ∅ = 1 ∧
      (siftedCount a b c z h:ℝ) ≤ mass K a b c / profile z L h +
        ∑ S ∈ supports z L h, ∑ T ∈ supports z L h,
          |lam S * lam T| * switchedDiscrepancy a b c (divisor (S ∪ T)) h := by
  obtain ⟨_,lam,l0,leq⟩ := support_profile_weights z L h
  let U := supports z L h
  have sub {S : Finset K[X]} (hs : S ∈ U) : S ⊆ sievePlaces z h :=
    mem_powerset.mp (mem_filter.mp hs).1
  let u (S : Finset K[X]) (x : (K[X] × K[X]) × K[X]) :=
    if divisor S ∣ tripleProduct x-h then lam S else 0
  have rf (S : Finset K[X]) (hs : S∈U) (F : K[X]) :
      divisor S ∣ F ↔ ∀ p∈S,p∣F :=
    prod_monic_primes_dvd_iff_K (fun p hp => (place_facts (sub hs hp)).1)
      (fun p hp => (place_facts (sub hs hp)).2.1.prime) F
  have both (S T : Finset K[X]) (hs : S∈U) (ht : T∈U) (F : K[X]) :
      divisor (S∪T) ∣ F ↔ divisor S ∣ F ∧ divisor T ∣ F := by
    rw [rf S hs,rf T ht]
    exact (prod_monic_primes_dvd_iff_K
      (fun p hp => (place_facts (union_subset (sub hs) (sub ht) hp)).1)
      (fun p hp => (place_facts (union_subset (sub hs) (sub ht) hp)).2.1.prime) F).trans
      ⟨fun H => ⟨fun p hp => H p (mem_union_left T hp),fun p hp => H p (mem_union_right S hp)⟩,
       fun H p hp => (mem_union.mp hp).elim (H.1 p) (H.2 p)⟩
  have point (x : (K[X] × K[X]) × K[X]) :
      (if ∀ p∈sievePlaces z h, ¬p∣tripleProduct x-h then (1:ℝ) else 0)
        ≤ (∑ S∈U,u S x)^2 := by
    split_ifs with r
    · have E : (∅ : Finset K[X]) ∈ U := by simp [U,supports]
      have H : (∑ S∈U,u S x)=1 := by
        rw [sum_eq_single ∅]
        · simpa [u,divisor] using l0
        · intro S hs hE
          obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hE
          exact ite_eq_right (fun dv => r p (sub hs hp) ((rf S hs _).mp dv p hp))
        · exact fun h => (h E).elim
      simp [H]
    · positivity
  have ex (S T : Finset K[X]) (hs : S ∈ U) (ht : T ∈ U) :
      ∑ x ∈ triples K a b c, u S x*u T x =
        (lam S*lam T)*(switchedCount a b c (divisor (S∪T)) h:ℝ) := by
    have eq x : u S x*u T x = if divisor (S∪T) ∣ tripleProduct x-h then lam S*lam T else 0 := by
      change (if divisor S ∣ tripleProduct x-h then lam S else 0) *
        (if divisor T ∣ tripleProduct x-h then lam T else 0) = _
      rw [both S T hs ht]
      by_cases hS : divisor S ∣ tripleProduct x-h <;>
        by_cases hT : divisor T ∣ tripleProduct x-h <;> simp [hS,hT]
    simp_rw [eq,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  have sumSquare :
      (∑ x∈triples K a b c,(∑ S∈U,u S x)^2) =
        ∑ S∈U,∑ T∈U,lam S*lam T*(switchedCount a b c (divisor (S∪T)) h:ℝ) := by
    simp_rw [sq,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl (fun S hs => ?_)
    rw [sum_comm]
    exact sum_congr rfl (fun T ht => ex S T hs ht)
  have pbound (S T : Finset K[X]) (hs : S∈U) (ht : T∈U) :
      lam S*lam T*(switchedCount a b c (divisor (S∪T)) h:ℝ) ≤
        mass K a b c * (lam S*lam T*∏ p∈S∪T,localDensity p) +
        |lam S*lam T| * switchedDiscrepancy a b c (divisor (S∪T)) h := by
    rw [product_density (union_subset (sub hs) (sub ht)),← discrepancy_real,← abs_mul]
    rw [div_eq_mul_inv]
    let e := lam S*lam T*((switchedCount a b c (divisor (S∪T)) h:ℝ)
         - mass K a b c * (residueUnitCount (divisor (S∪T)):ℝ)⁻¹)
    change _ ≤ _ + |e|
    have ee : lam S * lam T * (switchedCount a b c (divisor (S∪T)) h : ℝ) =
        mass K a b c * (lam S * lam T * (residueUnitCount (divisor (S∪T)):ℝ)⁻¹) + e := by
      dsimp [e]; ring
    rw [ee]
    exact add_le_add_right (le_abs_self e) _
  refine ⟨lam,l0,?_⟩
  calc _ = ∑ x∈triples K a b c, if ∀ p∈sievePlaces z h, ¬p∣tripleProduct x-h then (1:ℝ) else 0 := by
          rw [siftedCount,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
       _ ≤ _ := sum_le_sum (fun x _ => point x)
       _ = _ := sumSquare
       _ ≤ ∑ S∈U,∑ T∈U,
        (mass K a b c * (lam S*lam T*∏ p∈S∪T,localDensity p) +
        |lam S*lam T| * switchedDiscrepancy a b c (divisor (S∪T)) h) :=
          sum_le_sum (fun S hs => sum_le_sum (fun T ht => pbound S T hs ht))
       _ = _ := by
         simp only [sum_add_distrib,←mul_sum]
         rw [leq,div_eq_mul_inv]

/-- The entire divisor expansion lies in squarefree degrees at most twice
the support radius, and all actually used classes are reduced. -/
theorem support_modulus {z L : ℕ} {h : K[X]} {S T : Finset K[X]}
    (hs : S ∈ supports z L h) (ht : T ∈ supports z L h) :
    (divisor (S∪T)).Monic ∧ Squarefree (divisor (S∪T)) ∧
      IsCoprime h (divisor (S∪T)) ∧ (divisor (S∪T)).natDegree ≤ 2*L := by
  obtain ⟨ss,ds⟩ := mem_filter.mp hs
  obtain ⟨st,dt⟩ := mem_filter.mp ht
  have H := product_facts (union_subset (mem_powerset.mp ss) (mem_powerset.mp st))
  refine ⟨H.1,H.2.1,H.2.2.1,?_⟩
  rw [H.2.2.2]
  have I := sum_union_inter (s₁:=S) (s₂:=T) (f:=fun p : K[X] => p.natDegree)
  omega

noncomputable def aggregatedWeight (z L : ℕ) (h m : K[X])
    (lam : Finset K[X] → ℝ) : ℝ :=
  ∑ ST ∈ ((supports z L h) ×ˢ (supports z L h)).filter
      (fun ST => divisor (ST.1 ∪ ST.2) = m), |lam ST.1 * lam ST.2|

/-- After regrouping, the coefficient multiplying each switched-BV error
is a real divisor weight, not an unweighted contribution for every
decomposition of that same modulus. -/
theorem grouped_error (a b c z L R : ℕ) (room : 2*L ≤ R) (h : K[X])
    (lam : Finset K[X] → ℝ) :
    (∑ S ∈ supports z L h, ∑ T ∈ supports z L h,
      |lam S*lam T| *switchedDiscrepancy a b c (divisor (S∪T)) h) =
      ∑ k : Fin (R+1), ∑ m : SquarefreeModuli K k.val,
        aggregatedWeight z L h m.1.1 lam *
          switchedDiscrepancy a b c m.1.1 (if IsCoprime h m.1.1 then h else 1) := by
  classical
  let I := (k : Fin (R+1)) × SquarefreeModuli K k.val
  let U := supports z L h
  let w : Finset K[X] × Finset K[X] → ℝ := fun ST => |lam ST.1*lam ST.2|
  let D : Finset K[X] × Finset K[X] → K[X] := fun ST => divisor (ST.1∪ST.2)
  let val : I → K[X] := fun x => x.2.1.1
  have inj : Function.Injective val := by
    rintro ⟨k,m⟩ ⟨l,t⟩ eq
    have hkl : k = l := Fin.ext (m.1.2.2.symm.trans ((congrArg Polynomial.natDegree eq).trans t.1.2.2))
    subst l
    exact congrArg (Sigma.mk k) (Subtype.ext (Subtype.ext eq))
  have maps : ∀ ST ∈ U ×ˢ U, D ST ∈ (univ : Finset I).image val := by
    intro ST hs
    obtain ⟨h1,h2⟩ := mem_product.mp hs
    obtain ⟨hm,hq,_,hr⟩ := support_modulus h1 h2
    change (D ST).natDegree ≤ 2*L at hr
    exact mem_image.mpr ⟨⟨⟨(D ST).natDegree,by omega⟩,⟨⟨D ST,hm,rfl⟩,hq⟩⟩,mem_univ _,rfl⟩
  have main :
      (∑ ST ∈ U×ˢU,w ST*switchedDiscrepancy a b c (D ST) h) =
        ∑ m ∈ (univ : Finset I).image val, aggregatedWeight z L h m lam *
          switchedDiscrepancy a b c m (if IsCoprime h m then h else 1) := by
    rw [←sum_fiberwise_of_maps_to (g:=D) maps]
    refine sum_congr rfl (fun m _ => ?_)
    unfold aggregatedWeight
    rw [sum_mul]
    refine sum_congr rfl (fun ST hST => ?_)
    obtain ⟨hs,he⟩ := mem_filter.mp hST
    obtain ⟨ha,hb⟩ := mem_product.mp hs
    have H := (support_modulus ha hb).2.2.1
    change D ST = m at he
    change IsCoprime h (D ST) at H
    rw [←he,ite_eq_left H]
  rw [sum_image inj.injOn] at main
  simpa only [I,U,w,D,val, sum_product,Fintype.sum_sigma] using main

/-- A genuine prime shifted product survives the switched sieve. This does
not assert any estimate for how many of the sifted products are prime. -/
theorem prime_survives {z n : ℕ} (hz : z ≤ n) (h : K[X])
    (x : (K[X] × K[X]) × K[X]) (hp : Irreducible (tripleProduct x-h))
    (hn : (tripleProduct x-h).natDegree = n) :
    ∀ p ∈ sievePlaces z h, ¬ p ∣ tripleProduct x-h := by
  intro p hs dv
  obtain ⟨w,hw⟩ := dv
  have wi : IsUnit w := by
    have hp' : Irreducible (p*w) := hw ▸ hp
    rcases hp'.isUnit_or_isUnit rfl with h | h
    · exact ((place_facts hs).2.1.not_isUnit h).elim
    · exact h
  have de := congrArg Polynomial.natDegree hw
  rw [natDegree_mul (place_facts hs).1.ne_zero wi.ne_zero,natDegree_eq_zero_of_isUnit wi,
     add_zero,hn] at de
  have pp := (place_facts hs).2.2.1
  omega

/-- Connects the actual switched Selberg expansion with the already proved
degree-0.49999 BV theorem, with its coefficient loss exposed. Closing
the asymptotic loss requires a weighted moment estimate, not a bound by
the unweighted discrepancy total. -/
theorem sieve_bound_switchBV {R T a b c z z₀ n L : ℕ} (h : K[X])
    (levRoom : 2*L ≤ R) (t2 : 2 ≤ T) (room : 6*T ≤ a) (tcube : T^3 ≤ a)
    (lg : 224 * Real.log (qK K) ≤ T) (degree : a+b+c=n)
    (za : z₀ ≤ a) (zb : z₀ ≤ b) (zc : z₀ ≤ c)
    (tz : 2*T ≤ z₀) (tn : 100000*T ≤ n) (lev : 100000*R ≤ 49999*n) :
    ∃ lam : Finset K[X] → ℝ, lam ∅ = 1 ∧
      ∀ W : ℝ, 0 ≤ W →
        (∀ k : Fin (R+1), ∀ m : SquarefreeModuli K k.val,
          aggregatedWeight z L h m.1.1 lam ≤ W) →
        (siftedCount a b c z h : ℝ) ≤ mass K a b c / profile z L h +
          W*(Real.exp 3*((R:ℝ)+1)^2*
            ((T:ℝ)+((a:ℝ)+1)^4+(a:ℝ)+2+6*(R:ℝ)+3*(R:ℝ)^2+(R:ℝ)^3)*
            (qK K:ℝ)^(n-T)) := by
  obtain ⟨lam,l0,A⟩ := sieve_bound a b c z L h
  rw [grouped_error a b c z L R levRoom h lam] at A
  refine ⟨lam,l0,?_⟩
  intro W W0 B
  apply A.trans
  apply add_le_add_right
  let res (k : Fin (R+1)) (m : SquarefreeModuli K k.val) :=
    if IsCoprime h m.1.1 then h else 1
  have H (k : Fin (R+1)) (m : SquarefreeModuli K k.val) : IsCoprime (res k m) m.1.1 := by
    unfold res
    split_ifs with u
    · exact u
    · exact isCoprime_one_left
  have wt : (∑ k : Fin (R+1), ∑ m : SquarefreeModuli K k.val,
        aggregatedWeight z L h m.1.1 lam * switchedDiscrepancy a b c m.1.1 (res k m)) ≤
      W * (∑ k : Fin (R+1), ∑ m : SquarefreeModuli K k.val, switchedDiscrepancy a b c m.1.1 (res k m)) := by
    simp only [mul_sum]
    exact sum_le_sum (fun k _ => sum_le_sum (fun m _ => mul_le_mul_of_nonneg_right (B k m)
      (norm_nonneg _)))
  exact wt.trans (mul_le_mul_of_nonneg_left
    (switched_bv_49999_bound t2 room tcube lg degree za zb zc tz tn lev res H) W0)

/-- Per-degree prime-count error in the normalized Gauss formula.
This is independent of the switched sieve and of Weil. -/
theorem normalized_prime_error (d : ℕ) (dp : 0 < d) :
    0 ≤ 1 - (d:ℝ)*(Iq K d:ℝ)/(qK K:ℝ)^d ∧
    1 - (d:ℝ)*(Iq K d:ℝ)/(qK K:ℝ)^d ≤
      (qK K:ℝ)^(d/2+1)/(qK K:ℝ)^d := by
  let q : ℝ := qK K
  have p : 0 < q^d := pow_pos (qK_cast_pos (K:=K)) _
  have up : (d:ℝ)*(Iq K d:ℝ) ≤ q^d := by
    dsimp [q]
    exact_mod_cast Iq_upper_bound (K:=K) dp
  have low : q^d ≤ (d:ℝ)*(Iq K d:ℝ)+q^(d/2+1) := by
    dsimp [q]
    exact_mod_cast Part32c.Iq_exact_lower_bound (K:=K) dp
  constructor
  · exact sub_nonneg.mpr ((div_le_one p).mpr up)
  · rw [show (1:ℝ) - (d:ℝ)*(Iq K d:ℝ)/q^d =
        (q^d - (d:ℝ)*(Iq K d:ℝ))/q^d by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) p.le

/-- Exact substitution of the unrestricted prime-tuple density by its
reciprocal-degree main term, with displayed pointwise relative error. -/
theorem normalized_unrestricted_error {a b c n : ℕ} (deg : a+b+c=n)
    (ap : 0<a) (bp : 0<b) (cp : 0<c) :
    0 ≤ 1 - ((a:ℝ)*b*c)*mass K a b c/(qK K:ℝ)^n ∧
    1 - ((a:ℝ)*b*c)*mass K a b c/(qK K:ℝ)^n ≤
      (qK K:ℝ)^(a/2+1)/(qK K:ℝ)^a +
      (qK K:ℝ)^(b/2+1)/(qK K:ℝ)^b +
      (qK K:ℝ)^(c/2+1)/(qK K:ℝ)^c := by
  let p (d : ℕ) := (d:ℝ)*(Iq K d:ℝ)/(qK K:ℝ)^d
  have h0 (d : ℕ) : 0 ≤ p d := by dsimp [p]; positivity
  have h1 (d : ℕ) (dpos : 0<d) : p d ≤ 1 :=
    sub_nonneg.mp (normalized_prime_error (K:=K) d dpos).1
  have eq : ((a:ℝ)*b*c)*mass K a b c/(qK K:ℝ)^n = p a*p b*p c := by
    rw [←deg,pow_add,pow_add]
    unfold mass p
    ring
  rw [eq]
  have ab01 : 0 ≤ p a*p b ∧ p a*p b ≤ 1 :=
    ⟨mul_nonneg (h0 a) (h0 b), by
      calc _ ≤ 1*p b := mul_le_mul_of_nonneg_right (h1 a ap) (h0 b)
           _ ≤ 1 := by simpa only [one_mul] using h1 b bp⟩
  have all1 : p a*p b*p c ≤ 1 := by
    calc _ ≤ 1*p c := mul_le_mul_of_nonneg_right ab01.2 (h0 c)
         _ ≤ 1 := by simpa only [one_mul] using h1 c cp
  refine ⟨sub_nonneg.mpr all1,?_⟩
  calc 1-p a*p b*p c = (1-p a)+p a*(1-p b)+(p a*p b)*(1-p c) := by ring
     _ ≤ (1-p a)+(1-p b)+(1-p c) := by
       have hh1 := mul_le_mul_of_nonneg_right (h1 a ap) (sub_nonneg.mpr (h1 b bp))
       have hh2 := mul_le_mul_of_nonneg_right ab01.2 (sub_nonneg.mpr (h1 c cp))
       simpa only [one_mul] using add_le_add (add_le_add (le_refl (1-p a)) hh1) hh2
     _ ≤ _ := add_le_add (add_le_add (normalized_prime_error (K:=K) a ap).2
       (normalized_prime_error (K:=K) b bp).2) (normalized_prime_error (K:=K) c cp).2

end SuperPolyChar2.Part55SwitchSieveAssembly

#print axioms SuperPolyChar2.Part55SwitchSieveAssembly.support_profile_weights
#print axioms SuperPolyChar2.Part55SwitchSieveAssembly.sieve_bound
#print axioms SuperPolyChar2.Part55SwitchSieveAssembly.grouped_error
#print axioms SuperPolyChar2.Part55SwitchSieveAssembly.sieve_bound_switchBV
#print axioms SuperPolyChar2.Part55SwitchSieveAssembly.normalized_unrestricted_error
