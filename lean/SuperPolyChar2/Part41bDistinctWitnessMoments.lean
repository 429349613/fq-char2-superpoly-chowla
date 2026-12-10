import SuperPolyChar2.Part37fSemiprimeConductors
import Mathlib.Data.Fintype.CardEmbedding

/-! # Equal-degree distinct prime witnesses for moving shifts

Exact first and mixed moments hold for arbitrary shifts. Removing the axes
on which a difference has zero odd coordinate is needed separately when
selecting a prime not shared with another row.
-/

namespace SuperPolyChar2.Part41b

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b1A Char2Chowla.Part27b2A Char2Chowla.Part27b2D
open SuperPolyChar2.Part32a SuperPolyChar2.Part32c SuperPolyChar2.Part32d
open SuperPolyChar2.Part37f SuperPolyChar2.Part39a SuperPolyChar2.Part39b SuperPolyChar2.Part39f
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {k : ℕ}

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (degreeLT F n) := fintypeDegreeLTK F n

/-- Axes used to select a marked prime outside all the fixed row differences. -/
noncomputable def shiftAxes (r : ℕ) (h : Fin k → K[X]) : Finset K[X] :=
  coreAxes r (fun i j => h i + h j)

theorem shiftAxes_card {r : ℕ} {h : Fin k → K[X]} (hh : Function.Injective h) :
    Iq K r - k.choose 2 ≤ (shiftAxes r h).card :=
  card_coreAxes_ge _ (fun _ _ => add_comm ..)
    (fun _ _ hne hz => hne (hh (add_eq_zero_iff_eq_polyK.mp hz)))

theorem shiftAxes_spec {r : ℕ} {h : Fin k → K[X]} {π : K[X]} (hp : π ∈ shiftAxes r h) :
    π ∈ monicIrredFinsetK K r ∧ ∀ i j, i ≠ j → axisD π (h i + h j) ≠ 0 :=
  Finset.mem_filter.mp hp

/-- An ordered list of different degree-`T` monic irreducibles. -/
noncomputable def distinctPrimeTuples (K : Type*) [Field K] [Fintype K] (k T : ℕ) :
    Finset (Fin k → K[X]) := by
  classical
  exact (primeTuples K (fun _ => T)).filter Function.Injective

omit [CharP K 2] in
theorem distinctPrimeTuples_spec {T : ℕ} {p : Fin k → K[X]}
    (hp : p ∈ distinctPrimeTuples K k T) :
    Function.Injective p ∧ ∀ i, (p i).Monic ∧ Irreducible (p i) ∧ (p i).natDegree = T := by
  obtain ⟨hmem,hinj⟩ := Finset.mem_filter.mp hp
  exact ⟨hinj,primeTuple_spec hmem⟩

omit [CharP K 2] in
theorem distinctPrimeTuples_card (k T : ℕ) :
    (distinctPrimeTuples K k T).card = (Iq K T).descFactorial k := by
  classical
  let P := ↥(monicIrredFinsetK K T)
  let e : ↥(distinctPrimeTuples K k T) ≃ (Fin k ↪ P) :=
    { toFun := fun v =>
        ⟨fun i => ⟨v.1 i, (Fintype.mem_piFinset.mp (Finset.mem_filter.mp v.2).1) i⟩,
          fun _ _ eq => (distinctPrimeTuples_spec v.2).1 (congrArg Subtype.val eq)⟩
      invFun := fun f =>
        ⟨fun i => (f i).1, Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr (fun i => (f i).2), fun _ _ eq => f.injective (Subtype.ext eq)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => by ext i; rfl }
  calc _ = Fintype.card (Fin k ↪ P) := (Fintype.card_coe _).symm.trans (Fintype.card_congr e)
       _ = _ := by
         rw [Fintype.card_embedding_eq,Fintype.card_fin]
         exact congrArg (fun m : ℕ => m.descFactorial k) (Fintype.card_coe _)

omit [CharP K 2] in
theorem distinctPrimeTuples_coprime {T : ℕ} {p : Fin k → K[X]}
    (hp : p ∈ distinctPrimeTuples K k T) :
    Pairwise fun i j => IsCoprime (p i) (p j) := by
  intro i j hij
  obtain ⟨hinj,hm⟩ := distinctPrimeTuples_spec hp
  apply (hm i).2.1.coprime_iff_not_dvd.mpr
  intro h
  exact hij (hinj (monic_prime_dvd_prime_eq (hm i).1 (hm j).1
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hm i).2.1)
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hm j).2.1) h))

omit [CharP K 2] in
theorem distinctPrimeTuples_degree {T : ℕ} {p : Fin k → K[X]}
    (hp : p ∈ distinctPrimeTuples K k T) : (∏ i,p i).natDegree = k*T := by
  simpa using primeTuple_degree (Finset.mem_filter.mp hp).1

/-- The odd coefficients of a product of two degree-`r` axes stop before degree `r`. -/
theorem axisDet_natDegree_lt_common_degree {π τ : K[X]} {r : ℕ} (hr : 0<r)
    (hπ : π.natDegree = r) (hτ : τ.natDegree = r) : (axisDet π τ).natDegree < r := by
  have hid : axisDet π τ = split1K (π*τ) := (axisD_eq π τ).symm
  rw [hid]
  by_cases hz : split1K (π*τ) = 0
  · simpa only [hz,Polynomial.natDegree_zero] using hr
  by_contra! hbig
  have hprime := Polynomial.natDegree_mul_le (p := π) (q := τ)
  have hzero : (split1K (π*τ)).coeff (split1K (π*τ)).natDegree = 0 := by
    rw [coeff_split1K,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
  rw [Polynomial.coeff_natDegree] at hzero
  exact (Polynomial.leadingCoeff_ne_zero.mpr hz) hzero

theorem marker_axis_unit {r T : ℕ} (hT : r ≤ T) {π τ : K[X]}
    (hp : π ∈ monicIrredFinsetK K r) (ht : τ ∈ monicIrredFinsetK K r) (hne : π ≠ τ)
    {p : Fin k → K[X]} (hmark : p ∈ distinctPrimeTuples K k T) (i : Fin k) :
    IsCoprime (p i) (axisDet π τ) := by
  obtain ⟨hm,hi,hd⟩ := mem_monicIrredFinsetK_iff.mp hp
  obtain ⟨hm',hi',hd'⟩ := mem_monicIrredFinsetK_iff.mp ht
  have hmi := (distinctPrimeTuples_spec hmark).2 i
  apply hmi.2.1.coprime_iff_not_dvd.mpr
  intro hdiv
  have hle := Polynomial.natDegree_le_of_dvd hdiv (axisDet_ne_zero_of_monic_irred_ne hm hi hm' hi' hne)
  have hr : 0<r := hd ▸ hi.natDegree_pos
  have := axisDet_natDegree_lt_common_degree hr hd hd'
  rw [hmi.2.2] at hle;omega

noncomputable def distinctWitnessMean (K : Type*) [Field K] [Fintype K] (k T : ℕ) : ℝ :=
  ((Iq K T).descFactorial k : ℝ)/(qK K:ℝ)^(k*T)

/-- The inverse density loss is polynomial in the common mark degree. -/
theorem distinctPrimeTuples_density_lb {T : ℕ} (hT : 1 ≤ T) (hk : 2*k ≤ Iq K T) :
    (qK K)^(k*T) ≤ (4*T)^k * (distinctPrimeTuples K k T).card := by
  have hIq : Iq K T ≤ 2*(Iq K T + 1-k) := by omega
  have h := Iq_lower_bound (K:=K) hT
  have hstep : qK K ^ T ≤ (4*T)*(Iq K T+1-k) := by
    calc _ ≤ 2*(T*Iq K T) := h
         _ ≤ 2*(T*(2*(Iq K T+1-k))) := by gcongr
         _ = _ := by ring
  rw [Nat.mul_comm k T, pow_mul,distinctPrimeTuples_card]
  calc _ ≤ ((4*T)*(Iq K T+1-k))^k := Nat.pow_le_pow_left hstep k
       _ = (4*T)^k*(Iq K T+1-k)^k := mul_pow _ _ _
       _ ≤ _ := Nat.mul_le_mul_left ((4*T)^k) (Nat.pow_sub_le_descFactorial (Iq K T) k)

/-- The auxiliary axis averages every tuple, uniformly even for moving shifts. -/
theorem distinctWitness_first_moment {n m r T : ℕ} (h : Fin k → K[X]) {π τ : K[X]}
    (hp : π ∈ monicIrredFinsetK K r) (ht : τ ∈ monicIrredFinsetK K r) (hne : π ≠ τ)
    (hsep : r ≤ T) (hsize : k*T ≤ m) (hbox : r+2*m ≤ n+1) :
    wAvg (fun x : degreeLT K n =>
      witnessCount (distinctPrimeTuples K k T) π h (monicOfDegLT n x).1) = distinctWitnessMean K k T := by
  rw [witnessCount_mean (distinctPrimeTuples K k T) π τ h
    (fun _ htu i => ((distinctPrimeTuples_spec htu).2 i).1) (fun _ => distinctPrimeTuples_coprime)
    (fun _ htu i => marker_axis_unit hsep hp ht hne htu i) (fun _ => distinctPrimeTuples_degree)
    hsize (by rw [(mem_monicIrredFinsetK_iff.mp ht).2.2];exact hbox)]
  rw [distinctPrimeTuples_card];rfl

/-- Marks shared between the two axes are allowed. Within each tuple the
marks are distinct, so its fibre probability is exactly `q^(-k*T)`. -/
theorem distinctWitness_mixed_moment {n m r T : ℕ} (h : Fin k → K[X]) {π τ : K[X]}
    (hp : π ∈ monicIrredFinsetK K r) (ht : τ ∈ monicIrredFinsetK K r) (hne : π ≠ τ)
    (hsep : r ≤ T) (hsize : k*T ≤ m) (hbox : r+2*m ≤ n+1) :
    wAvg (fun x : degreeLT K n =>
      witnessCount (distinctPrimeTuples K k T) π h (monicOfDegLT n x).1 *
      witnessCount (distinctPrimeTuples K k T) τ h (monicOfDegLT n x).1) = (distinctWitnessMean K k T)^2 := by
  rw [witnessCount_mixed_mean (distinctPrimeTuples K k T) π τ h
    (fun _ htu i => ((distinctPrimeTuples_spec htu).2 i).1) (fun _ => distinctPrimeTuples_coprime)
    (fun _ htu i => marker_axis_unit hsep ht hp hne.symm htu i) (fun _ => distinctPrimeTuples_degree)
    hsize (by rw [(mem_monicIrredFinsetK_iff.mp hp).2.2];exact hbox)
    (by rw [(mem_monicIrredFinsetK_iff.mp ht).2.2];exact hbox)]
  rw [distinctPrimeTuples_card];rfl

/-- The same factorization holds for different axis-dependent subfamilies;
one may exclude possible collisions with a distinguished prime before taking moments. -/
theorem distinctWitness_mixed_subfamilies {n m r T : ℕ} (h : Fin k → K[X]) {π τ : K[X]}
    (hp : π ∈ monicIrredFinsetK K r) (ht : τ ∈ monicIrredFinsetK K r) (hne : π ≠ τ)
    (hsep : r ≤ T) (hsize : k*T ≤ m) (hbox : r+2*m ≤ n+1)
    (U V : Finset (Fin k → K[X])) (hU : U ⊆ distinctPrimeTuples K k T)
    (hV : V ⊆ distinctPrimeTuples K k T) :
    wAvg (fun x : degreeLT K n =>
      witnessCount U π h (monicOfDegLT n x).1 * witnessCount V τ h (monicOfDegLT n x).1) =
      ((U.card : ℝ)/(qK K:ℝ)^(k*T)) * ((V.card : ℝ)/(qK K:ℝ)^(k*T)) := by
  classical
  have hpdeg : π.natDegree+2*m ≤ n+1 := (mem_monicIrredFinsetK_iff.mp hp).2.2 ▸ hbox
  have htdeg : τ.natDegree+2*m ≤ n+1 := (mem_monicIrredFinsetK_iff.mp ht).2.2 ▸ hbox
  have hinv (x : degreeLT K n) (w : degreeLT K m) :
      witnessCount U π h (monicOfDegLT n (x+axisShiftEl π hpdeg w)).1 =
      witnessCount U π h (monicOfDegLT n x).1 := by
    rw [monicOfDegLT_add];exact witnessCount_axis_invariant U π h _ _
  rw [witnessCount_weighted_mean V τ π h (fun _ hv i => ((distinctPrimeTuples_spec (hV hv)).2 i).1)
    (fun _ hv => distinctPrimeTuples_coprime (hV hv))
    (fun _ hv i => marker_axis_unit hsep ht hp hne.symm (hV hv) i)
    (fun _ hv => distinctPrimeTuples_degree (hV hv)) hsize hpdeg _ hinv,
    witnessCount_mean U π τ h (fun _ hu i => ((distinctPrimeTuples_spec (hU hu)).2 i).1)
    (fun _ hu => distinctPrimeTuples_coprime (hU hu))
    (fun _ hu i => marker_axis_unit hsep hp ht hne (hU hu) i)
    (fun _ hu => distinctPrimeTuples_degree (hU hu)) hsize htdeg]

end SuperPolyChar2.Part41b

namespace SuperPolyChar2.Part41b

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b1A Char2Chowla.Part27b2A Char2Chowla.Part27b2D
open SuperPolyChar2.Part32a SuperPolyChar2.Part32c SuperPolyChar2.Part32d SuperPolyChar2.Part33a
open SuperPolyChar2.Part39a SuperPolyChar2.Part39b
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {k : ℕ}

noncomputable local instance (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (degreeLT F n) := fintypeDegreeLTK F n

/-- Possible collisions of a distinguished marked row, independent of the input polynomial. -/
noncomputable def sharedMarks (T : ℕ) (π : K[X]) (h : Fin k → K[X]) (i₀ : Fin k) : Finset K[X] :=
  (univ.erase i₀).biUnion fun j => (monicIrredFinsetK K T).filter
    (fun P => P ∣ axisD π (h i₀ + h j))

theorem sharedMarks_card {r T H : ℕ} (hT : 1 ≤ T) {π : K[X]} {h : Fin k → K[X]}
    (hp : π ∈ shiftAxes r h) (hh : ∀ j, (h j).natDegree ≤ H) (i₀ : Fin k) :
    (sharedMarks T π h i₀).card ≤ (k-1)*((r+H)/T) := by
  classical
  obtain ⟨hmem,haxis⟩ := shiftAxes_spec hp
  have hd := (mem_monicIrredFinsetK_iff.mp hmem).2.2
  calc _ ≤ _ := Finset.card_biUnion_le
       _ ≤ ∑ _j ∈ (univ.erase i₀), (r+H)/T := by
         refine Finset.sum_le_sum (fun j hj => ?_)
         have hn := haxis i₀ j (Finset.mem_erase.mp hj).1.symm
         exact (card_irred_dvd_le hn hT).trans (Nat.div_le_div_right
           (axisD_natDegree_le hd.le ((Polynomial.natDegree_add_le _ _).trans (max_le (hh _) (hh _)))))
       _ = _ := by simp [Finset.card_erase_of_mem,Finset.card_univ]

theorem single_mark_mean {r T n m : ℕ} {π τ P : K[X]} (hp : π ∈ monicIrredFinsetK K r)
    (ht : τ ∈ monicIrredFinsetK K r) (hne : π ≠ τ) (hsep : r ≤ T)
    (hmark : P ∈ monicIrredFinsetK K T) (hsize : T ≤ m) (hbox : r+2*m ≤ n+1)
    (z : K[X]) :
    wAvg (fun x : degreeLT K n => if P ∣ axisD π ((monicOfDegLT n x).1 + z) then (1:ℝ) else 0)
      = 1/(qK K:ℝ)^T := by
  classical
  let p : Fin 1 → K[X] := fun _ => P
  have htu : p ∈ distinctPrimeTuples K 1 T :=
    mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun _ => hmark),fun _ _ _ => Subsingleton.elim ..⟩
  have he := witnessCount_mean (n:=n) ({p}:Finset (Fin 1 → K[X])) π τ (fun _ => z)
    (fun w hw j => by have h : w=p := mem_singleton.mp hw;subst w;exact ((distinctPrimeTuples_spec htu).2 j).1)
    (fun w hw => by have h : w=p := mem_singleton.mp hw;subst w;exact distinctPrimeTuples_coprime htu)
    (fun w hw j => by have h : w=p := mem_singleton.mp hw;subst w;exact marker_axis_unit hsep hp ht hne htu j)
    (fun w hw => by have h : w=p := mem_singleton.mp hw;subst w;simpa using distinctPrimeTuples_degree htu)
    hsize (by rw [(mem_monicIrredFinsetK_iff.mp ht).2.2];exact hbox)
  have hsingle (F : K[X]) : witnessCount {p} π (fun _ => z) F =
      (if P ∣ axisD π (F+z) then (1:ℝ) else 0) := by
    unfold witnessCount
    rw [Finset.sum_singleton]
    simp only [p,forall_const]
  simpa only [hsingle,Finset.card_singleton,Nat.cast_one] using he

/-- Discarding inputs where a marked prime of the distinguished row can be
shared costs at most the number of possible primes times `q⁻ᵀ`. -/
theorem shared_mark_count_mean_le {r T H n m : ℕ} {π τ : K[X]} {h : Fin k → K[X]}
    (hp : π ∈ shiftAxes r h) (ht : τ ∈ monicIrredFinsetK K r) (hne : π ≠ τ)
    (hT : 1 ≤ T) (hsep : r ≤ T) (hsize : T ≤ m) (hbox : r+2*m ≤ n+1)
    (hh : ∀ j, (h j).natDegree ≤ H) (i₀ : Fin k) :
    wAvg (fun x : degreeLT K n => ∑ P ∈ sharedMarks T π h i₀,
      if P ∣ axisD π ((monicOfDegLT n x).1 + h i₀) then (1:ℝ) else 0) ≤
      (((k-1)*((r+H)/T) : ℕ) : ℝ)/(qK K:ℝ)^T := by
  classical
  let ps := sharedMarks T π h i₀
  have hmem (P) (hP : P ∈ ps) : P ∈ monicIrredFinsetK K T := by
    obtain ⟨_,_,hm⟩ := Finset.mem_biUnion.mp hP
    exact (Finset.mem_filter.mp hm).1
  have hsum : wAvg (fun x : degreeLT K n => ∑ P ∈ ps,
      if P ∣ axisD π ((monicOfDegLT n x).1 + h i₀) then (1:ℝ) else 0) =
      (ps.card:ℝ)/(qK K:ℝ)^T := by
    rw [wAvg,Finset.sum_comm,Finset.sum_div]
    calc _ = ∑ _P ∈ ps, 1/(qK K:ℝ)^T := Finset.sum_congr rfl (fun P hP =>
           single_mark_mean (shiftAxes_spec hp).1 ht hne hsep (hmem P hP) hsize hbox _)
         _ = _ := by simp [nsmul_eq_mul,div_eq_mul_inv]
  exact hsum.le.trans (div_le_div_of_nonneg_right (by exact_mod_cast sharedMarks_card hT hp hh i₀)
    (pow_nonneg (Nat.cast_nonneg _) _))

/-- The diagonal moment needs only the number of distinct degree-`T`
factors per row, at most the row degree divided by `T`. -/
theorem distinctWitness_abs_le {T d : ℕ} (hT : 1 ≤ T) (π F : K[X]) (h : Fin k → K[X])
    (hn : ∀ i, axisD π (F+h i) ≠ 0) (hd : ∀ i, (axisD π (F+h i)).natDegree ≤ d) :
    |witnessCount (distinctPrimeTuples K k T) π h F| ≤ ((d/T : ℕ):ℝ)^k := by
  classical
  let Z := fun i => axisD π (F+h i)
  let t : Fin k → ℕ := fun _ => T
  have hnneg : 0 ≤ witnessCount (distinctPrimeTuples K k T) π h F := by
    unfold witnessCount; apply Finset.sum_nonneg; intro P _;split_ifs <;> norm_num
  have hle : witnessCount (distinctPrimeTuples K k T) π h F ≤ Part39f.conductorWeight t Z := by
    unfold witnessCount Part39f.conductorWeight
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro P _ _;split_ifs <;> norm_num
  rw [abs_of_nonneg hnneg]
  refine hle.trans ?_
  rw [Part39f.conductorWeight_eq_card,Fintype.card_piFinset]
  exact_mod_cast (show (∏ i, ((monicIrredFinsetK K (t i)).filter (fun P => P ∣ Z i)).card) ≤ (d/T)^k by
    calc _ ≤ ∏ _i : Fin k, d/T := Finset.prod_le_prod (s:=univ) (fun i _ =>
      (card_irred_dvd_le (hn i) hT).trans (Nat.div_le_div_right (hd i)))
         _ = _ := by simp)

/-- Variance transfer on the explicit nondegenerate axis family. The sole
analytic hypothesis is the per-axis signed estimate with the actual witnesses. -/
theorem distinctWitness_transfer {n m d r T : ℕ} {h : Fin k → K[X]} (hshift : Function.Injective h)
    (haxes : k.choose 2 + 2 ≤ Iq K r) (hT : 1 ≤ T) (hmarks : 2*k ≤ Iq K T)
    (hsep : r ≤ T) (hsize : k*T ≤ m) (hbox : r+2*m ≤ n+1)
    (hn : ∀ π ∈ shiftAxes r h, ∀ F : MonicDegK K n, ∀ i, axisD π (F.1+h i) ≠ 0)
    (hd : ∀ π ∈ shiftAxes r h, ∀ F : MonicDegK K n, ∀ i, (axisD π (F.1+h i)).natDegree ≤ d)
    (f : degreeLT K n → ℝ) (hf : ∀ x, |f x| ≤ 1) (E : ℝ)
    (hweighted : ∀ π ∈ shiftAxes r h,
      |wAvg (fun x : degreeLT K n => witnessCount (distinctPrimeTuples K k T) π h
        (monicOfDegLT n x).1 * f x)| ≤ E) :
    |wAvg f| ≤ E/distinctWitnessMean K k T +
      Real.sqrt ((((d/T : ℕ):ℝ)^k)^2 /
        (((shiftAxes r h).card:ℝ) * (distinctWitnessMean K k T)^2)) := by
  classical
  let Ax := ↥(shiftAxes r h)
  have hcard : Fintype.card Ax = (shiftAxes r h).card := Fintype.card_coe _
  have hnum := shiftAxes_card (r:=r) hshift
  let _ : Nontrivial Ax := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let Y := fun (j : Ax) (x : degreeLT K n) => witnessCount (distinctPrimeTuples K k T) j.1 h (monicOfDegLT n x).1
  have hmean (j : Ax) : wAvg (Y j) = distinctWitnessMean K k T := by
    obtain ⟨l,hl⟩ := exists_ne j
    exact distinctWitness_first_moment h (shiftAxes_spec j.2).1 (shiftAxes_spec l.2).1
      (fun heq => hl (Subtype.ext heq.symm)) hsep hsize hbox
  have hmix (i j : Ax) (hne : i ≠ j) : wAvg (fun x => Y i x * Y j x) = (distinctWitnessMean K k T)^2 :=
    distinctWitness_mixed_moment h (shiftAxes_spec i.2).1 (shiftAxes_spec j.2).1
      (fun heq => hne (Subtype.ext heq)) hsep hsize hbox
  have hpos : 0 < distinctWitnessMean K k T := by
    unfold distinctWitnessMean
    apply div_pos _ (pow_pos (qK_cast_pos (K:=K)) _)
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : k ≤ Iq K T)
  have hdiag (j : Ax) : wAvg (fun x => (Y j x)^2) ≤ (((d/T:ℕ):ℝ)^k)^2 := by
    rw [wAvg,div_le_iff₀ (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card (degreeLT K n):ℝ))]
    calc _ ≤ ∑ _ : degreeLT K n, (((d/T:ℕ):ℝ)^k)^2 := Finset.sum_le_sum fun x _ => by
           have hb := distinctWitness_abs_le hT j.1 (monicOfDegLT n x).1 h (hn j.1 j.2 _) (hd j.1 j.2 _)
           simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (Y j x)) hb 2
         _ = _ := by simp [nsmul_eq_mul,mul_comm]
  simpa only [hcard] using abs_mean_le_of_witness_moments Y f hpos hmean hmix hdiag hf
    (fun j => hweighted j.1 j.2)

end SuperPolyChar2.Part41b
