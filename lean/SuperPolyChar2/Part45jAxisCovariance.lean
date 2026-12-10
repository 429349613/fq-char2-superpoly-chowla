import SuperPolyChar2.Part45dAxisProjection
import SuperPolyChar2.Part42l2WitnessGram

/-! # Covariance on matched fibres of two axes

The joint sample space consists of all pairs having the same projection
label. Equal-sized fibres make the label uniform, and conditional on its
value the two coordinates are independent. Cauchy–Schwarz is used once
on the product of the external index set and the common label set.
-/

namespace SuperPolyChar2.Part45j

open Finset Part39a
open scoped Classical

variable {A B X Y G : Type*} [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype G]
variable [DecidableEq G]

/-- Average over the actual fibre of a projection. -/
noncomputable def fibreMean (p : X → G) (f : X → ℝ) (g : G) : ℝ :=
  wAvg (fun z : {x // p x = g} => f z.1)

private def jointParam (px : X → G) (py : Y → G) (x : A → X) (y : A → Y)
    (hmatch : ∀ a, px (x a) = py (y a)) (a : A) :
    Σ g : G, {u // px u = g} × {v // py v = g} :=
  ⟨px (x a), ⟨x a,rfl⟩, ⟨y a,(hmatch a).symm⟩⟩

omit [Fintype A] [Fintype X] [Fintype Y] [Fintype G] [DecidableEq G] in
private theorem jointParam_bijective (px : X → G) (py : Y → G) (x : A → X) (y : A → Y)
    (hinj : Function.Injective (fun a => (x a, y a))) (hmatch : ∀ a, px (x a) = py (y a))
    (honto : ∀ u v, px u = py v → ∃ a, x a = u ∧ y a = v) :
    Function.Bijective (jointParam px py x y hmatch) := by
  constructor
  · intro a b he
    exact hinj (congrArg (fun z : Σ g : G, {u // px u = g} × {v // py v = g} =>
      (z.2.1.1,z.2.2.1)) he)
  · rintro ⟨g,⟨u,hu⟩,⟨v,hv⟩⟩
    obtain ⟨a,rfl,rfl⟩ := honto u v (hu.trans hv.symm)
    subst g
    exact ⟨a,rfl⟩

theorem matched_product_mean (px : X → G) (py : Y → G) (x : A → X) (y : A → Y)
    (hinj : Function.Injective (fun a => (x a, y a))) (hmatch : ∀ a, px (x a) = py (y a))
    (honto : ∀ u v, px u = py v → ∃ a, x a = u ∧ y a = v)
    {nx ny : ℕ} (hx : ∀ g, Fintype.card {u // px u = g} = nx)
    (hy : ∀ g, Fintype.card {v // py v = g} = ny) (f : X → ℝ) (h : Y → ℝ) :
    wAvg (fun a => f (x a) * h (y a)) =
      wAvg (fun g => fibreMean px f g * fibreMean py h g) := by
  let e := Equiv.ofBijective _ (jointParam_bijective px py x y hinj hmatch honto)
  have hcard : Fintype.card A = Fintype.card G * (nx*ny) := by
    simpa only [Fintype.card_sigma, Fintype.card_prod, hx, hy, sum_const, card_univ,
      nsmul_eq_mul, Nat.cast_id] using Fintype.card_congr e
  have hs := e.sum_comp (fun z => f z.2.1.1 * h z.2.2.1)
  change (∑ a, f (x a)*h (y a)) = _ at hs
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, ←Finset.mul_sum, ←Finset.sum_mul] at hs
  unfold wAvg fibreMean
  simp only [wAvg, hx, hy, hcard, Nat.cast_mul, hs, div_mul_div_comm, ←Finset.sum_div, div_div]
  ring

private theorem avg_cs (u v : X → ℝ) :
    (wAvg (fun x => u x*v x))^2 ≤ wAvg (fun x => (u x)^2)*wAvg (fun x => (v x)^2) := by
  unfold wAvg
  rw [div_pow,div_mul_div_comm,←sq]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq univ u v) (sq_nonneg _)

/-- Zero-loss, normalized covariance inequality. The weights can depend
arbitrarily on the external index; taking it to be a pair includes the
factorized witnesses used in the two-axis estimate. -/
theorem matched_covariance_sq_le (px : X → G) (py : Y → G) (x : A → X) (y : A → Y)
    (hinj : Function.Injective (fun a => (x a, y a))) (hmatch : ∀ a, px (x a) = py (y a))
    (honto : ∀ u v, px u = py v → ∃ a, x a=u ∧ y a=v)
    {nx ny : ℕ} (hx : ∀ g, Fintype.card {u // px u = g} = nx)
    (hy : ∀ g, Fintype.card {v // py v = g} = ny) (f : B → X → ℝ) (h : B → Y → ℝ) :
    (wAvg (fun b => wAvg (fun a => (f b (x a) - wAvg (f b)) *
      (h b (y a) - wAvg (h b)))))^2 ≤
      wAvg (fun b => wAvg (fun g => (fibreMean px (fun u => f b u - wAvg (f b)) g)^2)) *
      wAvg (fun b => wAvg (fun g => (fibreMean py (fun v => h b v - wAvg (h b)) g)^2)) := by
  let L (b : B) := fibreMean px (fun u => f b u - wAvg (f b))
  let R (b : B) := fibreMean py (fun v => h b v - wAvg (h b))
  have eqn (b : B) := matched_product_mean px py x y hinj hmatch honto hx hy
    (fun u => f b u - wAvg (f b)) (fun v => h b v - wAvg (h b))
  simp_rw [eqn]
  have cs := avg_cs (fun z : B × G => L z.1 z.2) (fun z => R z.1 z.2)
  rwa [Part42l.avg_product (fun b g => L b g * R b g),
    Part42l.avg_product (fun b g => (L b g)^2), Part42l.avg_product (fun b g => (R b g)^2)] at cs

private theorem uniform_fibre_count (p : X → G) {n : ℕ}
    (hc : Fintype.card X = Fintype.card G * n)
    (hr : ∀ x, Fintype.card {u // p u = p x} = n) :
    ∀ g, Fintype.card {u // p u = g} = n := by
  classical
  have le (g : G) : Fintype.card {u // p u = g} ≤ n := by
    by_cases hg : ∃ x, p x=g
    · obtain ⟨x,rfl⟩ := hg; exact (hr x).le
    · have : IsEmpty {u // p u = g} := ⟨fun u => hg ⟨u.1,u.2⟩⟩
      simp
  have eqsum : ∑ g, Fintype.card {u // p u=g} = ∑ _g : G, n := by
    calc
      _ = Fintype.card X := by
        simpa only [Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv p)
      _ = _ := by simpa using hc
  intro g
  by_contra hn
  have lt := lt_of_le_of_ne (le g) hn
  exact (ne_of_lt (Finset.sum_lt_sum (fun i _ => le i) ⟨g,mem_univ _,lt⟩)) eqsum

open Polynomial Char2Chowla.Part27a1 Part45d Part32a
variable {K : Type*} [Field K] [Fintype K]

/-- Represent a projection label by its residue of degree below the
determinant degree and by its free leading digits. -/
noncomputable def axisLabel (D L M : K[X]) (hD : D.Monic) (d k : ℕ) (U : MonicDegK K d) :
    degreeLT K D.natDegree × (Fin k → K) :=
  (⟨(L*U.1) %ₘ D, mem_degreeLT.mpr (by
    rw [←degree_eq_natDegree hD.ne_zero]
    exact degree_modByMonic_lt _ hD)⟩, highDigits (d+D.natDegree+1) k (M*U.1))

omit [Fintype K] in
private theorem axisLabel_eq_iff {D L₁ L₂ M₁ M₂ : K[X]} (hD : D.Monic) {d k : ℕ}
    (U V : MonicDegK K d) :
    axisLabel D L₁ M₁ hD d k U = axisLabel D L₂ M₂ hD d k V ↔
      axisProjection D L₁ M₁ (d+D.natDegree+1) k U.1 =
        axisProjection D L₂ M₂ (d+D.natDegree+1) k V.1 := by
  simp only [axisLabel, axisProjection, Prod.mk.injEq, Subtype.mk.injEq]

attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

/-- Every label occurs equally often, including labels not given in advance
by a representative of the monic layer. -/
theorem axisLabel_uniform {D L M : K[X]} {d r k m : ℕ} (hD : D.Monic)
    (hM : M.Monic) (hL : IsCoprime D L) (dM : M.natDegree = r)
    (hr : r=D.natDegree+k+1) (hd : d+1=m+r) :
    ∀ g, Fintype.card {U : MonicDegK K d // axisLabel D L M hD d k U=g} =
      Fintype.card K ^ m := by
  classical
  apply uniform_fibre_count
  · rw [card_monicDegK, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_degreeLTK]
    change Fintype.card K ^ d = Fintype.card K ^ D.natDegree * Fintype.card K ^ k *
      Fintype.card K ^ m
    rw [← pow_add, ← pow_add]
    congr 1; omega
  · intro V
    let e := Equiv.subtypeEquivRight (fun U => axisLabel_eq_iff (L₁:=L) (L₂:=L)
      (M₁:=M) (M₂:=M) hD (k:=k) U V)
    rw [←Nat.card_eq_fintype_card, Nat.card_congr e]
    exact axisProjection_fibre_card hD hM hL rfl dM hr hd V

/-- External-index average of the variance of the conditional means. -/
noncomputable def projectionEnergy (p : X → G) (f : B → X → ℝ) : ℝ :=
  wAvg (fun b => wAvg (fun g => (fibreMean p (fun u => f b u - wAvg (f b)) g)^2))

variable [CharP K 2]

/-- Evaluation of an odd-degree Frobenius axis on its natural monic layers. -/
noncomputable def monicAxis {A d r : ℕ} {π : K[X]} (hπ : π.Monic) (dπ : π.natDegree=r)
    (hA : A+r=2*d+1) (F : MonicDegK K A) : MonicDegK K d :=
  let hp : (π*F.1).natDegree=2*d+1 := by
    rw [natDegree_mul hπ.ne_zero F.2.1.ne_zero,dπ,F.2.2]; omega
  ⟨axisD π F.1,(axisD_monic_and_deg_of_odd_prod hπ F.2.1 hp).1,
    (axisD_monic_and_deg_of_odd_prod hπ F.2.1 hp).2.1⟩

/-- Injectivity, matched-image characterization and uniform label sizes for the two prime axes. -/
theorem odd_axis_geometry {A d r k m : ℕ} {π τ D s t : K[X]}
    (pπ : Irreducible π) (pτ : Irreducible τ) (hne : π≠τ)
    (hπ : π.Monic) (hτ : τ.Monic) (dπ : π.natDegree=r) (dτ : τ.natDegree=r)
    (hD : D.Monic) (assoc : Associated D (axisDet π τ))
    (hr : r=D.natDegree+k+1) (hd : d+1=m+r) (hA : A+r=2*d+1)
    (hs : s*split1K π+t*split0K π=1) :
    let x := monicAxis hπ dπ hA
    let y := monicAxis hτ dτ hA
    let px := axisLabel D (s*split1K τ+t*split0K τ) (axisE π τ) hD d k
    let py := axisLabel D 1 π hD d k
    Function.Injective (fun a => (x a, y a)) ∧ (∀ a, px (x a)=py (y a)) ∧
      (∀ u v, px u=py v → ∃ a, x a=u ∧ y a=v) ∧
      (∀ g, Fintype.card {u // px u=g}=Fintype.card K^m) ∧
      (∀ g, Fintype.card {v // py v=g}=Fintype.card K^m) := by
  classical
  let L := s*split1K τ+t*split0K τ
  let px := axisLabel D L (axisE π τ) hD d k
  let py := axisLabel D 1 π hD d k
  have hdet := axisDet_ne_zero_of_monic_irred_ne hπ pπ hτ pτ hne
  have de : D.natDegree = (axisDet π τ).natDegree := le_antisymm
    (natDegree_le_of_dvd assoc.dvd hdet) (natDegree_le_of_dvd assoc.symm.dvd hD.ne_zero)
  have image (U V : MonicDegK K d) :
      (∃ F : MonicDegK K A, monicAxis hπ dπ hA F=U ∧ monicAxis hτ dτ hA F=V) ↔
        px U = py V := by
    have hi := axis_pair_image hπ hτ dπ dτ hdet (de ▸ hr.symm) hs hA U V
    change _ ↔ axisLabel _ _ _ _ _ _ _ = axisLabel _ _ _ _ _ _ _
    rw [axisLabel_eq_iff]
    unfold axisProjection
    rw [Prod.mk.injEq,one_mul,@eq_comm _ (L*U.1 %ₘ D) (V.1 %ₘ D), ←sub_eq_zero, ←sub_modByMonic,
      modByMonic_eq_zero_iff_dvd hD, assoc.dvd_iff_dvd_left, de]
    convert hi using 2
    simp only [Subtype.ext_iff, monicAxis]
  have hprim := (frobenius_split_squarefree_iff_isCoprime_K (split0K τ) (split1K τ)).mp
    ((frobenius_split_exists_K τ) ▸ pτ.squarefree)
  obtain ⟨v,w,hw⟩ := hprim.symm
  have hc := axis_smith_coprime (split1K π) (split0K π) (split1K τ) (split0K τ) s t v w hs hw
  have hdet' : split1K π*split0K τ-split0K π*split1K τ = axisDet π τ := by
    rw [CharTwo.sub_eq_add]; unfold axisDet; ring
  rw [hdet'] at hc
  have dprod : (π*τ).natDegree=2*r := by rw [natDegree_mul hπ.ne_zero hτ.ne_zero,dπ,dτ]; omega
  have sig := (frobSplitEquivEvenK (K:=K) r ⟨π*τ,hπ.mul hτ,dprod⟩).1.2
  change (axisE π τ).Monic ∧ (axisE π τ).natDegree=r at sig
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro F H eqPair
    apply Subtype.ext
    apply Part42a.axis_pair_injective hπ hτ pπ pτ hne
    exact congrArg (fun z : MonicDegK K d × MonicDegK K d => (z.1.1,z.2.1)) eqPair
  · intro F; exact (image _ _).mp ⟨F,rfl,rfl⟩
  · intro U V; exact (image U V).mpr
  · exact axisLabel_uniform hD sig.1 (hc.of_isCoprime_of_dvd_left assoc.dvd) sig.2 hr hd
  · exact axisLabel_uniform hD hπ isCoprime_one_right dπ hr hd

/-- Conditional product formula on the actual odd-product axes. -/
theorem prime_axis_product_mean {A d r k m : ℕ} {π τ D s t : K[X]}
    (pπ : Irreducible π) (pτ : Irreducible τ) (hne : π≠τ)
    (hπ : π.Monic) (hτ : τ.Monic) (dπ : π.natDegree=r) (dτ : τ.natDegree=r)
    (hD : D.Monic) (assoc : Associated D (axisDet π τ))
    (hr : r=D.natDegree+k+1) (hd : d+1=m+r) (hA : A+r=2*d+1)
    (hs : s*split1K π+t*split0K π=1) (f g : MonicDegK K d → ℝ) :
    wAvg (fun F => f (monicAxis hπ dπ hA F)*g (monicAxis hτ dτ hA F)) =
      wAvg (fun z =>
        fibreMean (axisLabel D (s*split1K τ+t*split0K τ) (axisE π τ) hD d k) f z *
        fibreMean (axisLabel D 1 π hD d k) g z) := by
  obtain ⟨inj,hmatch,onto,ux,uy⟩ := odd_axis_geometry pπ pτ hne hπ hτ dπ dτ hD assoc hr hd hA hs
  exact matched_product_mean _ _ _ _ inj hmatch onto ux uy _ _

/-- The two actual polynomial axes obey a coefficient-one covariance
bound for arbitrary witnesses. Here `D` is the monic associate of the
determinant and `s,t` are any Bézout coefficients for the first axis. -/
theorem prime_axis_covariance_sq_le {A d r k m : ℕ} {π τ D s t : K[X]}
    (pπ : Irreducible π) (pτ : Irreducible τ) (hne : π≠τ)
    (hπ : π.Monic) (hτ : τ.Monic) (dπ : π.natDegree=r) (dτ : τ.natDegree=r)
    (hD : D.Monic) (assoc : Associated D (axisDet π τ))
    (hr : r=D.natDegree+k+1) (hd : d+1=m+r) (hA : A+r=2*d+1)
    (hs : s*split1K π+t*split0K π=1) (f h : B → MonicDegK K d → ℝ) :
    (wAvg (fun b => wAvg (fun F : MonicDegK K A =>
      (f b (monicAxis hπ dπ hA F) - wAvg (f b)) *
      (h b (monicAxis hτ dτ hA F) - wAvg (h b)))))^2 ≤
      projectionEnergy (axisLabel D (s*split1K τ+t*split0K τ) (axisE π τ) hD d k) f *
      projectionEnergy (axisLabel D 1 π hD d k) h := by
  obtain ⟨inj,hmatch,onto,ux,uy⟩ := odd_axis_geometry pπ pτ hne hπ hτ dπ dτ hD assoc hr hd hA hs
  exact matched_covariance_sq_le _ _ _ _ inj hmatch onto ux uy _ _

end SuperPolyChar2.Part45j
