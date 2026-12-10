import SuperPolyChar2.Part42sWeightedSquareCRT

/-! # Exact Liouville-head class with the two original prime markers -/
namespace SuperPolyChar2.Part42s
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2A
open Part32a Part34 Part37 Part39a Part42i Part42j
open scoped Classical
private abbrev F := ZMod 2
noncomputable local instance markedMonicFintype (n : ℕ) : Fintype (MonicDegK F n) := fintypeMonicDegK F n

theorem square_class_primeWitness {b h g e z d L s a₀ H : F[X]}
    (hb : b=g*e) (hh : h=g*z) (hL : L=d*s) (hoff : e*a₀+z=d^2*H)
    (hg : g≠0) (hd : d≠0) (hs : s≠0) {t : ℕ}
    (dg : g.natDegree<t) (dd : d.natDegree<t) (ds : s.natDegree<t) (π G : F[X]) :
    primeWitness t π b h (axisD π (L^2*G+a₀)) =
      primeWitness t π (e*s^2) H (axisD π G) := by
  classical
  rw [witness_card,witness_card]
  apply congrArg (fun v : Finset F[X] => (v.card:ℝ))
  apply Finset.filter_congr
  intro p hp
  obtain ⟨_,hP,dp⟩ := mem_monicIrredFinsetK_iff.mp hp
  have nu {u : F[X]} (hu : u≠0) (du : u.natDegree<t) : ¬p∣u :=
    fun hv => (not_le_of_gt du) (dp ▸ natDegree_le_of_dvd hv hu)
  have he := square_class_preserves_marker hb hh hL hoff hP (nu hg dg) (nu hd dd) (nu hs ds) π G
  convert he using 2 <;> congr 1 <;> ring

/-- On the common residue class the entire original pair of witnesses is
transported to the dilated slopes. The density is exact, even when the
two selected square roots share primes. -/
theorem marked_square_class_mean {n : ℕ} (π : F[X]) (t : Fin 2→ℕ)
    (b h g e z d : Fin 2→F[X]) (hb : ∀i,b i=g i*e i) (hh : ∀i,h i=g i*z i)
    (hg : ∀i,g i≠0) (dg : ∀i,(g i).natDegree<t i) (hd : ∀i,(d i).Monic)
    (dd : ∀i,(d i).natDegree<t i) (hc : ∀i,IsCoprime (e i) (z i)) :
    let D := tupleLcmK d
    let m := (D^2).natDegree
    let s (i : Fin 2) := D/ₘ(d i)
    (∀i,(s i).natDegree<t i) → ∀ r : degreeLT F m, (∀i, (d i)^2∣e i*r.1+z i) →
    let H (i : Fin 2) := (e i*r.1+z i)/ₘ(d i)^2
    let b' (i : Fin 2) := e i*(s i)^2
    wAvg (fun a : MonicDegK F (n+m) => if ∀i,(d i)^2∣e i*a.1+z i then
      (∏ i, primeWitness (t i) π (b i) (h i) (axisD π a.1))*
        ∏ i, (muK ((e i*a.1+z i)/ₘ(d i)^2):ℝ) else 0) =
    wAvg (fun G : MonicDegK F n =>
      (∏ i, primeWitness (t i) π (b' i) (H i) (axisD π G.1))*
      ∏ i,(muK (b' i*G.1+H i):ℝ)) / (2:ℝ)^m := by
  classical
  intro D m s ds r hr H b'
  let W (a : F[X]) := ∏ i,primeWitness (t i) π (b i) (h i) (axisD π a)
  have he := weighted_square_class_mean (n:=n) e z d hd hc W r hr
  have hDs (i) : D=d i*s i := by
    have hv := modByMonic_add_div D (d i)
    rw [(modByMonic_eq_zero_iff_dvd (hd i)).mpr (dvd_lcmModK (hd i)),zero_add] at hv
    exact hv.symm
  have hoff (i) : e i*r.1+z i=(d i)^2*H i := by
    have hv := modByMonic_add_div (e i*r.1+z i) ((d i)^2)
    rw [(modByMonic_eq_zero_iff_dvd ((hd i).pow 2)).mpr (hr i),zero_add] at hv
    exact hv.symm
  have hDm : D.Monic := lcmModK_monic d
  have hn (i) : s i≠0 := fun hzero => hDm.ne_zero (by rw [hDs i,hzero,mul_zero])
  have hw (G : MonicDegK F n) : W (D^2*G.1+r.1) =
      ∏ i,primeWitness (t i) π (b' i) (H i) (axisD π G.1) :=
    prod_congr rfl fun i _ => square_class_primeWitness (hb i) (hh i) (hDs i) (hoff i)
      (hg i) (hd i).ne_zero (hn i) (dg i) (dd i) (ds i) π G.1
  rw [show qK F=2 by decide,Nat.cast_ofNat] at he
  refine he.trans ?_
  change wAvg (fun G : MonicDegK F n => W (D^2*G.1+r.1)*∏ i,(muK (b' i*G.1+H i):ℝ)) / _ = _
  simp_rw [hw]
  rfl

end SuperPolyChar2.Part42s
