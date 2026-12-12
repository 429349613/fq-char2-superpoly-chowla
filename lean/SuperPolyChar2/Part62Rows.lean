import SuperPolyChar2.Part62Group
import SuperPolyChar2.Part62Regroup
import SuperPolyChar2.Part62PhaseRow
import SuperPolyChar2.Part62SumBudget
import SuperPolyChar2.Part62Zero

/-!
# The full product on a pair of screened layers

After fixing a common divisor g, the second quotient Y is allowed
to range over its whole monic layer. For fixed g and Y we keep the
complete sum over the first quotient until the inverse bound applies.
-/

namespace SuperPolyChar2.Part62
open Polynomial Finset Filter Part36b1b Part46f Part46h1 Part59
open Char2Chowla.Part27a1
open scoped Classical Topology
noncomputable section

private theorem cell_degrees {n d i j r s c : ℕ}
    (hn : 1000000 ≤ n) (hd : 100000*d ≤ n)
    (hi₁ : n/10 ≤ i) (hi₂ : i ≤ n/2) (hj₁ : n/10 ≤ j) (hj₂ : j ≤ n/2)
    (hr : 100000*r ≤ n) (hs : 100000*s ≤ n) (hc : c ≤ d+2) :
    let u := i+r-c
    let v := j+s-c
    let l := c+u+v
    c+u=i+r ∧ 4≤u ∧ 4≤v ∧ u≤52*n/100 ∧ 1000*v≤501*n ∧
    1000*(u+v)≤1001*n ∧ l-(n-d)+2≤u ∧ 1000*(l-(n-d))≤n ∧
    (n-d < l → 48*n ≤ 100*(v+d) ∧ 100*(v+d) ≤ 52*n) := by
  dsimp only
  omega

private theorem det_bound {D E : Pol} {d : ℕ}
    (hdD : D.natDegree=d) (hdE : E.natDegree=d) (hne : D≠E) :
    shift*(D+E) ≠ 0 ∧ (shift*(D+E)).natDegree ≤ d+2 := by
  have hs : shift ≠ 0 := by
    intro he
    have h := crt_shift_degree
    rw [he,natDegree_zero] at h
    contradiction
  have he : D+E≠0 := by rw [←CharTwo.sub_eq_add]; exact sub_ne_zero.mpr hne
  refine ⟨mul_ne_zero hs he,?_⟩
  rw [natDegree_mul hs he,crt_shift_degree]
  have h := natDegree_add_le D E
  omega

private theorem residual_bound {N l : ℕ} {p a : ℝ} (ha : 0 ≤ a)
    (hp : |p| ≤ (2:ℝ)^(l-N) * a) (hz : l ≤ N → p=0) :
    |(2:ℝ)^N / 2^l * p| ≤ a := by
  rcases le_or_gt l N with h|h
  · rw [hz h,mul_zero,abs_zero]
    exact ha
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^N / 2^l)]
  apply (mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ)≤2^N / 2^l)).trans
  rw [←mul_assoc,div_mul_eq_mul_div,←pow_add,Nat.add_sub_of_le h.le,
    div_self (by positivity),one_mul]

set_option maxHeartbeats 1400000 in
theorem full_cell_error :
    ∀ᶠ n : ℕ in atTop, ∀ (i j d : ℕ) (D E U V R S : Pol),
    n/10 ≤ i → i ≤ n/2 → n/10 ≤ j → j ≤ n/2 →
    2 < d → 100000*d ≤ n →
    D.Monic → Irreducible D → D.natDegree=d →
    E.Monic → Irreducible E → E.natDegree=d → D≠E →
    U.Monic → 100000*U.natDegree ≤ n → V.Monic → 100000*V.natDegree ≤ n →
    R.Monic → 100000*R.natDegree ≤ n → S.Monic → 100000*S.natDegree ≤ n →
    |fullCell (n-d) i j D E U V R S - zCell (n-d) i j D E U V R S| ≤
      (2:ℝ)^(n-d) / 2^(n/400) := by
  filter_upwards [phase_row_bound,badY_card,eventually_ge_atTop 1000000] with n H T hn
  intro i j d D E U V R S hi₁ hi₂ hj₁ hj₂ hd hd₀ hD hiD hdD hE hiE hdE hne hU hu hV hv hR hr hS hs
  have hd₁ : 2 < D.natDegree := hdD.symm ▸ hd
  have hd₂ : 2 < E.natDegree := hdE.symm ▸ hd
  obtain ⟨hJ,jd⟩ := det_bound hdD hdE hne
  apply (regroup_error hiD hiE hd₁ hd₂ hne hU hV hR hS (by omega)).trans
  apply sum_common_majorant hn (by omega)
  intro g hgm
  obtain ⟨hg,hdiv⟩ := (mem_monicDivisorsK hJ).mp hgm
  have gd := (natDegree_le_of_dvd hdiv hJ).trans jd
  let u := i+V.natDegree-g.natDegree
  let v := j+S.natDegree-g.natDegree
  let l := g.natDegree+u+v
  obtain ⟨eu,lo,lo',up,up',both,fit,wt,mid⟩ :=
    cell_degrees hn hd₀ hi₁ hi₂ hj₁ hj₂ hv hs gd
  have hbad := T v D (by dsimp [v]; omega) hD (hdD.symm ▸ hd₀)
  refine sum_group_majorant (u:=u) (v:=v) _ hn (by omega) up' both hbad ?_
  intro Y hYm
  obtain ⟨hy,hydeg⟩ := mem_monic_layer.mp hYm
  have nonneg : 0 ≤ (if n < 20*rho (Y*D) then (2:ℝ)^u else (2:ℝ)^(n/3)) := by
    split <;> positivity
  by_cases hgood : IsCoprime D g ∧ IsCoprime E (g*Y)
  · have db : i-U.natDegree + (U*V).natDegree = g.natDegree+u := by
      rw [hU.natDegree_mul hV]
      dsimp [u]
      omega
    have eq : l=g.natDegree+u+Y.natDegree := by rw [hydeg]
    rw [group_error_exact hD hE (hU.mul hV) hg hy hiD hiE hd₁ hd₂ hdiv
      hgood.1 hgood.2 db lo (hydeg.symm ▸ lo') eq fit]
    by_cases hl : l ≤ n-d
    · rw [phase_row_zero hl,mul_zero,abs_zero]
      exact nonneg
    obtain ⟨loM,hiM⟩ := mid (lt_of_not_ge hl)
    have md : (Y*D).natDegree=v+d := by rw [hy.natDegree_mul hD,hydeg,hdD]
    apply residual_bound nonneg _ (fun h => phase_row_zero h _ _ _ _ _ _)
    exact H (n-d) l u d D E g Y (screenQuot (U*V) g) hd₀ hD hdD hdE hne hg hy
      (group_screen_monic (hU.mul hV) hg) hgood.2 hdiv
      (md.symm ▸ loM) (md.symm ▸ hiM) up wt
  · rw [group_error_empty hiD hiE hd₁ hd₂ hgood,abs_zero]
    exact nonneg

set_option maxHeartbeats 900000 in
/-- Uniformly in all four monic sieve factors, retain the four-term
contrast before dropping the zero-frequency contribution. -/
theorem fixed_cells : FixedCells := by
  filter_upwards [range_data,full_cell_error] with n r H
  intro m hm d hl hd D hD E hE hne U V R S hU hu hV hv hR hr hS hs
  obtain ⟨Dm,dd⟩ := mem_monic_layer.mp (mem_filter.mp hD).1
  obtain ⟨Em,de⟩ := mem_monic_layer.mp (mem_filter.mp hE).1
  have hiD : Irreducible D := (mem_filter.mp hD).2
  have hiE : Irreducible E := (mem_filter.mp hE).2
  have hd₀ : 100000*d ≤ n := by
    have le := Nat.le_mul_of_pos_left (screen n) (show 0<depth n by unfold depth; omega)
    have ha := r.len
    omega
  have pos : 2<d := by
    have h := Nat.pow_le_pow_left r.logBig 2
    unfold cut at hl
    norm_num at h
    omega
  have lt : n/10 ≤ m := by
    have a := r.big
    have x := r.width
    have y := r.len
    obtain ⟨e,_⟩ := hm
    omega
  have lo := zero_cross r.big lt hd₀ Dm dd Em de hne hU hu hV hv hR hr hS hs
  unfold fixedDiff low
  refine four_error r.big _ _ lo ?_
  intro i hi j hj
  have htop := hm.2
  exact H i j d D E U V R S (by omega) (by omega) (by omega) (by omega)
    pos hd₀ Dm hiD dd Em hiE de hne hU hu hV hv hR hr hS hs

end
end SuperPolyChar2.Part62
