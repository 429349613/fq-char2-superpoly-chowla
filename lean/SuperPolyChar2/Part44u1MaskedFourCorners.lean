import SuperPolyChar2.Part44t2bMovingRectangles

/-! # Four shifted values in a common degree and leading-coefficient layer -/
namespace SuperPolyChar2.Part44u
open Polynomial Finset Filter Char2Chowla.Part27a1 Part39a Part44t
open scoped Classical Topology
variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeMonicDegK fintypeDegreeLTK

def shell (l : ℕ) (c : K) (x : K[X]) : Prop := x.natDegree=l ∧ x.leadingCoeff=c

noncomputable def masked (f : K[X]→ℤ) (l : ℕ) (c : K) (x : K[X]) : ℤ :=
  if shell l c x then f x else 0

noncomputable def maskedAverage (D : ℕ) (f : K[X]→ℤ) (z : Fin 4→K[X]) (l : ℕ) (c : K) : ℝ :=
  wAvg (fun h : degreeLT K D => ((∏ i,masked f l c (h.1+z i):ℤ):ℝ))

omit [Fintype K] in
private theorem shell_scaled {l : ℕ} {c : K} (hc : c≠0) (g : MonicDegK K l) :
    shell l c (C c*g.1) := by
  refine ⟨(natDegree_C_mul hc).trans g.2.2,?_⟩
  rw [leadingCoeff_mul,leadingCoeff_C,g.2.1.leadingCoeff,mul_one]

omit [Fintype K] in
private theorem inv_scaled {l : ℕ} {c : K} (hc : c≠0) {x : K[X]} (hx : shell l c x) :
    (C c⁻¹*x).Monic ∧ (C c⁻¹*x).natDegree=l := by
  refine ⟨?_,(natDegree_C_mul (inv_ne_zero hc)).trans hx.1⟩
  change (C c⁻¹*x).leadingCoeff=1
  rw [leadingCoeff_mul,leadingCoeff_C,hx.2,inv_mul_cancel₀ hc]

omit [Fintype K] in
private theorem inverse_scale {c : K} (hc : c≠0) (x : K[X]) : C c*(C c⁻¹*x)=x := by
  rw [←mul_assoc,←map_mul,mul_inv_cancel₀ hc,map_one,one_mul]

/-- Exact enumeration of the translated output layer inside the full shift box. -/
theorem sum_shell {D l : ℕ} {c : K} (hc : c≠0) (hl : l<D) (z : degreeLT K D) (F : K[X]→ℝ) :
    (∑ h : degreeLT K D, if shell l c (h.1+z.1) then F h.1 else 0) =
      ∑ g : MonicDegK K l, F (C c*g.1-z.1) := by
  classical
  rw [←sum_filter]
  symm
  let lift (g : MonicDegK K l) : degreeLT K D :=
    ⟨C c*g.1-z.1,sub_mem (mem_degreeLTK_of_natDegree_lt (by rw [natDegree_C_mul hc,g.2.2];exact hl)) z.2⟩
  refine sum_bij (fun g _ => lift g) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro g _
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change shell l c (C c*g.1-z.1+z.1)
    rw [sub_add_cancel]
    exact shell_scaled hc g
  · intro g _ y _ h
    apply Subtype.ext
    apply mul_left_cancel₀ (C_ne_zero.mpr hc)
    apply sub_left_inj.mp
    exact congrArg Subtype.val h
  · intro h hm
    have hv := (mem_filter.mp hm).2
    let g : MonicDegK K l := ⟨C c⁻¹*(h.1+z.1),inv_scaled hc hv⟩
    refine ⟨g,mem_univ _,Subtype.ext ?_⟩
    change C c*(C c⁻¹*(h.1+z.1))-z.1=h.1
    rw [inverse_scale hc,add_sub_cancel_right]

private theorem masked_sum {D l : ℕ} {c : K} (hc : c≠0) (hl : l<D) (f : K[X]→ℤ)
    (z : Fin 4→K[X]) (hz : z 0∈degreeLT K D) :
    (∑ h : degreeLT K D, ((∏ i,masked f l c (h.1+z i):ℤ):ℝ)) =
      ∑ g : MonicDegK K l, ((∏ i,masked f l c ((C c*g.1-z 0)+z i):ℤ):ℝ) := by
  classical
  let F (x : K[X]) := ((∏ i,masked f l c (x+z i):ℤ):ℝ)
  have chop (h : degreeLT K D) : F h.1=(if shell l c (h.1+z 0) then F h.1 else 0) := by
    split_ifs with H
    · rfl
    · have h0 : masked f l c (h.1+z 0)=0 := ite_eq_right H
      have hp := Finset.prod_eq_zero (s:=univ) (f:=fun i => masked f l c (h.1+z i)) (mem_univ 0) h0
      change ((∏ i,masked f l c (h.1+z i):ℤ):ℝ)=0
      rw [hp,Int.cast_zero]
  exact (sum_congr rfl (fun h _ => chop h)).trans (sum_shell hc hl ⟨z 0,hz⟩ F)

omit [Fintype K] in
private theorem compatible_of_hit {l : ℕ} {c : K} (hc : c≠0) (z : Fin 4→K[X]) (x : K[X])
    (hit : ∀ i,shell l c (x+z i)) : ∀ i, (z i-z 0).degree < (l:WithBot ℕ) := by
  have hn (i) : x+z i≠0 := by
    intro e
    apply hc
    rw [←(hit i).2,e,leadingCoeff_zero]
  have deg (i) : (x+z i).degree=(l:WithBot ℕ) := by rw [degree_eq_natDegree (hn i),(hit i).1]
  intro i
  have H := degree_sub_lt_left ((deg i).trans (deg 0).symm) (hn i) ((hit i).2.trans (hit 0).2.symm)
  rwa [add_sub_add_left_eq_sub,deg] at H

omit [Fintype K] in
private theorem scaled_product {l : ℕ} {c : K} (hc : c≠0) (f : K[X]→ℤ)
    (hsc : ∀ u : K,u≠0 → ∀ x,f (C u*x)=f x) (z : Fin 4→K[X])
    (hlo : ∀ i,(z i-z 0).degree<(l:WithBot ℕ)) (g : MonicDegK K l) :
    (∏ i,masked f l c ((C c*g.1-z 0)+z i)) = ∏ i,f (g.1+C c⁻¹*(z i-z 0)) := by
  apply prod_congr rfl
  intro i _
  let v := C c⁻¹*(z i-z 0)
  have hv : v.degree<(l:WithBot ℕ) := by
    dsimp [v]
    rw [degree_C_mul (inv_ne_zero hc)]
    exact hlo i
  have hgdeg : g.1.degree=(l:WithBot ℕ) := by rw [degree_eq_natDegree g.2.1.ne_zero,g.2.2]
  have hsmall : v.degree<g.1.degree := hgdeg ▸ hv
  let y : MonicDegK K l := ⟨g.1+v,g.2.1.add_of_left hsmall,(natDegree_add_eq_left_of_degree_lt hsmall).trans g.2.2⟩
  have he : (C c*g.1-z 0)+z i=C c*y.1 := by
    change _=C c*(g.1+C c⁻¹*(z i-z 0))
    rw [mul_add,inverse_scale hc];abel
  rw [he,masked,ite_eq_left (shell_scaled hc y),hsc c hc]

/-- In a compatible layer the complete signed sum is a monic four-point sum,
with the original denominator of the full shift box. -/
theorem masked_four_identity {D l : ℕ} {c : K} (hc : c≠0) (hl : l<D) (f : K[X]→ℤ)
    (hsc : ∀ u : K,u≠0 → ∀ x,f (C u*x)=f x) (z : Fin 4→K[X]) (hz : z 0∈degreeLT K D)
    (hlo : ∀ i,(z i-z 0).degree<(l:WithBot ℕ)) :
    maskedAverage D f z l c = (∑ g : MonicDegK K l, ((∏ i,f (g.1+C c⁻¹*(z i-z 0)):ℤ):ℝ))/(qK K:ℝ)^D := by
  rw [maskedAverage,wAvg,card_degreeLTK,Nat.cast_pow,masked_sum hc hl f z hz]
  simp_rw [scaled_product hc f hsc z hlo]

/-- Incompatible differences yield an empty common layer. -/
theorem masked_four_vanish {D l : ℕ} {c : K} (hc : c≠0) (f : K[X]→ℤ) (z : Fin 4→K[X])
    (hbad : ¬∀ i,(z i-z 0).degree<(l:WithBot ℕ)) : maskedAverage D f z l c=0 := by
  classical
  have pt (h : degreeLT K D) : (∏ i,masked f l c (h.1+z i))=0 := by
    have hno : ¬∀ i,shell l c (h.1+z i) := fun hhit => hbad (compatible_of_hit hc z h.1 hhit)
    obtain ⟨i,hi⟩ := not_forall.mp hno
    exact prod_eq_zero (mem_univ i) (by rw [masked,ite_eq_right hi])
  unfold maskedAverage wAvg
  simp only [pt,Int.cast_zero,sum_const_zero,zero_div]

/-- Occupancy alone bounds each signed sum, including all coincident corners. -/
theorem masked_four_trivial {D l : ℕ} {c : K} (hc : c≠0) (hl : l<D) (f : K[X]→ℤ)
    (hf : ∀ x,|f x|≤1) (z : Fin 4→K[X]) (hz : z 0∈degreeLT K D) :
    |maskedAverage D f z l c| ≤ (qK K:ℝ)^l/(qK K:ℝ)^D := by
  rw [maskedAverage,wAvg,card_degreeLTK,Nat.cast_pow,abs_div,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (qK K):0≤(qK K:ℝ)) D),masked_sum hc hl f z hz]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (abs_sum_le_sum_abs ..).trans
  have bound (x : K[X]) : |masked f l c x| ≤ 1 := by unfold masked;split_ifs;exact hf x;norm_num
  have hp (g : MonicDegK K l) : |((∏ i,masked f l c ((C c*g.1-z 0)+z i):ℤ):ℝ)|≤1 := by
    rw [←Int.cast_abs]
    exact_mod_cast (by rw [Finset.abs_prod];apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => bound _) :
      |∏ i,masked f l c ((C c*g.1-z 0)+z i)|≤1)
  exact (sum_le_sum (fun g _ => hp g)).trans_eq (by simp [card_monicDegK])

theorem masked_four_bound {D l : ℕ} {c : K} (hc : c≠0) (hl : l<D) (hl0 : 0<l) (f : K[X]→ℤ)
    (hsc : ∀ u : K,u≠0 → ∀ x,f (C u*x)=f x) (z : Fin 4→K[X]) (hi : Function.Injective z)
    (hz : z 0∈degreeLT K D) {E : ℝ} (hE : 0≤E) (H : FourBound K f l E) :
    |maskedAverage D f z l c|≤((qK K:ℝ)^l/(qK K:ℝ)^D)*E := by
  by_cases eq : ∀ i,(z i-z 0).degree<(l:WithBot ℕ)
  · have hq : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
    let v i := C c⁻¹*(z i-z 0)
    have hv : Function.Injective v := fun _ _ he => hi (sub_left_inj.mp (mul_left_cancel₀ (C_ne_zero.mpr (inv_ne_zero hc)) he))
    have hd (i) : (v i).natDegree<l := by
      by_cases h0 : z i-z 0=0
      · simp only [v,h0,mul_zero,natDegree_zero];exact hl0
      · rw [show (v i).natDegree=(z i-z 0).natDegree from natDegree_C_mul (inv_ne_zero hc)]
        exact natDegree_lt_of_mem_degreeLTK (Polynomial.mem_degreeLT.mpr (eq i)) h0
    have HH := H v hv hd
    rw [masked_four_identity hc hl f hsc z hz eq,abs_div,abs_of_pos (pow_pos hq D)]
    rw [abs_div,abs_of_pos (pow_pos hq l)] at HH
    apply (div_le_iff₀ (pow_pos hq D)).mpr
    have h := (div_le_iff₀ (pow_pos hq l)).mp HH
    convert! h using 1; field_simp
  · rw [masked_four_vanish hc f z eq,abs_zero]
    positivity

/-- The finite initial degrees are paid once in a field-dependent constant.
The occupancy factor is retained at every degree for geometric summation. -/
theorem uniform_masked_four (f : K[X]→ℤ) (hf : ∀ x, |f x|≤1)
    (hsc : ∀ u : K,u≠0 → ∀ x,f (C u*x)=f x) {C₀ δ : ℝ} (hC : 0≤C₀) (hδ : 0<δ)
    (H : ∀ᶠ l : ℕ in atTop, FourBound K f l (C₀*(qK K:ℝ)^(-δ*l))) :
    ∃ M : ℝ,0<M ∧ ∀ {D l : ℕ}, l<D → ∀ c : K,c≠0 → ∀ z : Fin 4→K[X],
      Function.Injective z → z 0∈degreeLT K D →
      |maskedAverage D f z l c| ≤ ((qK K:ℝ)^l/(qK K:ℝ)^D)*(M*(qK K:ℝ)^(-δ*l)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  let q : ℝ := qK K
  have hq : 1<q := by dsimp [q,qK];exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  have hp : 0<q := zero_lt_one.trans hq
  let T := q^(δ*((N+1:ℕ):ℝ))
  have hT : 0<T := Real.rpow_pos_of_pos hp _
  refine ⟨C₀+T,by positivity,?_⟩
  intro D l hld c hc z hi hz
  by_cases hl : N+1≤l
  · apply (masked_four_bound hc hld (by omega) f hsc z hi hz (mul_nonneg hC (Real.rpow_nonneg hp.le _))
        (hN l (by omega))).trans
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [hT])
      (Real.rpow_nonneg hp.le _)) (by positivity)
  · apply (masked_four_trivial hc hld f hf z hz).trans
    apply le_mul_of_one_le_right (by positivity)
    calc (1:ℝ) = q^(δ*l)*q^(-δ*l) := by
                  rw [←Real.rpow_add hp];ring_nf;exact (Real.rpow_zero _).symm
         _ ≤ (C₀+T)*q^(-δ*l) := by
                  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hp.le _)
                  apply le_trans _ (le_add_of_nonneg_left hC)
                  exact Real.rpow_le_rpow_of_exponent_le hq.le
                    (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : l≤N+1)) hδ.le)

variable [CharP K 2]

/-- Uniform Möbius bound on every output layer, including the finite initial degrees. -/
theorem masked_mobius_four :
    ∃ M : ℝ,0<M ∧ ∀ {D l : ℕ}, l<D → ∀ c : K,c≠0 → ∀ z : Fin 4→K[X],
      Function.Injective z → z 0∈degreeLT K D →
      |maskedAverage D muK z l c| ≤ ((qK K:ℝ)^l/(qK K:ℝ)^D)*(M*(qK K:ℝ)^(-(848/1000000000:ℝ)*l)) := by
  apply uniform_masked_four _ abs_muK_le_one (fun _ hu x => muK_C_mul hu x) (by norm_num : (0:ℝ)≤1) (by norm_num)
  filter_upwards [Part41m.moving_walsh_four (K:=K)] with n H p hi hd
  have hh := H p hi hd 0
  simpa only [Part41k.walsh_zero_eq_corr,Char2Chowla.Part27b2D.fullSpaceCorrK,one_div_mul_eq_div,one_mul,Int.cast_sum] using hh

theorem masked_liouville_four :
    ∃ M : ℝ,0<M ∧ ∀ {D l : ℕ}, l<D → ∀ c : K,c≠0 → ∀ z : Fin 4→K[X],
      Function.Injective z → z 0∈degreeLT K D →
      |maskedAverage D lambdaK z l c| ≤ ((qK K:ℝ)^l/(qK K:ℝ)^D)*
        (M*(qK K:ℝ)^(-(Part41n.lambdaRate 4 (Part41n6.rate 4/2))*l)) := by
  obtain ⟨C,hC,H⟩ := Part41n.moving_liouville_exponential (K:=K) 4 (by decide)
  exact uniform_masked_four _ (fun x => by unfold lambdaK;split_ifs <;> simp [abs_pow])
    (fun _ hu x => lambdaK_C_mul hu x) hC.le
    (Part41n.lambdaRate_pos (by decide : 0<4) (half_pos (Part41n6.rate_pos 4))) H

end SuperPolyChar2.Part44u
