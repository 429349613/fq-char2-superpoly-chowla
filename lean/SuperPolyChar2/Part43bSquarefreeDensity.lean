import SuperPolyChar2.Part43bIrreducibleParity
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Natural density of the binary irreducible parity support -/
namespace SuperPolyChar2.Part43b
open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical

/-- Positive integers up to N that satisfy the predicate. -/
noncomputable def countThrough (P : ℕ → Prop) (N : ℕ) : ℕ := by
  classical
  exact ((Icc 1 N).filter P).card

private theorem sq_div_core {d b s : ℕ} (hd : d ≠ 0) (hb : b ≠ 0) (hs : Squarefree s) :
    d^2 ∣ b^2*s ↔ d ∣ b := by
  constructor
  · intro h
    apply (Nat.factorization_le_iff_dvd hd hb).mp
    intro p
    have he := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hd)
      (mul_ne_zero (pow_ne_zero _ hb) hs.ne_zero)).mpr h p
    rw [Nat.factorization_mul (pow_ne_zero _ hb) hs.ne_zero,Nat.factorization_pow,
      Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply] at he
    have := hs.natFactorization_le_one p
    simp only [smul_eq_mul] at he
    omega
  · intro h; exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h _) _

private theorem sf_indicator {n N : ℕ} (hn : 0<n) (hle : n≤N) :
    (if Squarefree n then (1:ℤ) else 0) =
      ∑ d ∈ Icc 1 N, if d^2 ∣ n then μ d else 0 := by
  classical
  obtain ⟨b,s,hbs,hs⟩ := exists_sq_mul_squarefree n
  have hn' : b^2*s=n := hbs
  have hb : b≠0 := by rintro rfl; simp at hn'; omega
  have hbn : b≤N := by
    have hdiv : b∣n := by rw [←hn']; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2≠0)) _
    exact (Nat.le_of_dvd hn hdiv).trans hle
  have hsquare : Squarefree n ↔ b=1 := by
    constructor
    · intro hsf
      apply Nat.isUnit_iff.mp
      apply hsf b
      rw [←sq,←hn']; exact dvd_mul_right _ _
    · rintro rfl
      simpa [←hn'] using hs
  have hset : (Icc 1 N).filter (fun d => d^2 ∣ n) = b.divisors := by
    ext d
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hpos,_⟩,h⟩
      exact ⟨(sq_div_core (by omega) hb hs).mp (hn' ▸ h),hb⟩
    · rintro ⟨hdb,_⟩
      have hp := Nat.pos_of_dvd_of_pos hdb (Nat.pos_of_ne_zero hb)
      exact ⟨⟨hp,(Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hdb).trans hbn⟩,
        hn' ▸ (sq_div_core hp.ne' hb hs).mpr hdb⟩
  rw [←Finset.sum_filter,hset,←coe_zeta_mul_apply,coe_zeta_mul_moebius]
  by_cases he : b=1 <;> simp_all

private theorem count_multiples (q N : ℕ) (hq : q≠0) :
    ((Icc 1 N).filter (fun n => q∣n)).card=N/q := by
  classical
  have he : (Icc 1 N).filter (fun n => q∣n) = (Icc 1 (N/q)).image (fun t => q*t) := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_image]
    constructor
    · rintro ⟨⟨hn,hn'⟩,⟨t,rfl⟩⟩
      exact ⟨t,⟨by by_contra! hh; simp [show t=0 by omega] at hn,
        (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hq)).mpr (by simpa [Nat.mul_comm] using hn')⟩,rfl⟩
    · rintro ⟨t,⟨ht,hN⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos (Nat.pos_of_ne_zero hq) ht,
        by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hq)).mp hN⟩,Nat.dvd_mul_right _ _⟩
  rw [he,Finset.card_image_of_injective _ (fun _ _ he => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) he),
    Nat.card_Icc]; simp

theorem squarefree_count_moebius (N : ℕ) :
    (countThrough Squarefree N : ℤ) =
      ∑ d ∈ Icc 1 N, μ d * (↑(N/d^2):ℤ) := by
  classical
  unfold countThrough
  calc _ = ∑ n ∈ Icc 1 N, if Squarefree n then (1:ℤ) else 0 := by
           rw [Finset.sum_boole]; congr 2; ext x; simp
       _ = ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d^2 ∣ n then μ d else 0 :=
           Finset.sum_congr rfl (fun n hn => sf_indicator (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)
       _ = _ := by
         rw [Finset.sum_comm]
         apply Finset.sum_congr rfl
         intro d hd
         rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,count_multiples _ _
           (pow_ne_zero _ (Nat.ne_of_gt (Finset.mem_Icc.mp hd).1)),mul_comm]

private theorem div_count_ratio {k : ℕ} (hk : 0<k) :
    Tendsto (fun N : ℕ => ((N/k:ℕ):ℝ)/N) atTop (𝓝 (1/(k:ℝ))) := by
  have hkr : 0<(k:ℝ) := by exact_mod_cast hk
  have hrem : Tendsto (fun N : ℕ => ((N%k:ℕ):ℝ)/N) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => by positivity) (g:=fun N : ℕ => (k:ℝ)*(1/N))
    · intro N
      rw [←div_eq_mul_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.mod_lt N hk).le) (by positivity)
    · simpa using (tendsto_const_nhds (x:=(k:ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat
  have hlim := ((tendsto_const_nhds (x:=(1:ℝ))).sub hrem).div_const (k:ℝ)
  have he : (fun N : ℕ => (1-((N%k:ℕ):ℝ)/N)/k) =ᶠ[atTop] fun N => ((N/k:ℕ):ℝ)/N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hn : (0:ℝ)<N := by exact_mod_cast hN
    have h : ((N%k:ℕ):ℝ)+(k:ℝ)*((N/k:ℕ):ℝ) = N := by exact_mod_cast Nat.mod_add_div N k
    field_simp; linarith
  simpa only [sub_zero] using hlim.congr' he

private theorem moebius_sum_at_two :
    ∑' d : ℕ, (μ d:ℝ)/(d:ℝ)^2 = 6/Real.pi^2 := by
  have he := LSeries_zeta_mul_Lseries_moebius (s:=(2:ℂ)) (by norm_num)
  rw [LSeries_zeta_eq_riemannZeta (by norm_num),riemannZeta_two] at he
  have hz : (∑' d : ℕ, (μ d:ℂ)/(d:ℂ)^2) = 6/(Real.pi:ℂ)^2 := by
    apply (eq_div_iff (by exact_mod_cast pow_ne_zero 2 Real.pi_ne_zero)).mpr
    unfold LSeries at he
    simp_rw [LSeries.term_of_ne_zero' (by norm_num : (2:ℂ)≠0),Complex.cpow_two] at he
    change (Real.pi:ℂ)^2/6 * (∑' d : ℕ, (μ d:ℂ)/(d:ℂ)^2) = 1 at he
    linear_combination 6*he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum]
  push_cast
  exact hz

/-- The natural density of positive squarefree integers. -/
theorem squarefree_density :
    Tendsto (fun N : ℕ => (countThrough Squarefree N:ℝ)/N) atTop (𝓝 (6/Real.pi^2)) := by
  let f (N d : ℕ) : ℝ := (μ d:ℝ)*(((N/d^2:ℕ):ℝ)/N)
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f:=f) (g:=fun d : ℕ => (μ d:ℝ)/(d:ℝ)^2)
    (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
    (fun d => by
      by_cases hd : d=0
      · subst d; simp [f]
      · have he := (tendsto_const_nhds (x:=(μ d:ℝ))).mul
          (div_count_ratio (show 0<d^2 by positivity))
        simpa [f,div_eq_mul_inv] using he)
    (by
      filter_upwards [eventually_ge_atTop 1] with N hN d
      have hn : 0<(N:ℝ) := by exact_mod_cast hN
      by_cases hd : d=0
      · subst d; simp [f]
      · have hdr : 0<(d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
        have hab : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
        dsimp only [f]
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((N/d^2:ℕ):ℝ)/N)]
        calc _ ≤ (1:ℝ) * (((N/d^2:ℕ):ℝ)/N) := by gcongr
             _ ≤ _ := by
               rw [one_mul,div_le_div_iff₀ hn (by positivity),one_mul]
               exact_mod_cast Nat.div_mul_le_self N (d^2))
  rw [moebius_sum_at_two] at hlim
  apply hlim.congr'
  filter_upwards with N
  rw [tsum_eq_sum (s:=Icc 1 N) (fun d hd => by
    have hdn : d=0 ∨ N<d := by simp only [mem_Icc,not_and] at hd; omega
    rcases hdn with rfl|hn
    · simp [f]
    · have hd' : d≤d^2 := by rw [sq]; exact Nat.le_mul_of_pos_left d (by omega)
      simp [f,Nat.div_eq_of_lt (hn.trans_le hd')])]
  have he : (countThrough Squarefree N:ℝ) =
      ∑ d ∈ Icc 1 N, (μ d:ℝ) * (↑(N/d^2:ℕ):ℝ) := by
    have he := congrArg (Int.castRingHom ℝ) (squarefree_count_moebius N)
    simp only [map_sum,map_mul] at he
    change ((↑(countThrough Squarefree N):ℤ):ℝ) =
      ∑ d ∈ Icc 1 N, (μ d:ℝ)*((↑(N/d^2):ℤ):ℝ) at he
    simpa only [Int.cast_natCast] using he
  rw [he,Finset.sum_div]
  exact Finset.sum_congr rfl (fun d _ => by dsimp [f]; ring)

/-- The two odd-squarefree cases combine to twice an arbitrary squarefree
integer. This makes the density computation a simple dilation by two. -/
theorem odd_Iq_iff_twice_squarefree {n : ℕ} (hn : 0<n) :
    Odd (Char2Chowla.Part27a1.Iq (ZMod 2) n) ↔ ∃ t : ℕ, Squarefree t ∧ n=2*t := by
  constructor
  · intro h
    rcases (odd_Iq_iff hn).mp h with ⟨s,hs,hsf,he|he⟩
    · exact ⟨s,hsf,he⟩
    · refine ⟨2*s,(Nat.squarefree_mul hs.coprime_two_left).mpr ⟨Nat.prime_two.squarefree,hsf⟩,by omega⟩
  · rintro ⟨t,ht,rfl⟩
    by_cases hodd : Odd t
    · exact (odd_Iq_twice hodd).mpr ht
    · have hd : 2 ∣ t := (Nat.not_odd_iff_even.mp hodd).two_dvd
      obtain ⟨s,hs⟩ := hd
      rw [hs,Nat.squarefree_mul_iff] at ht
      apply (odd_Iq_iff hn).mpr
      refine ⟨s,Nat.coprime_two_left.mp ht.1,ht.2.2,Or.inr (by omega)⟩

theorem countThrough_twice (P : ℕ → Prop) (N : ℕ) :
    countThrough (fun n => ∃ t, P t ∧ n=2*t) N=countThrough P (N/2) := by
  classical
  unfold countThrough
  have he : (Icc 1 N).filter (fun n => ∃ t, P t ∧ n=2*t) =
      ((Icc 1 (N/2)).filter P).image (fun t => 2*t) := by
    ext n
    simp only [mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨hn,hn'⟩,t,ht,rfl⟩
      exact ⟨t,⟨⟨by omega,by omega⟩,ht⟩,rfl⟩
    · rintro ⟨t,⟨⟨ht,hN⟩,hP⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,t,hP,rfl⟩
  rw [he,card_image_of_injective _ (fun a b h => by omega)]

theorem irreducible_parity_density :
    Tendsto (fun N : ℕ =>
      (countThrough (fun n => Odd (Char2Chowla.Part27a1.Iq (ZMod 2) n)) N:ℝ)/N)
      atTop (𝓝 (3/Real.pi^2)) := by
  have hc (N : ℕ) : countThrough (fun n => Odd (Char2Chowla.Part27a1.Iq (ZMod 2) n)) N =
      countThrough Squarefree (N/2) := by
    rw [←countThrough_twice Squarefree N]
    unfold countThrough
    congr 1
    ext n
    simp only [mem_filter]
    exact and_congr_right fun hn => odd_Iq_iff_twice_squarefree (mem_Icc.mp hn).1
  simp_rw [hc]
  have ht : Tendsto (fun n : ℕ => n/2) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun m => ⟨2*m,fun n h => by omega⟩)
  have hl := (squarefree_density.comp ht).mul (div_count_ratio (by decide : 0<2))
  have hv : 6/Real.pi^2*(1/(2:ℝ)) = 3/Real.pi^2 := by ring
  norm_num only [Nat.cast_ofNat] at hl
  rw [hv] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  change _ / ((n/2:ℕ):ℝ) * (((n/2:ℕ):ℝ)/n) = _
  have hne : ((n/2:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show n/2≠0 by omega)
  field_simp

private theorem countThrough_offset (a : ℕ) (_ha : 1≤a) (_hupper : a≤4) (N : ℕ) :
    countThrough (fun n => ∃ t, Squarefree t ∧ n=4*t+a) N =
    countThrough Squarefree ((N-a)/4) := by
  classical
  unfold countThrough
  have he : (Icc 1 N).filter (fun n => ∃ t, Squarefree t ∧ n=4*t+a) =
      ((Icc 1 ((N-a)/4)).filter Squarefree).image (fun t => 4*t+a) := by
    ext n
    simp only [mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨_,hN⟩,t,ht,rfl⟩
      exact ⟨t,⟨⟨Nat.pos_of_ne_zero ht.ne_zero,by omega⟩,ht⟩,rfl⟩
    · rintro ⟨t,⟨⟨ht,hN⟩,hP⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,t,hP,rfl⟩
  rw [he,card_image_of_injective _ (fun _ _ h => by omega)]
  congr 1
  ext x
  simp

private theorem shifted_fourth_density {a : ℕ} (ha : a≤4) :
    Tendsto (fun N : ℕ => (countThrough Squarefree ((N-a)/4):ℝ)/N)
      atTop (𝓝 ((6/Real.pi^2)/4)) := by
  let L (N : ℕ) := (N-a)/4
  have ht : Tendsto L atTop atTop := tendsto_atTop_atTop.mpr (fun m => ⟨4*m+4,fun n h => by dsimp [L];omega⟩)
  have hdiff : Tendsto (fun n : ℕ => (((n/4:ℕ):ℝ)-(L n:ℝ))/n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show L n ≤ n/4 by dsimp [L];omega))) (by positivity))
      (g:=fun n : ℕ => 1/(n:ℝ))
    · intro n
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h : n/4 ≤ L n+1 := by dsimp [L];omega
      exact (sub_le_iff_le_add').mpr (by exact_mod_cast h)
    · exact tendsto_one_div_atTop_nhds_zero_nat
  have hratio : Tendsto (fun n => (L n:ℝ)/(n:ℝ)) atTop (𝓝 (1/(4:ℝ))) := by
    have h := (div_count_ratio (by decide : 0<4)).sub hdiff
    rw [sub_zero] at h
    exact h.congr (fun n => by ring)
  have h := (squarefree_density.comp ht).mul hratio
  rw [← div_eq_mul_one_div] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (a+4)] with n hn
  have hz : (L n:ℝ) ≠ 0 := by exact_mod_cast (show L n≠0 by dsimp [L];omega)
  change _ / (L n:ℝ) * ((L n:ℝ)/n) = _
  field_simp [L]
  rfl

private theorem iq_zero : Char2Chowla.Part27a1.Iq (ZMod 2) 0 = 0 := by
  unfold Char2Chowla.Part27a1.Iq
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨_,hd,hp⟩ := Char2Chowla.Part27a1.mem_monicIrredFinsetK.mp hp
  have := hp.natDegree_pos; omega

/-- The exact natural density in the degree variable n, with the floor and
the duplication of the two successive indices included. -/
theorem paired_parity_density :
    Tendsto (fun N : ℕ =>
      (countThrough (fun n => Odd (Char2Chowla.Part27a1.Iq (ZMod 2) ((n-1)/2))) N:ℝ)/N)
      atTop (𝓝 (3/Real.pi^2)) := by
  classical
  let P (a n : ℕ) := ∃ t, Squarefree t ∧ n=4*t+a
  have he (n : ℕ) : Odd (Char2Chowla.Part27a1.Iq (ZMod 2) ((n-1)/2)) ↔ P 1 n ∨ P 2 n := by
    by_cases hz : (n-1)/2=0
    · rw [hz,iq_zero]
      constructor
      · simp
      · rintro (⟨t,ht,h⟩|⟨t,ht,h⟩) <;> have := ht.ne_zero <;> omega
    rw [odd_Iq_iff_twice_squarefree (Nat.pos_of_ne_zero hz)]
    constructor
    · rintro ⟨t,ht,hh⟩
      have h : n=4*t+1 ∨ n=4*t+2 := by omega
      exact h.imp (fun h1 => ⟨t,ht,h1⟩) (fun h2 => ⟨t,ht,h2⟩)
    · rintro (⟨t,ht,h⟩|⟨t,ht,h⟩) <;> exact ⟨t,ht,by omega⟩
  have hcount (N : ℕ) :
      countThrough (fun n => Odd (Char2Chowla.Part27a1.Iq (ZMod 2) ((n-1)/2))) N =
      countThrough Squarefree ((N-1)/4) + countThrough Squarefree ((N-2)/4) := by
    rw [←countThrough_offset 1 (by decide) (by decide),←countThrough_offset 2 (by decide) (by decide)]
    unfold countThrough
    let s := Icc 1 N
    have hsets : s.filter (fun n => Odd (Char2Chowla.Part27a1.Iq (ZMod 2) ((n-1)/2))) =
        s.filter (P 1) ∪ s.filter (P 2) := by
      ext n; simp only [mem_filter,mem_union,he]; exact and_or_left
    have hdis : Disjoint (s.filter (P 1)) (s.filter (P 2)) := by
      rw [Finset.disjoint_left]
      intro n hn hn'
      obtain ⟨t,_,h⟩ := (Finset.mem_filter.mp hn).2
      obtain ⟨u,_,h'⟩ := (Finset.mem_filter.mp hn').2
      omega
    convert (congrArg Finset.card hsets).trans (Finset.card_union_of_disjoint hdis) using 1
    congr 2
  simp_rw [hcount,Nat.cast_add,add_div]
  have hh : (6/Real.pi^2)/4 + (6/Real.pi^2)/4 = 3/Real.pi^2 := by ring
  simpa only [hh] using (shifted_fourth_density (by decide : 1≤4)).add
    (shifted_fourth_density (by decide : 2≤4))

end SuperPolyChar2.Part43b
