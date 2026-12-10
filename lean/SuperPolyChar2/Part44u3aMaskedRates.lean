import SuperPolyChar2.Part44t3BalancedAdaptive

/-! # Degree-slice proportions and exponential rates for output-layer estimates -/
namespace SuperPolyChar2.Part44u
open Polynomial Finset Filter Char2Chowla.Part27a1 Part39a Part44t
open scoped Classical Topology

theorem uniform_masked_rate {D n l A B : ℕ} {q C θ δ : ℝ} (hq : 1≤q) (hC : 0≤C) (hδ : 0≤δ) (hθ : 0≤θ)
    (hl : l≤D) (hn : n≤D) (hA : θ*n≤A) (hB : θ*n≤B) :
    let u := min (min 1 δ) θ
    q^l/q^D*(C*q^(-δ*(l:ℝ))+3/q^A+1/q^B) ≤ (C+4)*q^(-u*(n:ℝ)) := by
  intro u
  have hp := zero_lt_one.trans_le hq
  have hm : q^l/q^D≤1 := (div_le_one (pow_pos hp _)).mpr (pow_le_pow_right₀ hq hl)
  have hr : 0≤q^l/q^D := by positivity
  have hu₁ : u≤1 := (min_le_left ..).trans (min_le_left ..)
  have huδ : u≤δ := (min_le_left ..).trans (min_le_right ..)
  have huθ : u≤θ := min_le_right ..
  have u0 : 0≤u := le_min (le_min zero_le_one hδ) hθ
  have dnon : (0:ℝ)≤D-l := sub_nonneg.mpr (by exact_mod_cast hl)
  have low : q^l/q^D*q^(-δ*(l:ℝ))≤ q^(-u*(n:ℝ)) := by
    rw [←Real.rpow_natCast q l,←Real.rpow_natCast q D,←Real.rpow_sub hp,←Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hq
    have a := mul_le_mul_of_nonneg_right huδ (Nat.cast_nonneg (α:=ℝ) l)
    have b := mul_le_mul_of_nonneg_right hu₁ dnon
    have c := mul_le_mul_of_nonneg_left (show (n:ℝ)≤D by exact_mod_cast hn) u0
    nlinarith only [a,b,c]
  have inv (x : ℕ) (hx : θ*n≤x) : 1/q^x≤q^(-u*(n:ℝ)) := by
    rw [Part41k.inv_nat_pow q hp]
    exact Real.rpow_le_rpow_of_exponent_le hq (by
      have ht := mul_le_mul_of_nonneg_right huθ (Nat.cast_nonneg (α:=ℝ) n)
      linarith)
  have h₁ := mul_le_mul_of_nonneg_left low hC
  have h₂ : q^l/q^D*(3/q^A) ≤ 3*q^(-u*(n:ℝ)) := by
    apply (mul_le_mul_of_nonneg_right hm (by positivity : 0≤3/q^A)).trans
    rw [one_mul,div_eq_mul_one_div 3]
    exact mul_le_mul_of_nonneg_left (inv A hA) (by norm_num)
  have h₃ : q^l/q^D*(1/q^B) ≤ q^(-u*(n:ℝ)) := by
    apply (mul_le_mul_of_nonneg_right hm (by positivity : 0≤1/q^B)).trans
    rw [one_mul]
    exact inv B hB
  linarith only [h₁,h₂,h₃]

variable {K : Type*} [Field K] [Fintype K]
attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

noncomputable def exactDegreeSet (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    Finset (degreeLT K (n+2)) := univ.filter (fun h => h.1.natDegree=n)

noncomputable def exactDegreeFraction (n : ℕ) (P : K[X]→Prop) : ℝ := by
  classical
  exact (((exactDegreeSet K n).filter (fun h => P h.1)).card:ℝ)/(exactDegreeSet K n).card

/-- Conditioning the full height box on degree n costs at most q squared.
This includes every nonzero leading coefficient on the resulting degree layer. -/
theorem exact_degree_fraction_le (n : ℕ) (P : K[X]→Prop) :
    exactDegreeFraction n P ≤ (qK K:ℝ)^2*wAvg (fun h : degreeLT K (n+2) =>
      if P h.1 then (1:ℝ) else 0) := by
  classical
  let f (a:MonicDegK K n) : degreeLT K (n+2) := ⟨a.1,mem_degreeLTK_of_natDegree_lt (by rw [a.2.2];omega)⟩
  have hle : qK K^n≤(exactDegreeSet K n).card := by
    rw [←card_monicDegK (K:=K),←Finset.card_univ]
    apply Finset.card_le_card_of_injOn f
    · intro i _
      exact mem_filter.mpr ⟨mem_univ _,i.2.2⟩
    · intro a _ b _ e
      exact Subtype.ext (congrArg (fun h : degreeLT K (n+2) => h.1) e)
  let B := univ.filter (fun h : degreeLT K (n+2) => P h.1)
  have hm : ((exactDegreeSet K n).filter (fun h => P h.1)).card≤B.card := by
    apply card_le_card
    intro h hh
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hh).2⟩
  have hq : 0<(qK K:ℝ) := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card K)
  have hr : (qK K:ℝ)^n≤(exactDegreeSet K n).card := by exact_mod_cast hle
  unfold exactDegreeFraction wAvg
  rw [sum_boole,card_degreeLTK,Nat.cast_pow,pow_add]
  change _ ≤ (qK K:ℝ)^2*((B.card:ℝ)/((qK K:ℝ)^n*(qK K:ℝ)^2))
  rw [show (qK K:ℝ)^2*((B.card:ℝ)/((qK K:ℝ)^n*(qK K:ℝ)^2))=(B.card:ℝ)/(qK K:ℝ)^n by field_simp]
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hq n) hr).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hm) (pow_nonneg hq.le n))

/-- The same thresholds work for all degree splits in the full height box
and after conditioning on degree n. -/
def FullBalancedExceptions (f : K[X]→ℤ) (θ c : ℝ) (n : ℕ) : Prop :=
  let t := (qK K:ℝ)^(-c*(n:ℝ))
  (wAvg (fun h : degreeLT K (n+2) => if badAnySplit f θ n t h.1 then (1:ℝ) else 0) ≤ t) ∧
    exactDegreeFraction n (badAnySplit f θ n t) ≤ t

private theorem layer_cost {M q u : ℝ} {n : ℕ} (hM : 0≤M) (hq : 0<q) (hn : 1≤n) :
    let t := q^(-(u/8)*(n:ℝ))
    (q*(n+2:ℕ))^4*((M+4)*q^(-u*(n:ℝ)))/t^4 ≤ (3*q)^4*(M+4)*(n:ℝ)^4*q^(-(u/2)*(n:ℝ)) := by
  intro t
  have ht : t^4=q^(-(u/2)*(n:ℝ)) := by
    rw [←Real.rpow_natCast t 4,←Real.rpow_mul hq.le]
    congr 1
    ring
  have he : q^(-u*(n:ℝ))/t^4=q^(-(u/2)*(n:ℝ)) := by
    rw [ht,←Real.rpow_sub hq]
    congr 1;ring
  have factor : q*(n+2:ℕ)≤(3*q)*(n:ℝ) := by
    have h := mul_le_mul_of_nonneg_left (show ((n+2:ℕ):ℝ)≤ 3*n by exact_mod_cast (by omega : n+2≤3*n)) hq.le
    nlinarith only [h]
  calc _ = ((q*(n+2:ℕ))^4*(M+4))*(q^(-u*(n:ℝ))/t^4) := by ring
       _ ≤ ((3*q*(n:ℝ))^4*(M+4))*q^(-(u/2)*(n:ℝ)) := by
            rw [he]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) factor 4) (by positivity)) (Real.rpow_nonneg hq.le _)
       _ = _ := by ring

theorem full_exceptions_of_layer_bounds (f : K[X]→ℤ) {θ u M : ℝ} (hu : 0<u) (hM : 0<M)
    (H : ∀ n A B : ℕ, A+B=n → θ*n≤A → θ*n≤B →
      let q : ℝ := qK K
      let t := q^(-(u/8)*(n:ℝ))
      wAvg (fun h : degreeLT K (n+2) => if badWeightedShift f A B t h.1 then (1:ℝ) else 0) ≤
        (q*(n+2:ℕ))^4*((M+4)*q^(-u*(n:ℝ)))/t^4) :
    ∀ᶠ n : ℕ in atTop, FullBalancedExceptions f θ (u/8) n := by
  let q : ℝ := qK K
  have hq : 1<q := by dsimp only [q];exact_mod_cast (Fintype.one_lt_card : 1<Fintype.card K)
  have hp := zero_lt_one.trans hq
  let C := (3*q)^4*(M+4)
  have hC : 0<C := by dsimp only [C];positivity
  have hq2 : 1≤q^2 := one_le_pow₀ hq.le
  filter_upwards [Part41k.absorb_q_polynomial hq (show u/8<u/2 by linarith) (show 0<2*q^2*C by positivity) 5,
    eventually_ge_atTop (1:ℕ)] with n hnum hn
  let t := q^(-(u/8)*(n:ℝ))
  let W := q^(-(u/2)*(n:ℝ))
  have hW : 0≤W := Real.rpow_nonneg hp.le _
  let Q := C*(n:ℝ)^4*W
  have hQ : 0≤Q := by dsimp only [Q];positivity
  have per A B (hs : A+B=n) (ha : θ*n≤A) (hb : θ*n≤B) :
      wAvg (fun x : degreeLT K (n+2) => if badWeightedShift f A B t x.1 then (1:ℝ) else 0) ≤ Q :=
    (H n A B hs ha hb).trans (layer_cost hM.le hp hn)
  have bound := union_splits Subtype.val f θ t Q n hQ per
  have prod : q^2*((n+1:ℕ):ℝ)*Q ≤ t := by
    apply le_trans _ hnum
    dsimp only [Q]
    have h := mul_le_mul_of_nonneg_right (show ((n+1:ℕ):ℝ)≤2*n by exact_mod_cast (by omega : n+1≤2*n))
      (show 0≤q^2*C*(n:ℝ)^4*W by positivity)
    nlinarith only [h]
  have hs := exact_degree_fraction_le n (badAnySplit f θ n t)
  have hlarge : ((n+1:ℕ):ℝ)*Q ≤ q^2*(((n+1:ℕ):ℝ)*Q) :=
    le_mul_of_one_le_left (by positivity) hq2
  rw [mul_assoc] at prod
  exact ⟨bound.trans (hlarge.trans prod),hs.trans ((mul_le_mul_of_nonneg_left bound (sq_nonneg q)).trans prod)⟩

end SuperPolyChar2.Part44u
