import SuperPolyChar2.Part39oBilinearTransfer
import SuperPolyChar2.Part39pFixedShiftClasses
import SuperPolyChar2.Part39sComplexWeights

/-! # Leading-output layers before bilinear Cauchy--Schwarz -/

namespace SuperPolyChar2.Part39w

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2D
open SuperPolyChar2.Part32d SuperPolyChar2.Part39a SuperPolyChar2.Part39o
open scoped Classical
variable {K : Type*} [Field K]

/-- The output first has a nonzero coefficient `u` in degree `A+B-s`. -/
def inOutputLayer (b h : K[X]) (A B s : ℕ) (u : K) (a : K[X]) : Prop :=
  (b*a+h - C u * X^(A+B-s)).degree < (↑(A+B-s) : WithBot ℕ)

private theorem mul_prefix_iff {b x : K[X]} (hb : b.Monic) {B L : ℕ} (hd : b.natDegree=B) :
    (b*x).degree < (↑(L+B) : WithBot ℕ) ↔ x.degree < (↑L : WithBot ℕ) := by
  by_cases hx : x=0
  · simp [hx]
  rw [Polynomial.degree_eq_natDegree (mul_ne_zero hb.ne_zero hx),Polynomial.degree_eq_natDegree hx,
    Polynomial.natDegree_mul hb.ne_zero hx, hd]
  exact_mod_cast (by omega : B+x.natDegree < L+B ↔ x.natDegree < L)

/-- Any one member of a nonempty layer determines the entire leading cylinder. -/
theorem layer_iff_prefix {b h a₀ : K[X]} {A B s : ℕ} {u : K} (hb : b.Monic)
    (hd : b.natDegree=B) (hs : s ≤ A) (h₀ : inOutputLayer b h A B s u a₀) (x : K[X]) :
    inOutputLayer b h A B s u x ↔ (x-a₀).degree < (↑(A-s):WithBot ℕ) := by
  have ht : A+B-s=(A-s)+B := by omega
  unfold inOutputLayer at h₀ ⊢
  rw [ht] at h₀ ⊢
  rw [← mul_prefix_iff (x:=x-a₀) (L:=A-s) hb hd]
  constructor
  · intro hx
    rw [show b*(x-a₀) = (b*x+h-C u*X^(A-s+B)) - (b*a₀+h-C u*X^(A-s+B)) by ring]
    exact (Polynomial.degree_sub_le ..).trans_lt (max_lt hx h₀)
  · intro hx
    rw [show b*x+h-C u*X^(A-s+B) = b*(x-a₀)+(b*a₀+h-C u*X^(A-s+B)) by ring]
    exact (Polynomial.degree_add_le ..).trans_lt (max_lt hx h₀)

/-- Recentering the normalized input removes the common leading term in this row. -/
theorem recentered_offset {b h a₀ : K[X]} {A B s : ℕ} {u : K} (hu : u ≠ 0)
    (hb : b.Monic) (hd : b.natDegree=B) (hs : s ≤ A) (h₀ : inOutputLayer b h A B s u a₀) :
    let z := C u⁻¹ * (b*a₀+h)-b*X^(A-s)
    z.degree < (↑(A-s+B):WithBot ℕ) ∧
    ∀ G : K[X], b*(a₀+C u*(G-X^(A-s)))+h = C u*(b*G+z) := by
  intro z
  have hunit : C u*C u⁻¹ = (1:K[X]) := by rw [← C_mul,mul_inv_cancel₀ hu,C_1]
  have hiunit : C u⁻¹*C u = (1:K[X]) := by rw [mul_comm,hunit]
  have hmono := (hb.mul (monic_X_pow (A-s))).ne_zero
  have hzdeg : (b*X^(A-s)).natDegree = A-s+B := by
    rw [Polynomial.natDegree_mul hb.ne_zero (pow_ne_zero _ X_ne_zero),hd,natDegree_X_pow]; omega
  have hpx : (X^(A-s+B) - b*X^(A-s)).degree < (↑(A-s+B):WithBot ℕ) := by
    have hz := Polynomial.degree_sub_lt_left (p:=(X^(A-s+B):K[X])) (q:=b*X^(A-s))
      (by rw [Polynomial.degree_X_pow,Polynomial.degree_eq_natDegree hmono,hzdeg])
      (pow_ne_zero _ X_ne_zero)
      ((monic_X_pow _).leadingCoeff.trans ((hb.mul (monic_X_pow _)).leadingCoeff.symm))
    simpa only [degree_X_pow] using hz
  have ht : A+B-s=A-s+B := by omega
  unfold inOutputLayer at h₀
  rw [ht] at h₀
  have hzid : z = C u⁻¹*(b*a₀+h-C u*X^(A-s+B)) + (X^(A-s+B)-b*X^(A-s)) := by
    dsimp [z]; linear_combination X^(A-s+B)*hiunit
  constructor
  · rw [hzid]
    apply (Polynomial.degree_add_le ..).trans_lt (max_lt ?_ hpx)
    rwa [Polynomial.degree_C_mul (inv_ne_zero hu)]
  · intro G
    dsimp [z]
    linear_combination -(b*a₀+h)*hunit

end SuperPolyChar2.Part39w

namespace SuperPolyChar2.Part39w

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2D
open SuperPolyChar2.Part32d SuperPolyChar2.Part39a
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance part39wOutputStrataInst1 (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n
noncomputable local instance part39wOutputStrataInst2 (n : ℕ) : Fintype (degreeLT K n) := fintypeDegreeLTK K n

/-- Exact normalized sum on a leading coefficient cylinder of monics. -/
theorem wAvg_prefix_eq {A s : ℕ} (hs : s ≤ A) (a₀ : MonicDegK K A) {u : K} (hu : u≠0)
    (P : K[X] → Prop) (hP : ∀ x, P x ↔ (x-a₀.1).degree < (↑(A-s):WithBot ℕ)) (f : K[X]→ℝ) :
    wAvg (fun a : MonicDegK K A => if P a.1 then f a.1 else 0) =
      (1/(qK K:ℝ)^s)*wAvg (fun G : MonicDegK K (A-s) => f (a₀.1+C u*(G.1-X^(A-s)))) := by
  classical
  let L := A-s
  have hL : L ≤ A := Nat.sub_le _ _
  have hld : a₀.1.degree = (↑A:WithBot ℕ) := by rw [degree_eq_natDegree a₀.2.1.ne_zero,a₀.2.2]
  have hc (x : degreeLT K L) : (C u*x.1).degree < (↑L:WithBot ℕ) :=
    by rw [Polynomial.degree_C_mul hu]; exact Polynomial.mem_degreeLT.mp x.2
  have hc' (x : degreeLT K L) : (C u*x.1).degree < a₀.1.degree := by
    rw [hld]; exact (hc x).trans_le (by exact_mod_cast hL)
  let φ (x : degreeLT K L) : MonicDegK K A :=
    ⟨a₀.1+C u*x.1,a₀.2.1.add_of_left (hc' x),by
      rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt (hc' x)),a₀.2.2]⟩
  have hsum : (∑ a ∈ (univ : Finset (MonicDegK K A)).filter (fun a => P a.1), f a.1) =
      ∑ x : degreeLT K L, f (a₀.1+C u*x.1) := by
    symm
    apply Finset.sum_bij (fun x _ => φ x)
    · intro x _
      apply mem_filter.mpr
      refine ⟨mem_univ _,(hP _).mpr ?_⟩
      change (a₀.1+C u*x.1-a₀.1).degree < _
      rw [add_sub_cancel_left]
      exact hc x
    · intro x _ y _ hxy
      apply Subtype.ext
      exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hu) (add_left_cancel (congrArg Subtype.val hxy))
    · intro a ha
      have hlow := (hP _).mp ((mem_filter.mp ha).2)
      let x : degreeLT K L := ⟨C u⁻¹*(a.1-a₀.1),Polynomial.mem_degreeLT.mpr
        (by rw [Polynomial.degree_C_mul (inv_ne_zero hu)]; exact hlow)⟩
      refine ⟨x,mem_univ _,Subtype.ext ?_⟩
      change a₀.1+C u*(C u⁻¹*(a.1-a₀.1))=a.1
      rw [← mul_assoc,← C_mul,mul_inv_cancel₀ hu,C_1,one_mul,add_sub_cancel]
    · intro x _; rfl
  have hG := (monicOfDegLT (K:=K) L).sum_comp (fun G => f (a₀.1+C u*(G.1-X^L)))
  change (∑ x : degreeLT K L,f (a₀.1+C u*((X^L+x.1)-X^L))) = _ at hG
  simp only [add_sub_cancel_left] at hG
  unfold wAvg
  rw [← Finset.sum_filter,hsum,hG]
  simp only [card_monicDegK,Nat.cast_pow]
  have hp : (qK K:ℝ)^A = (qK K:ℝ)^s*(qK K:ℝ)^(A-s) := by rw [← pow_add,Nat.add_sub_of_le hs]
  rw [hp]
  dsimp only [L]
  ring

end SuperPolyChar2.Part39w

namespace SuperPolyChar2.Part39w

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2D
open SuperPolyChar2.Part32d SuperPolyChar2.Part39a SuperPolyChar2.Part39o
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable local instance part39wOutputStrataInst3 (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

/-- The common layer of two rows has exactly the same mass as one occupied
layer. Only their low input coefficients remain to be averaged. -/
theorem wAvg_pair_layer_eq {A B s : ℕ} (hs : s ≤ A) {u : K} (hu : u ≠ 0)
    (b₁ b₂ h : K[X]) (hm₁ : b₁.Monic) (hm₂ : b₂.Monic) (hd₁ : b₁.natDegree=B)
    (hd₂ : b₂.natDegree=B) (a₀ : MonicDegK K A)
    (h₁ : inOutputLayer b₁ h A B s u a₀.1) (h₂ : inOutputLayer b₂ h A B s u a₀.1)
    (f : K[X]→ℝ) :
    wAvg (fun a : MonicDegK K A => if inOutputLayer b₁ h A B s u a.1 ∧
        inOutputLayer b₂ h A B s u a.1 then f a.1 else 0) =
      (1/(qK K:ℝ)^s)*wAvg (fun G : MonicDegK K (A-s) => f (a₀.1+C u*(G.1-X^(A-s)))) := by
  have he := wAvg_prefix_eq hs a₀ hu (fun x => inOutputLayer b₁ h A B s u x ∧ inOutputLayer b₂ h A B s u x)
    (fun x => by rw [layer_iff_prefix hm₁ hd₁ hs h₁,layer_iff_prefix hm₂ hd₂ hs h₂,and_self]) f
  refine Eq.trans ?_ he
  apply congrArg wAvg
  funext x
  split_ifs <;> rfl

/-- A single layer of any output, also with `u=0` for the entire deep tail,
has Haar probability at most `q⁻ˢ`. -/
theorem wAvg_layer_density_le {A B s : ℕ} (hs : s ≤ A) (b h : K[X])
    (hm : b.Monic) (hd : b.natDegree=B) (u : K) :
    wAvg (fun a : MonicDegK K A => if inOutputLayer b h A B s u a.1 then (1:ℝ) else 0) ≤
      1/(qK K:ℝ)^s := by
  have avg_one (N : ℕ) : wAvg (fun _ : MonicDegK K N => (1:ℝ)) = 1 := by
    have hq := qK_cast_pos (K:=K)
    simp [wAvg,card_monicDegK,ne_of_gt hq]
  by_cases hex : ∃ a : MonicDegK K A, inOutputLayer b h A B s u a.1
  · obtain ⟨a,ha⟩ := hex
    have he := wAvg_prefix_eq hs a (u:=(1:K)) one_ne_zero _ (layer_iff_prefix hm hd hs ha) (fun _ => (1:ℝ))
    simpa only [avg_one,mul_one] using he.le
  · have hnone (a : MonicDegK K A) : ¬ inOutputLayer b h A B s u a.1 := fun he => hex ⟨a,he⟩
    simp [hnone,wAvg]

/-- Cauchy--Schwarz for a layer of positive mass `p`. Its diagonal and its
exceptional-pair contribution both retain the same factor `p`. -/
theorem bilinear_layer_sq_le {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (g : X → Y → ℝ) (α : X→ℝ) (β : Y→ℝ) (hα : ∀ x, |α x| ≤ 1) (hβ : ∀ y, |β y| ≤ 1)
    (bad : Y → Prop) {p E : ℝ} (hp : 0 < p) (hE : 0 ≤ E)
    (hall : ∀ i j, |wAvg (fun x => g x i*g x j)| ≤ p)
    (hoff : ∀ i j, i ≠ j → ¬bad i → ¬bad j → |wAvg (fun x => g x i*g x j)| ≤ p*E) :
    |wAvg (fun x => α x*wAvg (fun y => β y*g x y))|^2 ≤
      p*(E + 1/(Fintype.card Y:ℝ) + 2*((univ.filter bad).card:ℝ)/Fintype.card Y) := by
  let z := Real.sqrt p
  have hz : 0 < z := Real.sqrt_pos.mpr hp
  have hzsq : z*z=p := Real.mul_self_sqrt hp.le
  let f (x:X) (y:Y) := g x y/z
  have hm (i j : Y) : wAvg (fun x => f x i*f x j) = wAvg (fun x => g x i*g x j)/p := by
    simp only [f,div_mul_div_comm,hzsq,wAvg,← Finset.sum_div]
    ring
  have hnorm (i j : Y) : |wAvg (fun x => f x i*f x j)| ≤ 1 := by
    rw [hm,abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]; exact hall i j
  have hcond (i j : Y) (hne : i ≠ j) (hi : ¬bad i) (hj : ¬bad j) :
      |wAvg (fun x => f x i*f x j)| ≤ E := by
    rw [hm,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm E]
    exact hoff i j hne hi hj
  have hcs := bilinear_sq_le_gram f α β hnorm hα hβ bad hE hcond
  have hav : wAvg (fun x => α x*wAvg (fun y => β y*f x y)) =
      wAvg (fun x => α x*wAvg (fun y => β y*g x y))/z := by
    simp only [f,wAvg,←mul_div_assoc,←Finset.sum_div]
    ring_nf
  rw [hav,abs_div,abs_of_pos hz,div_pow,div_le_iff₀ (sq_pos_of_pos hz)] at hcs
  rw [show z^2=p by simpa only [pow_two] using hzsq, mul_comm _ p] at hcs
  exact hcs

end SuperPolyChar2.Part39w

namespace SuperPolyChar2.Part39w

open Polynomial Finset
open Char2Chowla.Part27a1
open SuperPolyChar2.Part39a
open scoped Classical
variable {K : Type*} [Field K]

private theorem output_layer_iff {b h a : K[X]} {A B s : ℕ} {u : K} (hu : u ≠ 0) :
    inOutputLayer b h A B s u a ↔ (b*a+h).degree = ((A+B-s : ℕ):WithBot ℕ) ∧
      (b*a+h).leadingCoeff=u := by
  let D := A+B-s
  let p := b*a+h
  let t : K[X] := C u*X^D
  have hd : t.degree=(↑D:WithBot ℕ) := by dsimp [t]; rw [degree_C_mul hu,degree_X_pow]
  have hc : t.leadingCoeff=u := by simp [t,leadingCoeff_mul]
  change (p-t).degree < (↑D:WithBot ℕ) ↔ p.degree=(↑D:WithBot ℕ) ∧ p.leadingCoeff=u
  constructor
  · intro hx
    have hl : (p-t).degree<t.degree := by rwa [hd]
    have he : t+(p-t)=p := by ring
    have h1 := Polynomial.degree_add_eq_left_of_degree_lt (p:=t) hl
    have h2 := Polynomial.leadingCoeff_add_of_degree_lt' (p:=t) hl
    rw [he] at h1 h2
    exact ⟨h1.trans hd,h2.trans hc⟩
  · rintro ⟨h1,h2⟩
    have hne : p≠0 := fun he => hu (by simpa [he] using h2.symm)
    rw [←h1]
    exact Polynomial.degree_sub_lt_left (h1.trans hd.symm) hne (h2.trans hc.symm)

/-- Pointwise partition by the first surviving coefficient, including inputs
whose shifted product is zero. The last event contains all deeper cancellations. -/
theorem output_partition [Fintype K] {A B S : ℕ} (hS : S ≤ A) (b h a : K[X])
    (hdeg : (b*a+h).degree ≤ ((A+B:ℕ):WithBot ℕ)) (w : ℝ) :
    (∑ s ∈ range (S+1), ∑ u ∈ (univ.erase (0:K)),
      if inOutputLayer b h A B s u a then w else 0) +
      (if inOutputLayer b h A B S 0 a then w else 0) = w := by
  classical
  have hz : inOutputLayer b h A B S 0 a ↔ (b*a+h).degree < ((A+B-S:ℕ):WithBot ℕ) := by
    simp [inOutputLayer]
  by_cases deep : (b*a+h).degree < ((A+B-S:ℕ):WithBot ℕ)
  · have hnone (s) (hs : s ∈ range (S+1)) (u) (hu : u ∈ univ.erase (0:K)) :
        ¬ inOutputLayer b h A B s u a := by
      intro he
      have hd := ((output_layer_iff (Finset.ne_of_mem_erase hu)).mp he).1
      rw [hd] at deep
      have hn : A+B-s < A+B-S := by exact_mod_cast deep
      have := mem_range.mp hs
      omega
    rw [ite_eq_left (hz.mpr deep)]
    rw [show (∑ s ∈ range (S+1), ∑ u ∈ univ.erase (0:K), if inOutputLayer b h A B s u a then w else 0) = 0 from
      Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun u hu => ite_eq_right (hnone s hs u hu), zero_add]
  · have hne : b*a+h ≠ 0 := fun he => deep (by simp [he])
    let d := (b*a+h).natDegree
    let j := A+B-d
    let v := (b*a+h).leadingCoeff
    have hv : v ≠ 0 := leadingCoeff_ne_zero.mpr hne
    have hd : (b*a+h).degree=(↑d:WithBot ℕ) := degree_eq_natDegree hne
    rw [hd] at hdeg deep
    have hdhi : d ≤ A+B := by exact_mod_cast hdeg
    have hdlo : A+B-S ≤ d := by exact_mod_cast le_of_not_gt deep
    have hj : j ≤ S := by dsimp [j]; omega
    have hj' : A+B-j = d := by dsimp [j]; omega
    have hcell (s) (hs:s∈range (S+1)) (u) (hu:u∈univ.erase (0:K)) :
        inOutputLayer b h A B s u a ↔ j=s ∧ v=u := by
      rw [output_layer_iff (ne_of_mem_erase hu),hd]
      change ((↑d:WithBot ℕ)=↑(A+B-s) ∧ v=u) ↔ _
      have hs' := mem_range.mp hs
      constructor
      · rintro ⟨he,hu'⟩
        have h : d=A+B-s := by exact_mod_cast he
        exact ⟨by dsimp [j]; omega,hu'⟩
      · rintro ⟨rfl,hu'⟩
        exact ⟨by rw [hj'],hu'⟩
    rw [ite_eq_right (fun ht => deep (hd ▸ (hz.mp ht))),add_zero]
    calc _ = ∑ s ∈ range (S+1), ∑ u ∈ univ.erase (0:K), if j=s ∧ v=u then w else 0 := by
               exact Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun u hu => by rw [hcell s hs u hu]; split_ifs <;> rfl
         _ = w := by
           simp only [ite_and]
           simp [hv,show j<S+1 by omega]

/-- A finite geometric sum controls the square-root costs of all shallow
layers without a factor depending on the truncation depth. -/
theorem sum_layer_bounds {T : ℕ} {G : ℕ → ℝ} {v M : ℝ} (hv : 0 ≤ v) (hv' : v < 1)
    (hM : 0 ≤ M) (hG : ∀ s ∈ range T, |G s| ≤ M*v^s) :
    |∑ s ∈ range T, G s| ≤ M/(1-v) := by
  have hs := hasSum_geometric_of_norm_lt_one (show ‖v‖<1 by rwa [Real.norm_eq_abs,abs_of_nonneg hv])
  calc _ ≤ ∑ s ∈ range T, |G s| := Finset.abs_sum_le_sum_abs .. 
       _ ≤ ∑ s ∈ range T, M*v^s := Finset.sum_le_sum hG
       _ = M*∑ s ∈ range T, v^s := (Finset.mul_sum ..).symm
       _ ≤ M/(1-v) := by
         rw [div_eq_mul_inv]
         apply mul_le_mul_of_nonneg_left _ hM
         exact (hs.summable.sum_le_tsum _ (fun _ _ => pow_nonneg hv _)).trans_eq hs.tsum_eq

end SuperPolyChar2.Part39w

namespace SuperPolyChar2.Part39w

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2D
open SuperPolyChar2.Part32d SuperPolyChar2.Part39a
open scoped Classical

private theorem av_abs {X : Type*} [Fintype X] (f : X → ℝ) :
    |wAvg f| ≤ wAvg (fun x => |f x|) := by
  rw [wAvg,abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card X) : 0 ≤ (Fintype.card X:ℝ))]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (Nat.cast_nonneg _)

private theorem av_le {X : Type*} [Fintype X] {f g : X→ℝ} (h : ∀ x, f x ≤ g x) :
    wAvg f ≤ wAvg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

private theorem av_const {X : Type*} [Fintype X] [Nonempty X] (c:ℝ) :
    wAvg (fun _ : X => c)=c := by
  have h : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  simp [wAvg,nsmul_eq_mul,h.ne']

private theorem av_two_comm {X Y : Type*} [Fintype X] [Fintype Y] (H : X→Y→ℝ) :
    wAvg (fun x => wAvg (H x)) = wAvg (fun y => wAvg (fun x => H x y)) := by
  unfold wAvg
  rw [← Finset.sum_div,← Finset.sum_div,Finset.sum_comm]
  ring

noncomputable def realBilinear {X Y : Type*} [Fintype X] [Fintype Y]
    (α : X→ℝ) (β : Y→ℝ) (H : X→Y→ℝ) :=
  wAvg (fun x => α x*wAvg (fun y => β y*H x y))

private theorem rb_sum {X Y I : Type*} [Fintype X] [Fintype Y] (α : X→ℝ) (β : Y→ℝ)
    (S : Finset I) (H : I→X→Y→ℝ) :
    realBilinear α β (fun x y => ∑ i ∈ S, H i x y) = ∑ i ∈ S, realBilinear α β (H i) := by
  unfold realBilinear wAvg
  simp only [←mul_div_assoc,Finset.mul_sum,←Finset.sum_div,div_div]
  congr 1
  calc _ = ∑ x : X, ∑ i ∈ S, ∑ y : Y, α x*(β y*H i x y) := by
             apply Finset.sum_congr rfl
             intro x _
             rw [Finset.sum_comm]
       _ = _ := Finset.sum_comm

private theorem rb_add {X Y : Type*} [Fintype X] [Fintype Y] (α : X→ℝ) (β : Y→ℝ)
    (H G : X→Y→ℝ) :
    realBilinear α β (fun x y => H x y + G x y) =
      realBilinear α β H + realBilinear α β G := by
  simp only [realBilinear,wAvg,mul_add,Finset.sum_add_distrib,add_div]

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance part39wOutputStrataInst4 (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

/-- The actual kernel restricted to a single output layer. -/
noncomputable def layerKernel (h : K[X]) (A B s : ℕ) (u : K) (W : K[X]→K[X]→ℝ)
    (x : MonicDegK K A) (b : MonicDegK K B) : ℝ :=
  if inOutputLayer b.1 h A B s u x.1 then W x.1 b.1 else 0

theorem layer_kernel_gram {A B s : ℕ} (hs : s ≤ A) (u : K) (h : K[X]) (W : K[X]→K[X]→ℝ)
    (hW : ∀ x b, |W x b| ≤ 1) (i j : MonicDegK K B) :
    |wAvg (fun x => layerKernel h A B s u W x i * layerKernel h A B s u W x j)| ≤
      1/(qK K:ℝ)^s := by
  apply (av_abs _).trans
  refine (av_le (g:=fun x : MonicDegK K A => if inOutputLayer i.1 h A B s u x.1 then (1:ℝ) else 0)
    (fun x => ?_)).trans (wAvg_layer_density_le hs i.1 h i.2.1 i.2.2 u)
  unfold layerKernel
  split_ifs <;> simp only [mul_zero,zero_mul,abs_zero,abs_mul] <;>
    first | positivity | exact (mul_le_mul (hW ..) (hW ..) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)

theorem layer_kernel_offdiag {A B s : ℕ} (hs : s ≤ A) (u : K) (hu : u≠0) (h : K[X])
    (W : K[X]→K[X]→ℝ) (E : ℝ) (hE : 0 ≤ E) (i j : MonicDegK K B)
    (hcond : ∀ a₀ : MonicDegK K A, inOutputLayer i.1 h A B s u a₀.1 →
      inOutputLayer j.1 h A B s u a₀.1 →
      |wAvg (fun G : MonicDegK K (A-s) =>
        let x := a₀.1+C u*(G.1-X^(A-s)); W x i.1*W x j.1)| ≤ E) :
    |wAvg (fun x => layerKernel h A B s u W x i * layerKernel h A B s u W x j)| ≤
      (1/(qK K:ℝ)^s)*E := by
  classical
  have he x : layerKernel h A B s u W x i * layerKernel h A B s u W x j =
    if inOutputLayer i.1 h A B s u x.1 ∧ inOutputLayer j.1 h A B s u x.1 then
        W x.1 i.1*W x.1 j.1 else 0 := by unfold layerKernel; split_ifs <;> simp_all
  simp_rw [he]
  by_cases hmem : ∃ a₀ : MonicDegK K A, inOutputLayer i.1 h A B s u a₀.1 ∧
      inOutputLayer j.1 h A B s u a₀.1
  · obtain ⟨a₀,h₁,h₂⟩ := hmem
    have hx := wAvg_pair_layer_eq hs hu i.1 j.1 h i.2.1 j.2.1 i.2.2 j.2.2 a₀ h₁ h₂
      (fun t => W t i.1*W t j.1)
    rw [hx,abs_mul,abs_of_nonneg (by positivity : 0≤1/(qK K:ℝ)^s)]
    exact mul_le_mul_of_nonneg_left (hcond a₀ h₁ h₂) (by positivity)
  · have ht (x : MonicDegK K A) : ¬(inOutputLayer i.1 h A B s u x.1 ∧
        inOutputLayer j.1 h A B s u x.1) := fun h => hmem ⟨x,h⟩
    simp [ht,wAvg]; positivity

end SuperPolyChar2.Part39w

namespace SuperPolyChar2.Part39w

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2D
open SuperPolyChar2.Part32d SuperPolyChar2.Part39a
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance part39wOutputStrataInst5 (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

private theorem deep_kernel_bound {A B S : ℕ} (hs : S ≤ A) (h : K[X]) (W : K[X]→K[X]→ℝ)
    (α : MonicDegK K A → ℝ) (β : MonicDegK K B → ℝ) (hα : ∀ x, |α x| ≤ 1)
    (hβ : ∀ y, |β y| ≤ 1) (hW : ∀ x b, |W x b| ≤ 1) :
    |realBilinear α β (layerKernel h A B S 0 W)| ≤ 1/(qK K:ℝ)^S := by
  have hn : Nonempty (MonicDegK K B) := ⟨(monicOfDegLT B) 0⟩
  let F (x : MonicDegK K A) (y : MonicDegK K B) :=
    α x * (β y * layerKernel h A B S 0 W x y)
  have hav : realBilinear α β (layerKernel h A B S 0 W) = wAvg (fun x => wAvg (F x)) := by
    simp only [realBilinear,wAvg,F,← mul_div_assoc,Finset.mul_sum]
  rw [hav,av_two_comm]
  apply (av_abs _).trans
  rw [← av_const (X:=MonicDegK K B) (1/(qK K:ℝ)^S)]
  apply av_le
  intro b
  apply (av_abs _).trans
  refine (av_le (g:=fun x : MonicDegK K A => if inOutputLayer b.1 h A B S 0 x.1 then (1:ℝ) else 0)
    (fun x => ?_)).trans (wAvg_layer_density_le hs b.1 h b.2.1 b.2.2 0)
  unfold F layerKernel
  split_ifs
  · simp only [abs_mul]
    have hm : |β b| * |W x.1 b.1| ≤ 1 := (mul_le_mul (hβ b) (hW ..) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (mul_le_mul (hα x) hm (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one).trans_eq (one_mul _)
  · simp

/-- Transfer from two-row estimates on the recentered monic spaces to a
bounded weighted bilinear sum. Only the count of excluded slopes enters.
The diagonal and discarded slopes incur no loss depending on the layer depth. -/
theorem output_bilinear_transfer {A B S : ℕ} (hs : S ≤ A) (h : K[X])
    (W : K[X]→K[X]→ℝ) (hW : ∀ x b, |W x b| ≤ 1)
    (α : MonicDegK K A→ℝ) (β : MonicDegK K B→ℝ) (hα : ∀ x, |α x| ≤ 1) (hβ : ∀ y, |β y| ≤ 1)
    (bad : MonicDegK K B→Prop) (E:ℝ) (hE : 0 ≤ E)
    (hdeg : ∀ (x:MonicDegK K A) (i:MonicDegK K B), (i.1*x.1+h).degree ≤ ((A+B:ℕ):WithBot ℕ))
    (hoff : ∀ s ≤ S, ∀ u : K, u ≠ 0 → ∀ i j : MonicDegK K B, i ≠ j → ¬bad i → ¬bad j →
      ∀ a₀ : MonicDegK K A, inOutputLayer i.1 h A B s u a₀.1 → inOutputLayer j.1 h A B s u a₀.1 →
      |wAvg (fun G : MonicDegK K (A-s) =>
        let x := a₀.1+C u*(G.1-X^(A-s)); W x i.1*W x j.1)| ≤ E) :
    |realBilinear α β (fun x y => W x.1 y.1)| ≤
      (qK K:ℝ) * Real.sqrt (E+1/(qK K:ℝ)^B+2*((univ.filter bad).card:ℝ)/(qK K:ℝ)^B) /
        (1 - 1/Real.sqrt (qK K)) + 1/(qK K:ℝ)^S := by
  classical
  let _ : Nonempty (MonicDegK K A) := ⟨(monicOfDegLT A) 0⟩
  let _ : Nonempty (MonicDegK K B) := ⟨(monicOfDegLT B) 0⟩
  let q : ℝ := qK K
  have hq : 1 < q := by dsimp only [q]; have := qK_cast_ge_two (K:=K); linarith
  let v := 1/Real.sqrt q
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hv' : v < 1 := (div_lt_one (by have := hq; positivity)).mpr (by nlinarith [Real.sq_sqrt (by linarith : 0≤q), Real.sqrt_nonneg q])
  have hsqp (i : ℕ) : Real.sqrt (q^i) = (Real.sqrt q)^i := by
    induction i with
    | zero => simp
    | succ i hi => rw [pow_succ,pow_succ,Real.sqrt_mul (by positivity),hi]
  let G := fun s u => realBilinear α β (layerKernel h A B s u W)
  let T := E+1/q^B+2*((univ.filter bad).card:ℝ)/q^B
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hcard : (Fintype.card (MonicDegK K B):ℝ) = q^B := by simp [q,card_monicDegK]
  have hloc (s) (hs' : s ≤ S) (u : K) (hu : u≠0) : |G s u| ≤ Real.sqrt T*v^s := by
    have hss := hs'.trans hs
    have hcs := bilinear_layer_sq_le (layerKernel h A B s u W) α β hα hβ bad
      (show 0 < 1/(qK K:ℝ)^s by positivity) hE (layer_kernel_gram hss u h W hW)
      (fun i j hij hi hj => layer_kernel_offdiag hss u hu h W E hE i j (hoff s hs' u hu i j hij hi hj))
    rw [hcard] at hcs
    have hroot := Real.le_sqrt_of_sq_le hcs
    change |G s u| ≤ Real.sqrt ((1/q^s)*T) at hroot
    rw [Real.sqrt_mul (by positivity),Real.sqrt_div zero_le_one,Real.sqrt_one,hsqp,← one_div_pow] at hroot
    exact hroot.trans_eq (mul_comm ..)
  have hsums (s) (hs' : s∈range (S+1)) :
      |∑ u ∈ univ.erase (0:K), G s u| ≤ (q*Real.sqrt T)*v^s := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc _ ≤ ∑ _u ∈ univ.erase (0:K), Real.sqrt T*v^s := Finset.sum_le_sum
               (fun u hu => hloc s (by have := mem_range.mp hs'; omega) u (ne_of_mem_erase hu))
         _ = ((univ.erase (0:K)).card:ℝ)*(Real.sqrt T*v^s) := by simp only [sum_const,nsmul_eq_mul]
         _ ≤ q*(Real.sqrt T*v^s) := mul_le_mul_of_nonneg_right
             (by dsimp only [q]; exact_mod_cast (show (univ.erase (0:K)).card ≤ qK K from (card_le_card (erase_subset ..)).trans_eq (Finset.card_univ))) (by positivity)
         _ = _ := by ring
  have hsh := sum_layer_bounds hv hv' (show 0≤q*Real.sqrt T by positivity) hsums
  have hdeep := deep_kernel_bound hs h W α β hα hβ hW
  have hpart (x : MonicDegK K A) (y : MonicDegK K B) := output_partition hs y.1 h x.1 (hdeg x y) (W x.1 y.1)
  have hrepr : (fun (x:MonicDegK K A) (y:MonicDegK K B) => W x.1 y.1) =
      (fun x y => (∑ s ∈ range (S+1), ∑ u ∈ univ.erase (0:K), layerKernel h A B s u W x y) +
        layerKernel h A B S 0 W x y) := by
    funext x y
    exact (hpart x y).symm
  rw [hrepr,rb_add,rb_sum]
  simp_rw [rb_sum]
  exact (abs_add_le ..).trans (add_le_add hsh hdeep)

end SuperPolyChar2.Part39w

namespace SuperPolyChar2.Part39w

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27b2D
open SuperPolyChar2.Part39a SuperPolyChar2.Part39s
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance part39wOutputStrataInst6 (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n

/-- Complex 1-bounded weights cost at most four times the real output-layer
bound; the two weights are arbitrary functions on the corresponding monics. -/
theorem complex_output_bilinear_transfer {A B S : ℕ} (hs : S ≤ A) (h : K[X])
    (W : K[X]→K[X]→ℝ) (hW : ∀ x b, |W x b| ≤ 1)
    (α : MonicDegK K A→ℂ) (β : MonicDegK K B→ℂ) (hα : ∀ x, ‖α x‖ ≤ 1) (hβ : ∀ y, ‖β y‖ ≤ 1)
    (bad : MonicDegK K B→Prop) (E:ℝ) (hE : 0 ≤ E)
    (hdeg : ∀ (x:MonicDegK K A) (i:MonicDegK K B), (i.1*x.1+h).degree ≤ ((A+B:ℕ):WithBot ℕ))
    (hoff : ∀ s ≤ S, ∀ u : K, u ≠ 0 → ∀ i j : MonicDegK K B, i ≠ j → ¬bad i → ¬bad j →
      ∀ a₀ : MonicDegK K A, inOutputLayer i.1 h A B s u a₀.1 → inOutputLayer j.1 h A B s u a₀.1 →
      |wAvg (fun G : MonicDegK K (A-s) =>
        let x := a₀.1+C u*(G.1-X^(A-s)); W x i.1*W x j.1)| ≤ E) :
    ‖(∑ x, ∑ y, α x*β y*(W x.1 y.1:ℂ))/((qK K:ℂ)^A*(qK K:ℂ)^B)‖ ≤
      4*((qK K:ℝ)*Real.sqrt (E+1/(qK K:ℝ)^B+2*((univ.filter bad).card:ℝ)/(qK K:ℝ)^B) /
        (1 - 1/Real.sqrt (qK K)) + 1/(qK K:ℝ)^S) := by
  have hx := complex_bilinear_le_four (fun (x : MonicDegK K A) (i : MonicDegK K B) => W x.1 i.1)
    (fun f hf g hg => output_bilinear_transfer hs h W hW f g hf hg bad E hE hdeg hoff)
    α β hα hβ
  rw [complex_bilinear_eq_sum] at hx
  simpa only [card_monicDegK,Nat.cast_pow] using hx

end SuperPolyChar2.Part39w

namespace SuperPolyChar2.Part39w

open Polynomial
open Char2Chowla.Part27a1
open scoped Classical
variable {K : Type*} [Field K]

/-- The new affine offset after prescribing the first nonzero output coefficient. -/
noncomputable def recenteredShift (u : K) (a₀ b h : K[X]) (L : ℕ) :=
  C u⁻¹*(b*a₀+h)-b*X^L

theorem recenteredShift_identity {u : K} (hu : u ≠ 0) (a₀ b h G : K[X]) (L : ℕ) :
    b*(a₀+C u*(G-X^L))+h = C u*(b*G+recenteredShift u a₀ b h L) := by
  have hunit : C u*C u⁻¹ = (1:K[X]) := by rw [← C_mul,mul_inv_cancel₀ hu,C_1]
  unfold recenteredShift
  linear_combination -(b*a₀+h)*hunit

theorem dvd_recenteredShift_iff {u : K} (hu : u ≠ 0) {d b : K[X]}
    (hdb : d ∣ b) (a₀ h : K[X]) (L : ℕ) :
    d ∣ recenteredShift u a₀ b h L ↔ d ∣ h := by
  constructor
  · intro hz
    have hid := recenteredShift_identity hu a₀ b h 0 L
    rw [mul_zero,zero_add] at hid
    rw [show h = C u*recenteredShift u a₀ b h L-b*(a₀+C u*((0:K[X])-X^L)) by linear_combination hid]
    exact dvd_sub (dvd_mul_of_dvd_right hz _) (dvd_mul_of_dvd_left hdb _)
  · intro hh
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hdb _) hh) _) (dvd_mul_of_dvd_left hdb _)

theorem recenteredShift_cross [CharP K 2] (u : K) (a₀ b₀ b₁ h : K[X]) (L : ℕ) :
    b₁*recenteredShift u a₀ b₀ h L + b₀*recenteredShift u a₀ b₁ h L = C u⁻¹*(b₁+b₀)*h := by
  unfold recenteredShift
  linear_combination (b₀*b₁*(C u⁻¹*a₀-X^L))*two_eq_zero_polyK (K:=K)

theorem mu_recenteredShift {u : K} (hu : u ≠ 0) (a₀ b h G : K[X]) (L : ℕ) :
    muK (b*(a₀+C u*(G-X^L))+h) = muK (b*G+recenteredShift u a₀ b h L) := by
  rw [recenteredShift_identity hu,muK_C_mul hu]

theorem lambda_recenteredShift {u : K} (hu : u ≠ 0) (a₀ b h G : K[X]) (L : ℕ) :
    lambdaK (b*(a₀+C u*(G-X^L))+h) = lambdaK (b*G+recenteredShift u a₀ b h L) := by
  rw [recenteredShift_identity hu,lambdaK_C_mul hu]

end SuperPolyChar2.Part39w
