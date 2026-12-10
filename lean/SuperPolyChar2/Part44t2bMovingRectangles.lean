import SuperPolyChar2.Part44tAdaptiveRectangle
import SuperPolyChar2.Part44t2RectangleCollisions
import SuperPolyChar2.Part41m2ConcreteWalsh
import SuperPolyChar2.Part41n7LiouvilleReduction

/-! # Rectangle moments for Möbius and Liouville in the two natural height regimes -/
namespace SuperPolyChar2.Part44t
open Filter Finset Polynomial Char2Chowla.Part27a1 Char2Chowla.Part27b2D
open Part32d Part39a Part41n
open scoped Classical Topology
universe u v w
variable {K : Type u} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (n : ℕ) : Fintype (MonicDegK K n) := fintypeMonicDegK K n
noncomputable local instance (n : ℕ) : Fintype (degreeLT K n) := fintypeDegreeLTK K n

def FourBound (K : Type*) [Field K] [Fintype K] (f : K[X]→ℤ) (n : ℕ) (E:ℝ) : Prop :=
  ∀ h : Fin 4→K[X], Function.Injective h → (∀ s,(h s).natDegree<n) →
    |(∑ x : MonicDegK K n, (∏ s,f (x.1+h s):ℤ):ℝ)/(qK K:ℝ)^n|≤E

variable {I : Type v} {J : Type w} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

noncomputable def arithRectangle {A B : ℕ} (f : K[X]→ℤ) (a:I→MonicDegK K A) (b:J→MonicDegK K B)
    (h:K[X]) : ℝ := rectangle (fun i j => (f ((a i).1*(b j).1+h):ℝ))

private theorem bounded_mean {T : Type*} [Fintype T] [Nonempty T] (g:T→ℝ) (hv:∀ x,g x≤1) : wAvg g≤1 := by
  have hc : 0<(Fintype.card T:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [wAvg,div_le_one hc]
  exact (sum_le_sum (fun x _=>hv x)).trans_eq (by simp)

omit [Nonempty I] [Nonempty J] in
theorem avg_move {T : Type*} [Fintype T] (g:T→I→I→J→J→ℝ) :
    wAvg (fun t => wAvg (fun i=>wAvg (fun k=>wAvg (fun j=>wAvg (g t i k j))))) =
    wAvg (fun i=>wAvg (fun k=>wAvg (fun j=>wAvg (fun l=>wAvg (fun t=>g t i k j l))))) := by
  rw [avg_swap]
  congr 1;funext i
  rw [avg_swap]
  congr 1;funext k
  rw [avg_swap]
  congr 1;funext j
  rw [avg_swap]

omit [Fintype K] [CharP K 2] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] in
private theorem corner_monic {A B : ℕ} (a:I→MonicDegK K A) (b:J→MonicDegK K B)
    (i k:I) (j l:J) (s:Fin 4) :
    let p := corners (a i).1 (a k).1 (b j).1 (b l).1 s
    p.Monic ∧ p.natDegree=A+B := by
  have H (i:I) (j:J) : ((a i).1*(b j).1).Monic ∧ ((a i).1*(b j).1).natDegree=A+B :=
    ⟨(a i).2.1.mul (b j).2.1,by rw [natDegree_mul (a i).2.1.ne_zero (b j).2.1.ne_zero,(a i).2.2,(b j).2.2]⟩
  fin_cases s <;> first | exact H i j | exact H k j | exact H i l | exact H k l

omit [Fintype K] [CharP K 2] in
private theorem rectangle_avg {A B : ℕ} (f:K[X]→ℤ) (hf:∀ F,|f F|≤1)
    (a:I→MonicDegK K A) (b:J→MonicDegK K B) (ha:Function.Injective a) (hb:Function.Injective b)
    {T : Type*} [Fintype T] [Nonempty T] (z:T→K[X]) {E:ℝ} (hE:0≤E)
    (hgood : ∀ p : Fin 4→K[X], Function.Injective p → (∀ s, (p s).Monic ∧ (p s).natDegree=A+B) →
      wAvg (fun t=> ∏ s,(f (p s+z t):ℝ))≤E) :
    wAvg (fun t=>arithRectangle f a b (z t)) ≤ E+3/(Fintype.card I:ℝ)+1/(Fintype.card J:ℝ) := by
  let g (t:T) (i k:I) (j l:J) := ∏ s,(f (corners (a i).1 (a k).1 (b j).1 (b l).1 s+z t):ℝ)
  have eq (t) : arithRectangle f a b (z t)=wAvg (fun i=>wAvg (fun k=>wAvg (fun j=>wAvg (g t i k j)))) := by
    unfold arithRectangle rectangle g
    simp [Fin.prod_univ_four,corners,mul_assoc]
  simp_rw [eq]
  rw [avg_move g]
  apply four_corner_bound (fun i=>(a i).1) (fun j=>(b j).1) (Subtype.val_injective.comp ha)
    (Subtype.val_injective.comp hb) (fun i=>(a i).2.1.ne_zero) (fun j=>(b j).2.1.ne_zero) _ hE
  · intro i k j l
    apply bounded_mean
    intro t
    apply (le_abs_self _).trans
    dsimp only [g]
    rw [Finset.abs_prod];exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun s _=>by exact_mod_cast hf _)
  · intro i k j l hinj
    exact hgood _ hinj (corner_monic a b i k j l)

omit [CharP K 2] in
/-- Monic moving targets one degree above the product. -/
theorem rectangle_upper_of_four {A B n : ℕ} (f:K[X]→ℤ) (hf:∀ x,|f x|≤1)
    {E:ℝ} (hE:0≤E) (H:FourBound K f (n+1) E)
    (a:I→MonicDegK K A) (b:J→MonicDegK K B) (ha:Function.Injective a) (hb:Function.Injective b)
    (hs:A+B=n) :
    wAvg (fun h : MonicDegK K (n+1) => arithRectangle f a b h.1)≤E+3/(Fintype.card I:ℝ)+1/(Fintype.card J:ℝ) := by
  let _ : Nonempty (MonicDegK K (n+1)) := ⟨⟨X^(n+1),monic_X_pow _,natDegree_X_pow _⟩⟩
  apply rectangle_avg f hf a b ha hb Subtype.val hE
  intro p hi hp
  have h := H p hi (fun s=>by rw [(hp s).2,hs];omega)
  apply (le_abs_self _).trans
  simpa only [wAvg,card_monicDegK,Int.cast_prod,Nat.cast_pow,add_comm] using h

/-- All low shifts, after completing the monic input by x^n. -/
theorem rectangle_lower_of_four {A B n : ℕ} (f:K[X]→ℤ) (hf:∀ x,|f x|≤1)
    {E:ℝ} (hE:0≤E) (H:FourBound K f n E)
    (a:I→MonicDegK K A) (b:J→MonicDegK K B) (ha:Function.Injective a) (hb:Function.Injective b)
    (hs:A+B=n) (hn:0<n) :
    wAvg (fun h : degreeLT K n => arithRectangle f a b h.1)≤E+3/(Fintype.card I:ℝ)+1/(Fintype.card J:ℝ) := by
  apply rectangle_avg f hf a b ha hb Subtype.val hE
  intro p hi hp
  let u (i : Fin 4) : MonicDegK K n := ⟨p i,(hp i).1,(hp i).2.trans hs⟩
  let y (i : Fin 4) : K[X] := ((monicOfDegLT n).symm (u i)).1
  have hy (i) : y i=p i+X^n := rfl
  have hd (i) : (y i).natDegree<n := by
    by_cases h0 : y i=0
    · simpa only [h0,natDegree_zero] using hn
    · exact natDegree_lt_of_mem_degreeLTK ((monicOfDegLT n).symm (u i)).2 h0
  have h := H y (fun i j e=>hi (add_right_cancel (by simpa only [hy] using e))) hd
  have eq (x:degreeLT K n) (i) : (monicOfDegLT n x).1+y i=p i+x.1 := by
    change X^n+x.1+(p i+X^n)=_
    rw [show X^n+x.1+(p i+X^n)=(X^n+X^n)+(p i+x.1) by ring,add_self_polyK,zero_add]
  have sum := (monicOfDegLT (K:=K) n).sum_comp (fun x:MonicDegK K n=>∏ i,(f (x.1+y i):ℝ))
  simp only [eq] at sum
  apply (le_abs_self _).trans
  simpa only [wAvg,card_degreeLTK,Nat.cast_pow,sum,Int.cast_prod] using h

/-- Uniform arithmetic rectangle bound on both height windows for every
injectively parametrized family of monics. -/
def BothRectangles (K : Type*) [Field K] [Fintype K] [CharP K 2] (f:K[X]→ℤ) (n:ℕ) (E:ℝ) : Prop :=
  ∀ (I : Type v) (J : Type w) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J],
    ∀ {A B : ℕ} (a:I→MonicDegK K A) (b:J→MonicDegK K B),
    Function.Injective a → Function.Injective b → A+B=n →
    (wAvg (fun h: degreeLT K n=>arithRectangle f a b h.1)≤E+3/(Fintype.card I:ℝ)+1/(Fintype.card J:ℝ)) ∧
    (wAvg (fun h: MonicDegK K (n+1)=>arithRectangle f a b h.1)≤E+3/(Fintype.card I:ℝ)+1/(Fintype.card J:ℝ))

private theorem eventually_both {f:K[X]→ℤ} (hf:∀x,|f x|≤1) {C δ:ℝ} (hC:0≤C) (hδ:0<δ)
    (H : ∀ᶠ n:ℕ in atTop, FourBound K f n (C*(qK K:ℝ)^(-δ*n))) :
    ∀ᶠ n:ℕ in atTop, BothRectangles.{v,w} K f n (C*(qK K:ℝ)^(-δ*n)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  filter_upwards [eventually_ge_atTop (N+1)] with n hn I J fi fj ni nj A B a b ha hb hs
  have hq : 1≤(qK K:ℝ) := by exact_mod_cast (Nat.one_le_of_lt (Fintype.card_pos : 0<Fintype.card K))
  have cmp : C*(qK K:ℝ)^(-δ*((n+1:ℕ):ℝ))≤C*(qK K:ℝ)^(-δ*n) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq (by push_cast;linarith)) hC
  have lo := rectangle_lower_of_four f hf (by positivity) (hN n (by omega)) a b ha hb hs (by omega)
  have hi := rectangle_upper_of_four f hf (by positivity) (hN (n+1) (by omega)) a b ha hb hs
  exact ⟨lo,hi.trans (by linarith)⟩

/-- Explicit four-point Möbius rate on every fixed characteristic-two field. -/
theorem mobius_rectangles :
    ∀ᶠ n : ℕ in atTop, BothRectangles.{v,w} K muK n ((qK K:ℝ)^(-(848/1000000000:ℝ)*n)) := by
  have hfour : ∀ᶠ n:ℕ in atTop, FourBound K muK n (1*(qK K:ℝ)^(-(848/1000000000:ℝ)*n)) := by
    filter_upwards [Part41m.moving_walsh_four (K:=K)] with n H p hi hd
    have h := H p hi hd 0
    simpa only [Part41k.walsh_zero_eq_corr,fullSpaceCorrK,one_div_mul_eq_div,one_mul,Int.cast_sum] using h
  simpa only [one_mul] using eventually_both (K:=K) abs_muK_le_one (by norm_num : 0≤(1:ℝ)) (by norm_num) hfour

/-- The same rectangle estimate for Liouville, with its own four-point rate. -/
theorem liouville_rectangles :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, BothRectangles.{v,w} K lambdaK n
      (C*(qK K:ℝ)^(-(lambdaRate 4 (Part41n6.rate 4/2))*n)) := by
  obtain ⟨C,hC,H⟩ := moving_liouville_exponential (K:=K) 4 (by decide)
  have hl (f : K[X]) : |lambdaK f|≤1 := by
    by_cases h : f=0 <;> simp [lambdaK,h,abs_pow]
  exact ⟨C,hC,eventually_both hl hC.le (lambdaRate_pos (by decide : 0<4) (half_pos (Part41n6.rate_pos 4))) H⟩

end SuperPolyChar2.Part44t
