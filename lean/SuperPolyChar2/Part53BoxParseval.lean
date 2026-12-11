import SuperPolyChar2.Part53HayesBinary

/-! # Exact binary Parseval for the shift correlation outside retained modes -/
namespace SuperPolyChar2.Part53BoxParseval
open Finset Part53HayesBinary
open scoped Classical
noncomputable section
variable {n : ℕ}

def transform (f : Digits n→ℝ) (a : Digits n) : ℝ :=
  (∑ x,f x*walsh a x)/(Fintype.card (Digits n):ℝ)

def correlation (f g : Digits n→ℝ) (h : Digits n) : ℝ :=
  (∑ x,f x*g (x+h))/(Fintype.card (Digits n):ℝ)

def project (S : Finset (Digits n)) (f : Digits n→ℝ) (x : Digits n) : ℝ :=
  ∑ a∈S,transform f a*walsh a x

theorem walsh_symm (a x : Digits n) : walsh a x=walsh x a := by
  unfold walsh pairing
  simp only [mul_comm]

theorem transform_correlation (f g : Digits n→ℝ) (a : Digits n) :
    transform (correlation f g) a=transform f a*transform g a := by
  let q : ℝ := Fintype.card (Digits n)
  have qn : q≠0 := by dsimp [q]; exact_mod_cast Fintype.card_ne_zero
  have twice (x : Digits n) : x+x=0 := by
    ext i
    exact CharTwo.add_self_eq_zero (x i)
  have T (x : Digits n) :
      (∑ h,g (x+h)*walsh a h)=walsh a x*(∑ y,g y*walsh a y) := by
    rw [mul_sum]
    apply Fintype.sum_equiv (Equiv.addLeft x)
    intro h
    change g (x+h)*walsh a h = walsh a x*(g (x+h)*walsh a (x+h))
    have e : walsh a h=walsh a x*walsh a (x+h) := by
      rw [←right_add,←add_assoc,twice,zero_add]
    exact congrArg (fun z=>g (x+h)*z) e |>.trans (by ring)
  change ((∑ h,((∑ x,f x*g (x+h))/q)*walsh a h)/q) =
    ((∑ x,f x*walsh a x)/q)*((∑ y,g y*walsh a y)/q)
  field_simp [qn]
  simp only [←sum_div]
  field_simp [qn]
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [←mul_sum,T]

theorem transform_project (S : Finset (Digits n)) (f : Digits n→ℝ) (a : Digits n) :
    transform (project S f) a = if a∈S then transform f a else 0 := by
  unfold transform project
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [←mul_sum]
  have ort (b : Digits n) :
      (∑ x,walsh b x*walsh a x)=if b=a then (Fintype.card (Digits n):ℝ) else 0 := by
    simp_rw [walsh_symm b,walsh_symm a]
    exact orthogonal b a
  simp_rw [ort,mul_ite,mul_zero]
  rw [←sum_filter]
  have qn : (Fintype.card (Digits n):ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases h : a∈S
  · have e : S.filter (fun b=>b=a)={a} := by ext b; simp; intro hb; simpa [hb] using h
    rw [ite_eq_left h,e,sum_singleton]
    exact mul_div_cancel_right₀ _ qn
  · have e : S.filter (fun b=>b=a)=∅ := by ext b; simp; intro hb he; subst b; exact h hb
    simp [h,e]

theorem transform_sub (f g : Digits n→ℝ) (a : Digits n) :
    transform (fun x=>f x-g x) a=transform f a-transform g a := by
  unfold transform
  simp_rw [sub_mul,sum_sub_distrib,sub_div]

theorem parseval (f : Digits n→ℝ) :
    (∑ a,(transform f a)^2) = (∑ x,(f x)^2)/(Fintype.card (Digits n):ℝ) := by
  unfold transform
  simp only [div_pow,←sum_div]
  rw [Part53HayesParseval.real_parseval walsh f (Fintype.card (Digits n):ℝ) (by
    intro x y
    by_cases h : x=y
    · simpa only [h,ite_true] using orthogonal x y
    · simpa only [ite_eq_right h] using orthogonal x y)]
  have qn : (Fintype.card (Digits n):ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp [qn]

/-- Exact variance of the discarded Walsh mass of the normalized
binary shift correlation. The identification of retained modes
with a particular arithmetic bin projection is a separate step. -/
theorem offbox_variance (S : Finset (Digits n)) (f g : Digits n→ℝ) :
    (∑ h,(correlation f g h-project S (correlation f g) h)^2) /
      (Fintype.card (Digits n):ℝ) =
      ∑ a∈(univ : Finset (Digits n)) \ S, (transform f a*transform g a)^2 := by
  rw [←parseval]
  simp_rw [transform_sub,transform_project,transform_correlation]
  rw [show (univ : Finset (Digits n)) \ S = univ.filter (fun a=>a∉S) by ext a; simp, sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases h : a∈S <;> simp [h]

/-- Normalized average on a translate of an actual additive subgroup. -/
def average (H : AddSubgroup (Digits n)) (f : Digits n→ℝ) (x : Digits n) : ℝ :=
  (∑ h : H, f (x+(h:Digits n)))/(Fintype.card H:ℝ)

def retained (H : AddSubgroup (Digits n)) : Finset (Digits n) :=
  univ.filter (fun a=> ∀ h : H, walsh a h=1)

theorem transform_average (H : AddSubgroup (Digits n)) (f : Digits n→ℝ) (a : Digits n) :
    transform (average H f) a=if a∈retained H then transform f a else 0 := by
  let q : ℝ := Fintype.card (Digits n)
  let s : ℝ := Fintype.card H
  have qn : q≠0 := by dsimp [q]; exact_mod_cast Fintype.card_ne_zero
  have sn : s≠0 := by dsimp [s]; exact_mod_cast Fintype.card_ne_zero
  have sign (h : H) :
      (∑ x,f (x+(h:Digits n))*walsh a x)=walsh a h*(∑ y,f y*walsh a y) := by
    rw [mul_sum]
    apply Fintype.sum_equiv (Equiv.addRight (h:Digits n))
    intro x
    change f (x+(h:Digits n))*walsh a x=walsh a h*(f (x+(h:Digits n))*walsh a (x+(h:Digits n)))
    have twice : (h:Digits n)+h=0 := by
      ext i
      exact CharTwo.add_self_eq_zero ((h:Digits n) i)
    have eq : walsh a x=walsh a h*walsh a (x+(h:Digits n)) := by
      rw [←right_add,add_comm (h:Digits n) (x+(h:Digits n)),add_assoc,twice,add_zero]
    calc _ = f (x+(h:Digits n))*(walsh a h*walsh a (x+(h:Digits n))) :=
            congrArg (fun z=>f (x+(h:Digits n))*z) eq
      _ = _ := by ring
  have sumsign : (∑ h : H,walsh a h)=if a∈retained H then s else 0 := by
    by_cases hh : a∈retained H
    · have h1 := (mem_filter.mp hh).2
      simp [hh,h1,s]
    · rw [ite_eq_right hh]
      have hh' : ∃ h : H, walsh a h ≠ 1 := by
        by_contra! hn
        exact hh (mem_filter.mpr ⟨mem_univ _,hn⟩)
      obtain ⟨h,hn⟩ := hh'
      have eq : (∑ v : H,walsh a ((v+h: H):Digits n))=∑ v : H,walsh a v :=
        Fintype.sum_equiv (Equiv.addRight h) _ _ (fun _=>rfl)
      change (∑ v : H,walsh a ((v:Digits n)+(h:Digits n))) = _ at eq
      simp_rw [right_add,←sum_mul] at eq
      exact eq_zero_of_mul_eq_self_right hn eq
  have T : transform (average H f) a =
      ((∑ h : H,walsh a h)/s)*transform f a := by
    change ((∑ x,((∑ h : H,f (x+(h:Digits n)))/s)*walsh a x)/q) =
      ((∑ h : H,walsh a h)/s)*((∑ x,f x*walsh a x)/q)
    field_simp [qn,sn]
    simp only [←sum_div]
    field_simp [sn]
    simp only [sum_mul]
    rw [sum_comm]
    simp_rw [sign]
  rw [T,sumsign]
  by_cases hh : a∈retained H <;> simp [hh,sn]

/-- Actual subgroup-coset variance with the exact retained Fourier
set. One can take H to be the kernel of the residue/digit box map. -/
theorem average_offbox_variance (H : AddSubgroup (Digits n)) (f g : Digits n→ℝ) :
    (∑ h,(correlation f g h-average H (correlation f g) h)^2) /
      (Fintype.card (Digits n):ℝ) =
      ∑ a∈(univ : Finset (Digits n)) \ retained H, (transform f a*transform g a)^2 := by
  rw [←parseval]
  simp_rw [transform_sub,transform_average,transform_correlation]
  rw [show (univ : Finset (Digits n)) \ retained H = univ.filter (fun a=>a∉retained H) by ext a; simp, sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases h : a∈retained H <;> simp [h]

/-- For an actual additive box map, a mode is retained exactly when
its sign is constant on each fiber of the map. -/
theorem retained_ker_iff {V : Type*} [AddCommGroup V]
    (p : Digits n→+V) (a : Digits n) :
    a∈retained p.ker ↔ ∀ x y, p x=p y → walsh a x=walsh a y := by
  constructor
  · intro keep x y e
    have hz : x-y ∈ p.ker := by
      change p (x-y)=0
      rw [map_sub,e,sub_self]
    have he := (mem_filter.mp keep).2 ⟨x-y,hz⟩
    change walsh a (x-y)=1 at he
    calc
      walsh a x = walsh a ((x-y)+y) := by rw [sub_add_cancel]
      _ = walsh a y := by rw [right_add,he,one_mul]
  · intro fac
    refine mem_filter.mpr ⟨mem_univ _,fun h=>?_⟩
    have eq : p (h:Digits n)=p 0 := h.property.trans (map_zero p).symm
    rw [fac h 0 eq]
    simp [walsh,pairing,Char2Chowla.Part1.signZ2_zero]

/-- To prove a specific mode is in the box, supply its exact phase
factor through the residue/top-digit map. -/
theorem retained_of_factor {V : Type*} [AddCommGroup V]
    (p : Digits n→+V) (a : Digits n) (f : V→ℝ)
    (eq : ∀ x, walsh a x=f (p x)) : a∈retained p.ker := by
  apply (retained_ker_iff p a).mpr
  intro x y e
  rw [eq,eq,e]

end
end SuperPolyChar2.Part53BoxParseval
#print axioms SuperPolyChar2.Part53BoxParseval.offbox_variance
#print axioms SuperPolyChar2.Part53BoxParseval.average_offbox_variance
#print axioms SuperPolyChar2.Part53BoxParseval.retained_ker_iff

