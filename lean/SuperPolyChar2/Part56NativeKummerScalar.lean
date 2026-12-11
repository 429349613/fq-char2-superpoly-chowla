import SuperPolyChar2.Part56NativeKummerPrimitive
import Mathlib.FieldTheory.RatFunc.Basic

/-! # Projective scalar invariance for the native Kummer degree -/
namespace SuperPolyChar2.Part56NativeKummerScalar

open Polynomial Part56NativeKummerPrimitive
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [Algebra (RatFunc K) L]

/-- Primitivity here says that no first-degree or higher-degree prime
polynomial divides the entire triple. -/
def Primitive (v : Fin 3 → K[X]) : Prop :=
  ∀ p : K[X], Prime p → ¬∀ i, p ∣ v i

private theorem isUnit_of_dvd_primitive {v : Fin 3 → K[X]} (h : Primitive v)
    {M : K[X]} (M0 : M ≠ 0) (div : ∀ i, M∣v i) : IsUnit M := by
  by_contra n
  obtain ⟨P,pi,pd⟩ := WfDvdMonoid.exists_irreducible_factor n M0
  exact h P pi.prime (fun i => pd.trans (div i))

private theorem degree_units_mul (U a : K[X]) (h : IsUnit U) :
    (U*a).natDegree=a.natDegree := by
  by_cases a0 : a=0
  · simp [a0]
  · rw [natDegree_mul h.ne_zero a0,natDegree_eq_zero_of_isUnit h,zero_add]

/-- Clearing a reduced scalar in proportional primitive triples can
leave only constant units. In particular max-degree is invariant. -/
theorem degree_eq_of_primitive_cleared
    (f g : Fin 3 → K[X]) (hf : Primitive f) (hg : Primitive g)
    {U V : K[X]} (U0 : U≠0) (V0 : V≠0) (cop : IsCoprime U V)
    (eq : ∀ i, V*f i=U*g i) :
    tripleDegree f=tripleDegree g := by
  have Ud : ∀ i, U∣f i := fun i => cop.dvd_of_dvd_mul_left (eq i ▸ dvd_mul_right U (g i))
  have Vd : ∀ i, V∣g i := fun i => cop.symm.dvd_of_dvd_mul_left ((eq i).symm ▸ dvd_mul_right V (f i))
  have u := isUnit_of_dvd_primitive hf U0 Ud
  have v := isUnit_of_dvd_primitive hg V0 Vd
  have coord i : (f i).natDegree=(g i).natDegree := by
    rw [← degree_units_mul V _ v,eq,degree_units_mul U _ u]
  simp only [tripleDegree,coord]

/-- Projective scalar invariance over K(X), even when the polynomial
triples are compared after injection into a generic extension. This
version requires the displayed scalar to live in the base K(X). -/
theorem degree_eq_of_primitive_proportional
    (f g : Fin 3 → K[X]) (hf : Primitive f) (hg : Primitive g)
    (s : RatFunc K) (s0 : s≠0)
    (eq : ∀ i, algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) (f i)) =
      algebraMap (RatFunc K) L s *
        algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) (g i))) :
    tripleDegree f=tripleDegree g := by
  let E := algebraMap K[X] (RatFunc K)
  let I := algebraMap (RatFunc K) L
  have eqF (i) : E (f i) = s * E (g i) := by
    apply I.injective
    simpa only [map_mul] using eq i
  refine degree_eq_of_primitive_cleared f g hf hg
    (RatFunc.num_ne_zero s0) (RatFunc.denom_ne_zero s) (RatFunc.isCoprime_num_denom s) ?_
  intro i
  apply RatFunc.algebraMap_injective K
  change E (s.denom*f i)=E (s.num*g i)
  have d0 : E s.denom ≠ 0 := fun h => RatFunc.denom_ne_zero s (RatFunc.algebraMap_injective K (h.trans (map_zero E).symm))
  have H : E s.denom*s=E s.num := by
    calc _ = E s.denom * (E s.num / E s.denom) :=
           congrArg (fun x => E s.denom*x) (RatFunc.num_div_denom s).symm
         _ = _ := by field_simp
  rw [map_mul,map_mul,eqF,←mul_assoc,H]


/-- The scalar supplied by a projective identity may live in the
extension. Since both triples already descend to K(X), comparison
at a nonzero coordinate recovers a base scalar automatically. -/
theorem degree_eq_of_primitive_proportional_extension
    (f g : Fin 3 → K[X]) (hf : Primitive f) (hg : Primitive g)
    (s : L) (s0 : s≠0)
    (eq : ∀ i, algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) (f i)) =
      s * algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) (g i))) :
    tripleDegree f=tripleDegree g := by
  let E := algebraMap K[X] (RatFunc K)
  let I := algebraMap (RatFunc K) L
  have ex : ∃ i, g i ≠ 0 := by
    by_contra! h
    exact hg X prime_X (fun i => (h i) ▸ dvd_zero _)
  obtain ⟨i,gi⟩ := ex
  let w := E (f i)/E (g i)
  have d0 : I (E (g i)) ≠ 0 := fun h => gi
    (RatFunc.algebraMap_injective K (I.injective (h.trans (map_zero I).symm) |>.trans (map_zero E).symm))
  have F : I w=s := by
    unfold w
    rw [map_div₀ I,eq i,mul_div_cancel_right₀ _ d0]
  have w0 : w≠0 := fun h => s0 (by rw [←F,h,map_zero])
  apply degree_eq_of_primitive_proportional (L:=L) f g hf hg w w0
  intro j
  rw [show algebraMap (RatFunc K) L w=s from F]
  exact eq j


private theorem coprime_nonzero_pair {a b : K[X]} (h : IsCoprime a b) :
    a ≠ 0 ∨ b ≠ 0 := by
  by_contra! H
  obtain ⟨u,v,e⟩ := h
  simp [H.1,H.2] at e

/-- Exact native parallelogram closure once the four reduced x-pairs
of the two inputs and their sum/difference have been realized in the
common generic-point domain. The only identity assumed is the genuine
projective add/sub identity with a nonzero extension scalar; no
degree inequality or scalar-degree hypothesis is assumed. -/
theorem native_parallelogram_of_projective_identity [CharP K 2]
    (c : K) (hc : c ≠ 0) [(ordinaryCurve c).IsElliptic]
    (a b d e ap bp am bm : K[X])
    (h : IsCoprime a b) (j : IsCoprime d e)
    (hp : IsCoprime ap bp) (hm : IsCoprime am bm)
    (s : L) (s0 : s≠0)
    (eq : ∀ i,
       algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K)
         (output (ordinaryCurve c) (symPair a b d e) i)) =
       s * algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K)
         (symPair ap bp am bm i))) :
    pairDegree ap bp+pairDegree am bm=2*(pairDegree a b+pairDegree d e) := by
  have hf : Primitive (output (ordinaryCurve c) (symPair a b d e)) :=
    fun _ hx => output_symPair_no_common_prime _ _ _ _ _ h j hx
  have hg : Primitive (symPair ap bp am bm) :=
    fun _ hx => symPair_no_common_prime _ _ _ _ hp hm hx
  have H := degree_eq_of_primitive_proportional_extension _ _ hf hg s s0 eq
  rw [ordinary_output_degree c hc,
    symPair_degree a b d e (coprime_nonzero_pair h) (coprime_nonzero_pair j),
    symPair_degree ap bp am bm (coprime_nonzero_pair hp) (coprime_nonzero_pair hm)] at H
  exact H.symm

end SuperPolyChar2.Part56NativeKummerScalar
#print axioms SuperPolyChar2.Part56NativeKummerScalar.degree_eq_of_primitive_proportional
#print axioms SuperPolyChar2.Part56NativeKummerScalar.degree_eq_of_primitive_proportional_extension

#print axioms SuperPolyChar2.Part56NativeKummerScalar.native_parallelogram_of_projective_identity
