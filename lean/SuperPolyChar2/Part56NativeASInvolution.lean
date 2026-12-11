import SuperPolyChar2.Part56NativeASField

/-! # Conjugation and its fixed field in the generic AS quadratic extension -/
namespace SuperPolyChar2.Part56NativeASInvolution
open Polynomial Part56NativeASField
noncomputable section
variable {K : Type*} [Field K]

abbrev ordinate (c : K) : Extension c := AdjoinRoot.root (poly c)

theorem span_two (c : K) (v : Extension c) : ∃ a b : RatFunc K,
    v = algebraMap (RatFunc K) (Extension c) a +
      algebraMap (RatFunc K) (Extension c) b * ordinate c := by
  let P := AdjoinRoot.powerBasis (poly_irreducible c).ne_zero
  have hd : P.dim = 2 := poly_degree c
  let B := P.basis.reindex (finCongr hd)
  have H := B.sum_repr v
  rw [Fin.sum_univ_two] at H
  have B0 : B 0 = 1 := by
    simp only [B, Module.Basis.reindex_apply]
    change P.basis ((finCongr hd).symm 0) = 1
    rw [P.basis_eq_pow]
    simp
  have B1 : B 1 = ordinate c := by
    simp only [B, Module.Basis.reindex_apply]
    change P.basis ((finCongr hd).symm 1) = ordinate c
    rw [P.basis_eq_pow]
    simp [P]
  exact ⟨B.repr v 0, B.repr v 1, by simpa [B0,B1,Algebra.smul_def] using H.symm⟩

section Binary
variable [CharP K 2]

instance (c : K) : CharP (Extension c) 2 :=
  charP_of_injective_algebraMap (algebraMap (RatFunc K) (Extension c)).injective 2

private theorem twice_one (c : K) : (1 : Extension c)+1=0 := by
  simpa only [Nat.cast_ofNat,one_add_one_eq_two] using
    (CharP.cast_eq_zero (Extension c) 2 : ((2 : ℕ) : Extension c) = 0)

private theorem shifted_root (c : K) :
    (poly c).eval₂ (Algebra.ofId (RatFunc K) (Extension c)) (ordinate c+1) = 0 := by
  have o := root_relation c
  dsimp only at o
  conv => enter [1,3]; rw [poly]
  simp only [eval₂_sub,eval₂_add,eval₂_pow,eval₂_X,eval₂_C]
  change (ordinate c+1)^2+(ordinate c+1)-algebraMap (RatFunc K) (Extension c) (rhs c)=0
  linear_combination o + (ordinate c+1)*twice_one c

def conjHom (c : K) : Extension c →ₐ[RatFunc K] Extension c :=
  AdjoinRoot.liftAlgHom (poly c) (Algebra.ofId (RatFunc K) (Extension c))
    (ordinate c+1) (shifted_root c)

@[simp] theorem conjHom_ordinate (c : K) : conjHom c (ordinate c) = ordinate c+1 := by
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

theorem conjHom_sq (c : K) :
    (conjHom c).comp (conjHom c) = AlgHom.id (RatFunc K) (Extension c) := by
  apply AdjoinRoot.algHom_ext
  change (conjHom c) ((conjHom c) (ordinate c)) = ordinate c
  rw [conjHom_ordinate,map_add,conjHom_ordinate,map_one,add_assoc,twice_one,add_zero]

def conjugation (c : K) : Extension c ≃ₐ[RatFunc K] Extension c :=
  AlgEquiv.ofAlgHom (conjHom c) (conjHom c) (conjHom_sq c) (conjHom_sq c)

@[simp] theorem conjugation_ordinate (c : K) : conjugation c (ordinate c) = ordinate c+1 :=
  conjHom_ordinate c

theorem conjugation_fixed_iff (c : K) (v : Extension c) :
    conjugation c v = v ↔ ∃ a : RatFunc K, algebraMap (RatFunc K) (Extension c) a = v := by
  constructor
  · intro H
    obtain ⟨a,b,hv⟩ := span_two c v
    let A := algebraMap (RatFunc K) (Extension c) a
    let B := algebraMap (RatFunc K) (Extension c) b
    change v = A+B*ordinate c at hv
    rw [hv,map_add,map_mul,conjugation_ordinate] at H
    have hA : conjugation c A = A := (conjugation c).commutes a
    have hB : conjugation c B = B := (conjugation c).commutes b
    rw [hA,hB] at H
    have zer : B = 0 := by linear_combination H
    exact ⟨a,by simpa only [zer,zero_mul,add_zero] using hv.symm⟩
  · rintro ⟨a,rfl⟩
    exact (conjugation c).commutes a

end Binary
end
end SuperPolyChar2.Part56NativeASInvolution
#print axioms SuperPolyChar2.Part56NativeASInvolution.conjugation_ordinate
#print axioms SuperPolyChar2.Part56NativeASInvolution.conjugation_fixed_iff



