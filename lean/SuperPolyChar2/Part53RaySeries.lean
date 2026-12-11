import SuperPolyChar2.Part53RayCount
import SuperPolyChar2.Part46l4FourierAP

/-! # Joint ray-character coefficients vanish above the conductor budget -/
namespace SuperPolyChar2.Part53RaySeries
open Polynomial Finset Char2Chowla.Part27a1
open Part53HayesUnits
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
local instance monicFintype (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n

abbrev Ray (M : K[X]) (k : ℕ) := (AdjoinRoot M)ˣ × (oneUnits (K:=K) k)

def point (M : K[X]) (k n : ℕ) (P : MonicDegK K n) : Option (Ray M k) :=
  if h : IsUnit (AdjoinRoot.mk M P.val) then some (h.unit,reverseUnit k P.property.1)
  else none

omit [Fintype K] in
private theorem mk_residue_iff {M a b : K[X]} (hm : M.Monic) :
    AdjoinRoot.mk M a=AdjoinRoot.mk M b ↔ a%ₘ M=b%ₘ M := by
  constructor
  · intro h
    exact modByMonic_eq_of_dvd_sub hm (AdjoinRoot.mk_eq_mk.mp h)
  · intro h
    have mod_eq (r : K[X]) : AdjoinRoot.mk M (r%ₘ M)=AdjoinRoot.mk M r :=
      AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub r M)
    rw [←mod_eq a,←mod_eq b,h]

theorem fibre {M : K[X]} (hm : M.Monic) {k n : ℕ} (size : M.natDegree+k≤n)
    (g : Ray M k) :
    ((univ : Finset (MonicDegK K n)).filter (fun P => point M k n P=some g)).card =
      qK K^(n-k-M.natDegree) := by
  obtain ⟨a,ha⟩ := AdjoinRoot.mk_surjective (g.1 : AdjoinRoot M)
  obtain ⟨u,hu⟩ := AdjoinRoot.mk_surjective
    (((g.2.val : (Trunc K k)ˣ):Trunc K k))
  let U := u%ₘ powerMod (K:=K) k
  have hm0 : (powerMod (K:=K) k).Monic := (monic_X (R:=K)).pow _
  have degree0 : (powerMod (K:=K) k).natDegree=k+1 := natDegree_X_pow _
  have mne : powerMod (K:=K) k≠1 := by
    intro h
    have E := congrArg natDegree h
    rw [degree0,natDegree_one] at E
    omega
  have Uk : U.natDegree≤k := by
    have H := natDegree_modByMonic_lt u hm0 mne
    rw [degree0] at H
    exact Nat.lt_succ_iff.mp H
  have Uv : AdjoinRoot.mk (powerMod (K:=K) k) U =
      (((g.2.val : (Trunc K k)ˣ):Trunc K k)) := by
    exact (AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub u _)).trans hu
  have Uone : U.coeff 0=1 := by
    rw [←constant_mk k,Uv]
    have h := g.2.property
    change Units.map (constant (K:=K) k).toMonoidHom g.2.val=1 at h
    exact congrArg Units.val h
  have E (P : MonicDegK K n) : point M k n P=some g ↔
      P.val%ₘ M=a%ₘ M ∧
      AdjoinRoot.mk (powerMod (K:=K) k) P.val.reverse=
        AdjoinRoot.mk (powerMod (K:=K) k) U := by
    by_cases h : IsUnit (AdjoinRoot.mk M P.val)
    · simp only [point,dite_eq_left h,Option.some.injEq]
      constructor
      · intro z
        have h1 := congrArg (fun p : Ray M k => ((p.1 : (AdjoinRoot M)ˣ):AdjoinRoot M)) z
        dsimp at h1
        rw [←ha] at h1
        have h2 := congrArg (fun p : Ray M k => (((p.2.val : (Trunc K k)ˣ):Trunc K k))) z
        change (((reverseUnit k P.property.1).val : (Trunc K k)ˣ):Trunc K k)=_ at h2
        rw [reverseUnit_coe,←Uv] at h2
        exact ⟨(mk_residue_iff hm).mp h1,h2⟩
      · rintro ⟨hp₁,hp₂⟩
        apply Prod.ext
        · apply Units.ext
          rw [h.unit_spec,←ha]
          exact (mk_residue_iff hm).mpr hp₁
        · apply Subtype.ext
          apply Units.ext
          change (((reverseUnit k P.property.1).val : (Trunc K k)ˣ):Trunc K k)=_
          rw [reverseUnit_coe,←Uv]
          exact hp₂
    · simp only [point,dite_eq_right h,reduceCtorEq,false_iff]
      intro H
      have hh := (mk_residue_iff hm).mpr H.1
      exact h (hh.trans ha ▸ g.1.isUnit)
  simp_rw [E]
  exact Part53RayCount.class_count hm size U Uk Uone a

/-- Nonprincipal coefficients of the monic ray series vanish in the
exact conductor range; no prime counting is used in this statement. -/
theorem coefficient_zero {M : K[X]} (hm : M.Monic) {k n : ℕ}
    (size : M.natDegree+k≤n) (chi : Ray M k →* ℂ)
    (nonprincipal : ∃ g,chi g≠1) :
    (∑ P : MonicDegK K n, (point M k n P).elim 0 chi)=0 := by
  classical
  let : Fintype (AdjoinRoot M) := Part46l4.residueFintype hm
  let : Fintype (Trunc K k) := Part46l4.residueFintype ((monic_X (R:=K)).pow _)
  let : Fintype (Ray M k) := Fintype.ofFinite _
  let i := point M k n
  let f (z : Option (Ray M k)) : ℂ := z.elim 0 chi
  change (∑ P : MonicDegK K n,f (i P))=0
  rw [←Finset.sum_fiberwise (univ : Finset (MonicDegK K n)) i (fun P => f (i P))]
  have E (z : Option (Ray M k)) :
      (∑ t∈(univ : Finset (MonicDegK K n)).filter (fun P => i P=z), f (i t)) =
      ((((univ : Finset (MonicDegK K n)).filter (fun P => i P=z)).card:ℕ):ℂ)*f z := by
    rw [sum_congr rfl (fun P h => congrArg f (mem_filter.mp h).2),sum_const,nsmul_eq_mul]
  simp only [E]
  rw [Fintype.sum_option]
  simp only [f,i,Option.elim_none,mul_zero,zero_add,Option.elim_some]
  simp_rw [fibre hm size]
  rw [←mul_sum]
  obtain ⟨g,hg⟩ := nonprincipal
  have z := Part53ConductorFilter.translation_vanish (fun x => chi x) g (chi g) hg
    (fun x => by rw [map_mul,mul_comm])
  rw [z,mul_zero]

end
end SuperPolyChar2.Part53RaySeries
#print axioms SuperPolyChar2.Part53RaySeries.fibre
#print axioms SuperPolyChar2.Part53RaySeries.coefficient_zero

