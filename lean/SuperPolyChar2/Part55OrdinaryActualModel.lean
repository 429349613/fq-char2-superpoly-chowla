import SuperPolyChar2.Part55OrdinaryActualTables
import SuperPolyChar2.Part55OrdinaryMertensWindow

/-! # Exact reduced-class model of the ordinary RI coefficient tables -/
namespace SuperPolyChar2.Part55OrdinaryActualModel

open Finset Polynomial Part47e
open Part55OrdinaryRosser Part55OrdinaryRosserTable Part55OrdinaryRosserMass
open Part55OrdinaryProfile Part55SwitchSieveAssembly Part55SwitchProfile
open Part55OrdinaryActualTables Part55ChenThreshold
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

theorem model_identity (h : K[X]) (z D : ℕ) (b : Bool) :
    Part55OrdinaryProfile.localMass (support (places z h) D b) (coefficient (places z h) D b) =
      Part55OrdinaryRosserMass.localMass natDegree localDensity D 0 b (places z h) := by
  let P := places z h
  have nd := places_nodup z h
  have M p (hp : p∈P) : p.Monic := by
    have t := places_mem.mp hp
    rw [sievePlaces_filter] at t
    exact (mem_allPlaces.mp (mem_filter.mp t).1).1
  have I p (hp : p∈P) : Irreducible p := by
    have t := places_mem.mp hp
    rw [sievePlaces_filter] at t
    exact (mem_allPlaces.mp (mem_filter.mp t).1).2.1
  have inj := product_injective_on_sublists P nd I M
  have inj' : (↑(selected P D b) : Set (List K[X])).InjOn List.prod :=
    fun _ hL _ hT eq => inj (mem_filter.mp hL).1 (mem_filter.mp hT).1 eq
  have mass {L : List K[X]} (hl : L ∈ P.sublists'.toFinset) :
      (L.map localDensity).prod = (residueUnitCount L.prod:ℝ)⁻¹ := by
    have sub := List.mem_sublists'.mp (List.mem_toFinset.mp hl)
    have H : L.toFinset ⊆ sievePlaces z h := fun p hp => places_mem.mp (sub.subset (List.mem_toFinset.mp hp))
    have P := product_density H
    rw [List.prod_toFinset _ (sub.nodup nd)] at P
    have eq : divisor L.toFinset=L.prod := by simpa [divisor] using (List.prod_toFinset id (sub.nodup nd))
    rwa [eq] at P
  change (∑ m ∈ (selected P D b).image List.prod, coefficient P D b m / (residueUnitCount m:ℝ)) = _
  rw [sum_image inj']
  calc _ = ∑ L ∈ selected P D b, riCoeff natDegree D 0 b L*(L.map localDensity).prod := by
          apply sum_congr rfl
          intro L Lm
          rw [coeff_value P nd I M Lm,mass (mem_filter.mp Lm).1,div_eq_mul_inv]
       _ = _ := by
          unfold selected Part55OrdinaryRosserMass.localMass
          rw [sum_filter,←List.sum_toFinset _ (List.nodup_sublists'.mpr nd)]
          refine sum_congr rfl (fun L _ => ?_)
          by_cases ne : riCoeff natDegree D 0 b L ≠ 0
          · simp [ne]
          · have eq : riCoeff natDegree D 0 b L = 0 := not_not.mp ne
            simp [eq]

theorem euler_identity (h : K[X]) (z : ℕ) :
    euler localDensity (places z h) = localSieveProduct z h := by
  unfold euler localSieveProduct
  rw [←List.prod_toFinset _ (places_nodup z h)]
  have hP : (places z h).toFinset = sievePlaces z h := by
    ext p
    exact List.mem_toFinset.trans places_mem
  rw [hP]

end SuperPolyChar2.Part55OrdinaryActualModel

#print axioms SuperPolyChar2.Part55OrdinaryActualModel.model_identity
#print axioms SuperPolyChar2.Part55OrdinaryActualModel.euler_identity
