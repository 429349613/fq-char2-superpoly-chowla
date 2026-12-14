import SuperPolyChar2.Part64AxisOneEndpoint
import SuperPolyChar2.Part64BrunAxisTransfer

/-! Actual Orientation 1 long axis in the Strong Binary Goldbach
Brun-seam interface, with no new source or distribution hypothesis. -/
namespace SuperPolyChar2.Part64
open Polynomial Filter
open scoped Topology

theorem goldbach_axisOneInner (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    GoldbachAxisOneInner K := by
  intro J hJ B
  obtain ⟨η,hη,N,hN⟩ := axisOne_source_uniform K hJ 2 B
  refine ⟨η,1,hη, eventually_atTop.mpr ⟨N,?_⟩⟩
  intro m hm H hH d e z hd hw hz α β L ξ hW
  exact hN m hm d e z hd hw hz H hH α β L ξ hW.1 hW.2.1 hW.2.2.1 hW.2.2.2

theorem goldbach_brun_one_actual (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    GoldbachBrunOnePower K :=
  goldbach_onePower_from_inner (goldbach_axisOneInner K)

end SuperPolyChar2.Part64
