import SuperPolyChar2.Part63CompactAxisPartition
import SuperPolyChar2.Part63CompactAxisBrunEnd
import SuperPolyChar2.Part63LowDiagonalPower

/-!
# Actual signed cofactor box, with the three estimates instantiated

The fifth-power low-diagonal estimate covers the small remainder. The
thin estimate is applied only to the subset left after removing the
long-axis region. No assumed μ estimate or auxiliary hypothesis occurs in
the conclusion.
-/
namespace SuperPolyChar2.Part63.S94Splice

theorem signedBox_actual (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    SignedBoxActualLimit K :=
  compact_axis_box_glue (compactLow_cell_power (K:=K) 5)
    (fun _ _ hδ hε => compact_axis_thin_smooth_uniform (K:=K) hδ hε)

end SuperPolyChar2.Part63.S94Splice
