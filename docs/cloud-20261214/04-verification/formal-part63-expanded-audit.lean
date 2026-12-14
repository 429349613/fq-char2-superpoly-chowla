import SuperPolyChar2.Part63AxisDeterminant
import SuperPolyChar2.Part63AxisFibers
import SuperPolyChar2.Part63BucketMoment
import SuperPolyChar2.Part63CollarAlgebra
import SuperPolyChar2.Part63ConductorCongruence
import SuperPolyChar2.Part63ConductorLeading
import SuperPolyChar2.Part63EulerRelative
import SuperPolyChar2.Part63EulerSummation
import SuperPolyChar2.Part63EvenFieldUnit
import SuperPolyChar2.Part63FiniteOrthogonality
import SuperPolyChar2.Part63FourthHolder
import SuperPolyChar2.Part63GateTail
import SuperPolyChar2.Part63HayesFromMoments
import SuperPolyChar2.Part63HayesPrimeInput
import SuperPolyChar2.Part63HayesSplitFiber
import SuperPolyChar2.Part63LimitAssembly
import SuperPolyChar2.Part63LongAxisBudget
import SuperPolyChar2.Part63MovingReflection
import SuperPolyChar2.Part63OneSidedMoments
import SuperPolyChar2.Part63OneSidedRadius
import SuperPolyChar2.Part63RatioMultiplicity
import SuperPolyChar2.Part63RayLabelRecovery
import SuperPolyChar2.Part63RayPlancherel
import SuperPolyChar2.Part63RayResidual
import SuperPolyChar2.Part63ReciprocalAlgebra
import SuperPolyChar2.Part63ResidueTrace
import SuperPolyChar2.Part63TraceDual
import SuperPolyChar2.Part63WitnessDegrees
import SuperPolyChar2.Part63WitnessVariance
#print axioms SuperPolyChar2.Part63.axis_eq_of_axisD_eq
#print axioms SuperPolyChar2.Part63.axisD_reconstruction
#print axioms SuperPolyChar2.Part63.axisD_pair_injective_of_det
#print axioms SuperPolyChar2.Part63.axisD_pair_injective
#print axioms SuperPolyChar2.Part63.axisD_fiber_iff
#print axioms SuperPolyChar2.Part63.axisD_pair_translate
#print axioms SuperPolyChar2.Part63.axis_shift_mem_degreeLT
#print axioms SuperPolyChar2.Part63.axisD_monic_fiber_iff
#print axioms SuperPolyChar2.Part63.axisD_matched_product
#print axioms SuperPolyChar2.Part63.axisD_matched_covariance
#print axioms SuperPolyChar2.Part63.axisD_matched_row_equiv
#print axioms SuperPolyChar2.Part63.axisD_matched_projections
#print axioms SuperPolyChar2.Part63.second_moment_le_of_bucket_card
#print axioms SuperPolyChar2.Part63.halfWeight
#print axioms SuperPolyChar2.Part63.halfWeight_sub_reflect
#print axioms SuperPolyChar2.Part63.sum_halfWeight_complement
#print axioms SuperPolyChar2.Part63.affineDiff
#print axioms SuperPolyChar2.Part63.signedCube
#print axioms SuperPolyChar2.Part63.signedCube_zero
#print axioms SuperPolyChar2.Part63.signedCube_affine
#print axioms SuperPolyChar2.Part63.longConductor
#print axioms SuperPolyChar2.Part63.longConductor_eq_axisD
#print axioms SuperPolyChar2.Part63.longConductor_congr
#print axioms SuperPolyChar2.Part63.longConductor_coprime
#print axioms SuperPolyChar2.Part63.longConductor_ratio
#print axioms SuperPolyChar2.Part63.longConductor_shared_dvd
#print axioms SuperPolyChar2.Part63.longConductor_offdiag_ne
#print axioms SuperPolyChar2.Part63.lowConductor_shared_dvd
#print axioms SuperPolyChar2.Part63.lowConductor_det_sq
#print axioms SuperPolyChar2.Part63.lowConductor_det_ne
#print axioms SuperPolyChar2.Part63.longConductor_multiplicity_le
#print axioms SuperPolyChar2.Part63.odd_conductor_survives
#print axioms SuperPolyChar2.Part63.moving_intercept_conductor
#print axioms SuperPolyChar2.Part63.EulerRelative.survive
#print axioms SuperPolyChar2.Part63.EulerRelative.sigma
#print axioms SuperPolyChar2.Part63.EulerRelative.allowed
#print axioms SuperPolyChar2.Part63.EulerRelative.survive_count
#print axioms SuperPolyChar2.Part63.EulerRelative.survive_eq
#print axioms SuperPolyChar2.Part63.EulerRelative.survive_pos_iff
#print axioms SuperPolyChar2.Part63.EulerRelative.sigma_pos
#print axioms SuperPolyChar2.Part63.EulerRelative.loss
#print axioms SuperPolyChar2.Part63.EulerRelative.loss_nonneg
#print axioms SuperPolyChar2.Part63.EulerRelative.loss_lt_one
#print axioms SuperPolyChar2.Part63.EulerRelative.one_sub_loss_le
#print axioms SuperPolyChar2.Part63.EulerRelative.prod_survive
#print axioms SuperPolyChar2.Part63.EulerRelative.prod_sigma_lower
#print axioms SuperPolyChar2.Part63.EulerRelative.prod_sigma_le_of_complement
#print axioms SuperPolyChar2.Part63.EulerRelative.prod_sigma_le_of_loss
#print axioms SuperPolyChar2.Part63.EulerRelative.prod_relax_le_two
#print axioms SuperPolyChar2.Part63.EulerRelative.size
#print axioms SuperPolyChar2.Part63.EulerRelative.loss_sum_le
#print axioms SuperPolyChar2.Part63.EulerRelative.hit_at_two
#print axioms SuperPolyChar2.Part63.EulerRelative.allowed_of_irreducible
#print axioms SuperPolyChar2.Part63.EulerRelative.prod_sigma_ge_ninth
#print axioms SuperPolyChar2.Part63.EulerRelative.prod_sigma_le_nine
#print axioms SuperPolyChar2.Part63.EulerRelative.prod_survive_le_nine
#print axioms SuperPolyChar2.Part63.EulerRelative.prod_relaxed_survive_le
#print axioms SuperPolyChar2.Part63.EulerRelative.bump
#print axioms SuperPolyChar2.Part63.EulerRelative.bump_nonneg
#print axioms SuperPolyChar2.Part63.EulerRelative.survive_add_bump
#print axioms SuperPolyChar2.Part63.EulerRelative.sum_bump_le
#print axioms SuperPolyChar2.Part63.EulerRelative.prod_moving_sieve_le
#print axioms SuperPolyChar2.Part63.EulerSummation.coeff
#print axioms SuperPolyChar2.Part63.EulerSummation.diff
#print axioms SuperPolyChar2.Part63.EulerSummation.sum_with_boundary
#print axioms SuperPolyChar2.Part63.EulerSummation.sum_identity
#print axioms SuperPolyChar2.Part63.EulerSummation.cut
#print axioms SuperPolyChar2.Part63.EulerSummation.cut_terminal
#print axioms SuperPolyChar2.Part63.EulerSummation.diff_cut_of_lt
#print axioms SuperPolyChar2.Part63.EulerSummation.diff_cut_last
#print axioms SuperPolyChar2.Part63.EulerSummation.diff_cut_of_gt
#print axioms SuperPolyChar2.Part63.EulerSummation.diff_cut_bounds
#print axioms SuperPolyChar2.Part63.EulerSummation.sum_half
#print axioms SuperPolyChar2.Part63.EulerSummation.sum_cut_tail
#print axioms SuperPolyChar2.Part63.exists_linear_eval_pair
#print axioms SuperPolyChar2.Part63.two_root_unit_iff
#print axioms SuperPolyChar2.Part63.two_channel_crt
#print axioms SuperPolyChar2.Part63.dvd_mul_sub_iff_dvd_sub_inv
#print axioms SuperPolyChar2.Part63.linearClassesEquiv
#print axioms SuperPolyChar2.Part63.unit_class_pair_count
#print axioms SuperPolyChar2.Part63.fixed_shift_unit_iff
#print axioms SuperPolyChar2.Part63.fixed_shift_unit_invariant
#print axioms SuperPolyChar2.Part63.additive_translate_zero
#print axioms SuperPolyChar2.Part63.residueFTPhase
#print axioms SuperPolyChar2.Part63.residue_phase_add
#print axioms SuperPolyChar2.Part63.residueFTCharacter
#print axioms SuperPolyChar2.Part63.residue_character_nontrivial
#print axioms SuperPolyChar2.Part63.residue_trace_orthogonality
#print axioms SuperPolyChar2.Part63.residue_trace_difference
#print axioms SuperPolyChar2.Part63.residue_trace_fourth_moment
#print axioms SuperPolyChar2.Part63.binaryTraceChar
#print axioms SuperPolyChar2.Part63.binary_trace_nontrivial
#print axioms SuperPolyChar2.Part63.binary_trace_orthogonality
#print axioms SuperPolyChar2.Part63.reciprocal_fourth_moment_le
#print axioms SuperPolyChar2.Part63.reciprocal_bilinear_fourth_le
#print axioms SuperPolyChar2.Part63.reciprocal_bilinear_sum_le
#print axioms SuperPolyChar2.Part63.sum_fourth_le_card_cube_mul_sum_fourth
#print axioms SuperPolyChar2.Part63.norm_sum_mul_fourth_le
#print axioms SuperPolyChar2.Part63.norm_sum_mul_fourth_le_of_injOn
#print axioms SuperPolyChar2.Part63.complex_sum_mul_fourth_le
#print axioms SuperPolyChar2.Part63.abs_sum_mul_fourth_le
#print axioms SuperPolyChar2.Part63.abs_sum_mul_fourth_le_of_energy
#print axioms SuperPolyChar2.Part63.reciprocal_outer_fourth_le
#print axioms SuperPolyChar2.Part63.reciprocal_moduli_fourth_le
#print axioms SuperPolyChar2.Part63.high_divisor_gate_card
#print axioms SuperPolyChar2.Part63.HayesOneSidedMoments
#print axioms SuperPolyChar2.Part63.HayesOneSidedMoments.toSqrtRoots
#print axioms SuperPolyChar2.Part63.HayesSqrtRoots
#print axioms SuperPolyChar2.Part63.hayes_degree_lt
#print axioms SuperPolyChar2.Part63.HayesSqrtRoots.factor_bound
#print axioms SuperPolyChar2.Part63.HayesSqrtRoots.trace_bound
#print axioms SuperPolyChar2.Part63.hayes_dirichlet_polynomial
#print axioms SuperPolyChar2.Part63.HayesSqrtRoots.toWeil1948Inputs
#print axioms SuperPolyChar2.Part63.HayesSqrtRoots.prime_bound_basic
#print axioms SuperPolyChar2.Part63.hayes_proper_power_bound
#print axioms SuperPolyChar2.Part63.HayesSqrtRoots.prime_bound
#print axioms SuperPolyChar2.Part63.hayes_deleted_prime_bound
#print axioms SuperPolyChar2.Part63.HayesSqrtRoots.sifted_prime_bound
#print axioms SuperPolyChar2.Part63.asHayesRay
#print axioms SuperPolyChar2.Part63.asHayesRay_nonprincipal
#print axioms SuperPolyChar2.Part63.hayesWitness
#print axioms SuperPolyChar2.Part63.HayesSqrtRoots.witness_bound
#print axioms SuperPolyChar2.Part63.HayesSqrtRoots.witness_bessel
#print axioms SuperPolyChar2.Part63.SplitFiberData
#print axioms SuperPolyChar2.Part63.SplitFiberData.trace_le
#print axioms SuperPolyChar2.Part63.HayesSplitFiberInput
#print axioms SuperPolyChar2.Part63.HayesSplitFiberInput.toOneSidedMoments
#print axioms SuperPolyChar2.Part63.HayesSplitFiberInput.toSqrtRoots
#print axioms SuperPolyChar2.Part63.tendsto_of_compact_collar
#print axioms SuperPolyChar2.Part63.uniform_of_compact_collar
#print axioms SuperPolyChar2.Part63.uniform_count_positive
#print axioms SuperPolyChar2.Part63.exists_axis_with_slack
#print axioms SuperPolyChar2.Part63.bessel_exponent_after_multiplicity
#print axioms SuperPolyChar2.Part63.bessel_exponent_negative
#print axioms SuperPolyChar2.Part63.shift_unit_self
#print axioms SuperPolyChar2.Part63.monicMovingShift
#print axioms SuperPolyChar2.Part63.gated_moving_bracket_comm
#print axioms SuperPolyChar2.Part63.fiber_weighted_upper
#print axioms SuperPolyChar2.Part63.seqAvg
#print axioms SuperPolyChar2.Part63.seqAvg_mono
#print axioms SuperPolyChar2.Part63.seqAvg_mul
#print axioms SuperPolyChar2.Part63.seqAvg_add
#print axioms SuperPolyChar2.Part63.seqAvg_sub
#print axioms SuperPolyChar2.Part63.no_positive_square_mean_of_one_sided
#print axioms SuperPolyChar2.Part63.reciprocal_bound_of_real_moments
#print axioms SuperPolyChar2.Part63.reciprocal_bound_of_progression_moments
#print axioms SuperPolyChar2.Part63.det_eq_pair_eq
#print axioms SuperPolyChar2.Part63.quotient_natDegree_lt
#print axioms SuperPolyChar2.Part63.RatioWithQuotient
#print axioms SuperPolyChar2.Part63.ratio_multiplicity_le
#print axioms SuperPolyChar2.Part63.axisRayData
#print axioms SuperPolyChar2.Part63.axisRayData_eq_iff
#print axioms SuperPolyChar2.Part63.longConductor_coset_of_ray
#print axioms SuperPolyChar2.Part63.RayAxis
#print axioms SuperPolyChar2.Part63.rayAxis_fst_injective
#print axioms SuperPolyChar2.Part63.RayLabel
#print axioms SuperPolyChar2.Part63.rayLabel_rows
#print axioms SuperPolyChar2.Part63.rayLabel_bucket_card_le
#print axioms SuperPolyChar2.Part63.rayLabel_bessel
#print axioms SuperPolyChar2.Part63.RayChar
#print axioms SuperPolyChar2.Part63.charVal
#print axioms SuperPolyChar2.Part63.sum_charVal
#print axioms SuperPolyChar2.Part63.sum_charVal_pair
#print axioms SuperPolyChar2.Part63.ray_bilinear_plancherel
#print axioms SuperPolyChar2.Part63.norm_charVal
#print axioms SuperPolyChar2.Part63.conj_charVal_eq
#print axioms SuperPolyChar2.Part63.ray_plancherel
#print axioms SuperPolyChar2.Part63.ray_bucket_bessel
#print axioms SuperPolyChar2.Part63.ResidualRay
#print axioms SuperPolyChar2.Part63.ResidualMonic
#print axioms SuperPolyChar2.Part63.residualPoint
#print axioms SuperPolyChar2.Part63.residual_point_injective
#print axioms SuperPolyChar2.Part63.residual_complete_fibre
#print axioms SuperPolyChar2.Part63.residualSum
#print axioms SuperPolyChar2.Part63.residual_complete_formula
#print axioms SuperPolyChar2.Part63.residual_complete_nonprincipal
#print axioms SuperPolyChar2.Part63.ray_short_bessel
#print axioms SuperPolyChar2.Part63.residual_monic_count_le
#print axioms SuperPolyChar2.Part63.residual_energy_le
#print axioms SuperPolyChar2.Part63.residual_bucket_bessel
#print axioms SuperPolyChar2.Part63.residual_bucket_normalized
#print axioms SuperPolyChar2.Part63.reciprocalNumerator
#print axioms SuperPolyChar2.Part63.reciprocal_clear_modulus
#print axioms SuperPolyChar2.Part63.reciprocal_factor_square
#print axioms SuperPolyChar2.Part63.reciprocal_restore_modulus
#print axioms SuperPolyChar2.Part63.reciprocal_diagonal_iff
#print axioms SuperPolyChar2.Part63.reciprocal_square_code_injective
#print axioms SuperPolyChar2.Part63.reciprocalDivisorCount
#print axioms SuperPolyChar2.Part63.reciprocal_divisors_finite
#print axioms SuperPolyChar2.Part63.reciprocal_nonzero_support_le
#print axioms SuperPolyChar2.Part63.reciprocal_zero_fibre_le
#print axioms SuperPolyChar2.Part63.reciprocal_numerator_natDegree_le
#print axioms SuperPolyChar2.Part63.reciprocalIncidences
#print axioms SuperPolyChar2.Part63.reciprocal_incidences_le
#print axioms SuperPolyChar2.Part63.reciprocal_box_finite
#print axioms SuperPolyChar2.Part63.reciprocalDivisorMaximum
#print axioms SuperPolyChar2.Part63.reciprocal_count_le_maximum
#print axioms SuperPolyChar2.Part63.reciprocalInverseEnergy
#print axioms SuperPolyChar2.Part63.reciprocal_energy_le_incidences
#print axioms SuperPolyChar2.Part63.reciprocal_inverse_energy_sum_le
#print axioms SuperPolyChar2.Part63.reciprocal_reduced_energy_sum_le
#print axioms SuperPolyChar2.Part63.reciprocal_corner_budget
#print axioms SuperPolyChar2.Part63.reciprocal_count_le_monic
#print axioms SuperPolyChar2.Part63.reciprocal_maximum_le_of_forall
#print axioms SuperPolyChar2.Part63.reciprocal_short_inverse_injective
#print axioms SuperPolyChar2.Part63.residue_trace_detects
#print axioms SuperPolyChar2.Part63.exists_trace_mul_eq_one
#print axioms SuperPolyChar2.Part63.trace_pairing_coeff_injective
#print axioms SuperPolyChar2.Part63.witnessDegree
#print axioms SuperPolyChar2.Part63.witnessDegree_strictMono
#print axioms SuperPolyChar2.Part63.witnessDegree_sum
#print axioms SuperPolyChar2.Part63.witnessDegree_window
#print axioms SuperPolyChar2.Part63.witnessDegree_centered
#print axioms SuperPolyChar2.Part63.exists_longAxis_witnessDegrees
#print axioms SuperPolyChar2.Part63.witnessDegree_scaled_deviation
#print axioms SuperPolyChar2.Part63.longAxis_witnessDegrees_of_budget
#print axioms SuperPolyChar2.Part63.axisWitness
#print axioms SuperPolyChar2.Part63.axisWitness_sub_one
#print axioms SuperPolyChar2.Part63.axisWitness_variance
#print axioms SuperPolyChar2.Part63.axisWitness_insert_sq_le
#print axioms SuperPolyChar2.Part63.axis_covariance_of_product_fibers
#print axioms SuperPolyChar2.Part63.axis_offdiag_swap
#print axioms SuperPolyChar2.Part63.axisWitness_variance_le_fiber
#print axioms SuperPolyChar2.Part63.axis_covariance_zero_of_fiber_mean
