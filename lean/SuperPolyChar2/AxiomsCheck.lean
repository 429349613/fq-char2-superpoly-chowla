/-
Copyright (c) 2026 Changlong Du. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import SuperPolyChar2

/-!
# Axiom Verification for `SuperPolyChar2`

Prints the axiom dependencies of the listed results across `Part32`–`Part40`
and `FrobRankNullityObstruction`. The expected axioms are `propext`,
`Classical.choice`, and `Quot.sound`.
-/

-- Part32: Arbitrary-polynomial & super-polynomial Mobius Chowla over F_2[T] and F_{2^r}[T]
#print axioms SuperPolyChar2.Part32d.thm_arbitrary_poly_chowla_F2
#print axioms SuperPolyChar2.Part32d.thm_arbitrary_poly_chowla_Fq
#print axioms SuperPolyChar2.Part32d.thm_superpoly_chowla_F2
#print axioms SuperPolyChar2.Part32d.thm_superpoly_chowla_Fq

-- FrobRankNullityObstruction: Frobenius rank-nullity obstruction & Chen-Mobius identity
#print axioms SuperPolyChar2.FrobObstruction.thm_frob_rank_nullity_obstruction_F2
#print axioms SuperPolyChar2.FrobObstruction.thm_frob_rank_nullity_obstruction_Fq
#print axioms SuperPolyChar2.FrobObstruction.chen_mobius_identity_F2

-- Part33: Fixed-q=2 and general-F_{2^r}[T] shifted semiprime Chowla & uniform binary-Goldbach Mobius
#print axioms SuperPolyChar2.Part33c.thm_q2_shifted_semiprime_chowla
#print axioms SuperPolyChar2.Part33c.cor_q2_strip_zero_shift
#print axioms SuperPolyChar2.Part33c.thm_q2_binary_goldbach_mobius_uniform
#print axioms SuperPolyChar2.Part33c.thm_Fq_shifted_semiprime_chowla
#print axioms SuperPolyChar2.Part33c.thm_Fq_binary_goldbach_mobius_uniform

-- Part34: Arbitrary-polynomial & super-polynomial Liouville lambda Chowla, single-lambda Walsh & U^2
#print axioms SuperPolyChar2.Part34.thm_arbitrary_poly_liouville_chowla_Fq
#print axioms SuperPolyChar2.Part34.thm_arbitrary_poly_liouville_chowla_F2
#print axioms SuperPolyChar2.Part34.thm_superpoly_liouville_chowla_Fq
#print axioms SuperPolyChar2.Part34.thm_superpoly_liouville_chowla_F2
#print axioms SuperPolyChar2.Part34.thm_arbitrary_poly_single_liouville_walsh_Fq
#print axioms SuperPolyChar2.Part34.thm_arbitrary_poly_single_liouville_walsh_F2
#print axioms SuperPolyChar2.Part34.thm_superpoly_single_liouville_walsh_Fq
#print axioms SuperPolyChar2.Part34.thm_superpoly_single_liouville_walsh_F2
#print axioms SuperPolyChar2.Part34.thm_superpoly_single_liouville_U2_Fq
#print axioms SuperPolyChar2.Part34.thm_superpoly_single_liouville_U2_F2

-- Part35: Uniform moving-shift super-polynomial Walsh L^infty, Gowers U^s, ANF Sarnak, GvN & Level-1 BDH
#print axioms SuperPolyChar2.Part35.thm_uniform_moving_shift_walsh_arbitrary_poly_Fq
#print axioms SuperPolyChar2.Part35.thm_uniform_moving_shift_walsh_poly_power_Fq
#print axioms SuperPolyChar2.Part35.thm_uniform_moving_shift_walsh_arbitrary_poly_F2
#print axioms SuperPolyChar2.Part35.thm_uniform_moving_shift_walsh_superpoly_Fq
#print axioms SuperPolyChar2.Part35.thm_uniform_moving_shift_walsh_superpoly_F2
#print axioms SuperPolyChar2.Part35.thm_arbitrary_poly_gowers_Us_Fq
#print axioms SuperPolyChar2.Part35.thm_superpoly_gowers_Us_Fq
#print axioms SuperPolyChar2.Part35.thm_arbitrary_poly_gowers_Us_F2
#print axioms SuperPolyChar2.Part35.thm_superpoly_gowers_Us_F2
#print axioms SuperPolyChar2.Part35.thm_arbitrary_poly_anf_sarnak_Fq
#print axioms SuperPolyChar2.Part35.thm_superpoly_anf_sarnak_Fq
#print axioms SuperPolyChar2.Part35.thm_arbitrary_poly_anf_sarnak_F2
#print axioms SuperPolyChar2.Part35.thm_superpoly_anf_sarnak_F2
#print axioms SuperPolyChar2.Part35.thm_arbitrary_poly_gvn_F2
#print axioms SuperPolyChar2.Part35.thm_superpoly_gvn_F2
#print axioms SuperPolyChar2.Part35.thm_arbitrary_poly_bdh_variance_Fq
#print axioms SuperPolyChar2.Part35.thm_superpoly_bdh_variance_Fq
#print axioms SuperPolyChar2.Part35.thm_superpoly_bdh_variance_F2
#print axioms SuperPolyChar2.Part35.thm_arbitrary_poly_bdh_asymptotic_single_Fq
#print axioms SuperPolyChar2.Part35.thm_superpoly_bdh_asymptotic_single_Fq
#print axioms SuperPolyChar2.Part35.thm_superpoly_bdh_asymptotic_single_F2
#print axioms SuperPolyChar2.Part35.cor_superpoly_bdh_ratio_single_Fq

-- Part36: K[T]/(P^2) conductor-squared barrier, sublinear B=o(n) general Type II & semiprime Liouville
#print axioms SuperPolyChar2.Part36a.liouville_frob_freeze_identity_Fq
#print axioms SuperPolyChar2.Part36a.mobius_frob_freeze_identity_Fq
#print axioms SuperPolyChar2.Part36a.thm_localPhase_not_periodic_mod_P
#print axioms SuperPolyChar2.Part36a.thm_localPhaseModP2_parseval_rms
#print axioms SuperPolyChar2.Part36a.subset_sum_third_half_partition
#print axioms SuperPolyChar2.Part36b.thm_general_typeII_mu_uniform_Fq
#print axioms SuperPolyChar2.Part36b.thm_general_typeII_lambda_uniform_Fq
#print axioms SuperPolyChar2.Part36b.cor_general_typeII_mu_movingN_Fq
#print axioms SuperPolyChar2.Part36b.cor_general_typeII_lambda_movingN_Fq
#print axioms SuperPolyChar2.Part36b.thm_general_typeII_mu_uniform_F2
#print axioms SuperPolyChar2.Part36b.thm_general_typeII_lambda_uniform_F2
#print axioms SuperPolyChar2.Part36c.thm_Fq_shifted_semiprime_liouville_chowla
#print axioms SuperPolyChar2.Part36c.cor_Fq_semiprime_liouville_2pt_chowla
#print axioms SuperPolyChar2.Part36c.thm_q2_shifted_semiprime_liouville_chowla
#print axioms SuperPolyChar2.Part36c.thm_Fq_binary_goldbach_liouville_uniform
#print axioms SuperPolyChar2.Part36c.thm_q2_binary_goldbach_liouville_uniform

#print axioms SuperPolyChar2.Part37.card_zero_bilinear_cross_axes_le_one
#print axioms SuperPolyChar2.Part37.semiprime_avg_le_of_bandwidth
#print axioms SuperPolyChar2.Part38.uniform_walsh_critical_eventually
#print axioms SuperPolyChar2.Part39h.chowla_sqrt_F2
#print axioms SuperPolyChar2.Part39n.moving_walsh_sqrt_F2
#print axioms SuperPolyChar2.Part39m.retained_pair_sqrt_F2
#print axioms SuperPolyChar2.Part39k.sqrt_gowers
#print axioms SuperPolyChar2.Part39k.sqrt_bdh_single
#print axioms SuperPolyChar2.Part38.liouville_critical_eventually
#print axioms SuperPolyChar2.Part37f.shifted_semiprime_linear_F2
#print axioms SuperPolyChar2.Part38b.critical_liouville_walsh
#print axioms SuperPolyChar2.Part38b.sqrt_liouville_walsh
#print axioms SuperPolyChar2.Part39q.bilinearMuOne_linear_F2
#print axioms SuperPolyChar2.Part39s.complexBilinearMuOne_linear_F2
#print axioms SuperPolyChar2.Part39r.shiftedPrimePair_log_to_linear
#print axioms SuperPolyChar2.Part39r.shiftedPrimePair_linear_example
#print axioms SuperPolyChar2.Part37f.shifted_semiprime_linear_Fq
#print axioms SuperPolyChar2.Part37i.shifted_semiprime_liouville_decay_Fq
#print axioms SuperPolyChar2.Part37j.almostPrime_one_sqrt_to_linear
#print axioms SuperPolyChar2.Part38c.weighted_low_degree_residual
#print axioms SuperPolyChar2.Part38c.box_root_necessary
#print axioms SuperPolyChar2.Part39t.complexBilinearMu_fixed_linear_bound
#print axioms SuperPolyChar2.Part39t.complexBilinearMu_fixed_linear_F2
#print axioms SuperPolyChar2.Part39v.movingPrimePair_sqrt_to_linear
#print axioms SuperPolyChar2.Part39w.complex_bilinear_liouville_one_linear_F2
#print axioms SuperPolyChar2.Part39x.movingLiouvillePrimePair_sqrt_to_linear
#print axioms SuperPolyChar2.Part37i.shifted_semiprime_liouville_sqrt_Fq
#print axioms SuperPolyChar2.Part39x.fullSpaceCorrK_uniform_moving_sqrt
#print axioms SuperPolyChar2.Part38.chowla_critical_Fq
#print axioms SuperPolyChar2.Part38.liouville_critical_Fq
#print axioms SuperPolyChar2.Part38.uniform_walsh_critical_Fq
#print axioms SuperPolyChar2.Part39k.critical_gowers
#print axioms SuperPolyChar2.Part39k.critical_anf
#print axioms SuperPolyChar2.Part39k.critical_gvn
#print axioms SuperPolyChar2.Part39k.critical_bdh_relative
#print axioms SuperPolyChar2.Part37m.moving_mu_almost
#print axioms SuperPolyChar2.Part37m.moving_lambda_almost
#print axioms SuperPolyChar2.Part39y.shifted_semiprime_mobius_superpoly_Fq
#print axioms SuperPolyChar2.Part39y.shifted_semiprime_liouville_superpoly_Fq
#print axioms SuperPolyChar2.Part39y.moving_semiprime_mobius_superpoly_Fq
#print axioms SuperPolyChar2.Part39y.moving_semiprime_liouville_superpoly_Fq
#print axioms SuperPolyChar2.Part40d.moving_mobius_typeII
#print axioms SuperPolyChar2.Part40d.moving_liouville_typeII
#print axioms SuperPolyChar2.Part40d.shifted_semiprime_sublinear_window
#print axioms SuperPolyChar2.Part40f.full_mobius_typeII
#print axioms SuperPolyChar2.Part40f.full_liouville_typeII
