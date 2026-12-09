/-
Copyright (c) 2026 Changlong Du. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import SuperPolyChar2

/-!
# Axiom Verification for `SuperPolyChar2`

Verifies that all headline theorems across `Part32`–`Part36` and `FrobRankNullityObstruction`
depend strictly on Lean's three standard axioms: `[propext, Classical.choice, Quot.sound]`.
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
