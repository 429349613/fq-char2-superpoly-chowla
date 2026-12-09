/-
Copyright (c) 2026 Changlong Du. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import SuperPolyChar2

/-!
# Axiom Verification for `SuperPolyChar2`

Verifies that all 12 headline theorems depend strictly on Lean's three standard axioms:
`[propext, Classical.choice, Quot.sound]`.
-/

-- Arbitrary-polynomial & super-polynomial Chowla cancellation over F_2[T] and F_{2^r}[T]
#print axioms SuperPolyChar2.Part32d.thm_arbitrary_poly_chowla_F2
#print axioms SuperPolyChar2.Part32d.thm_arbitrary_poly_chowla_Fq
#print axioms SuperPolyChar2.Part32d.thm_superpoly_chowla_F2
#print axioms SuperPolyChar2.Part32d.thm_superpoly_chowla_Fq

-- Frobenius rank-nullity obstruction & Chen Mobius identity
#print axioms SuperPolyChar2.FrobObstruction.thm_frob_rank_nullity_obstruction_F2
#print axioms SuperPolyChar2.FrobObstruction.thm_frob_rank_nullity_obstruction_Fq
#print axioms SuperPolyChar2.FrobObstruction.chen_mobius_identity_F2

-- Fixed-q=2 and general-F_{2^r}[T] shifted semiprime Chowla & uniform binary-Goldbach Mobius
#print axioms SuperPolyChar2.Part33c.thm_q2_shifted_semiprime_chowla
#print axioms SuperPolyChar2.Part33c.cor_q2_strip_zero_shift
#print axioms SuperPolyChar2.Part33c.thm_q2_binary_goldbach_mobius_uniform
#print axioms SuperPolyChar2.Part33c.thm_Fq_shifted_semiprime_chowla
#print axioms SuperPolyChar2.Part33c.thm_Fq_binary_goldbach_mobius_uniform
