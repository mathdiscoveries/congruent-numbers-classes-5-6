/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import CongruentNumbers

/-!
# Axiom Verification Audit for `CongruentNumbers`

Prints the Lean 4 kernel axioms used by each explicitly listed public theorem, lemma, proposition,
and corollary in `CongruentNumbers` (including `CongruentNumbers.Sanity`).
Compiler-generated auxiliary theorems (such as `*.eq_1`, `*.eq_def`, `*.congr_simp`)
are not separately queried. A clean audit
must show ONLY Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) —
NEVER `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.
-/

-- Core theory, elliptic curve existence equivalence, and Fermat's descent (Defs.lean)
#print axioms CongruentNumbers.not_isCongruent_zero
#print axioms CongruentNumbers.rat_sq_ne_two
#print axioms CongruentNumbers.rat_pythagorean_legs_ne
#print axioms CongruentNumbers.congruent_iff_three_squares_ap
#print axioms CongruentNumbers.triangleToDoublingPoint_onCurve
#print axioms CongruentNumbers.triangleToCurvePoint_onCurve
#print axioms CongruentNumbers.curvePointToTriangle_valid
#print axioms CongruentNumbers.congruent_iff_elliptic_point
#print axioms CongruentNumbers.two_torsion_classification
#print axioms CongruentNumbers.isCongruent_mul_sq_iff
#print axioms CongruentNumbers.not_isCongruent_one
#print axioms CongruentNumbers.not_isCongruent_two

-- Verified triangle checker, Pratt primality, and T9a record witnesses (CertChecker.lean)
#print axioms CongruentNumbers.checkTriangleCert_sides_valid
#print axioms CongruentNumbers.checkTriangleCert_sound
#print axioms CongruentNumbers.checkTriangleCert_curvePoint
#print axioms CongruentNumbers.checkTriangleCert_elliptic
#print axioms CongruentNumbers.checkTriangleCert_threeSquaresAP
#print axioms CongruentNumbers.checkTriangleCertList_sound
#print axioms CongruentNumbers.checkTriangleCertList_elliptic
#print axioms CongruentNumbers.modPowAux_eq
#print axioms CongruentNumbers.modPowFuel_eq
#print axioms CongruentNumbers.modPow_eq
#print axioms CongruentNumbers.prime_of_pratt
#print axioms CongruentNumbers.squarefree_of_distinct_prime_list
#print axioms CongruentNumbers.isCongruent_5
#print axioms CongruentNumbers.isCongruent_6
#print axioms CongruentNumbers.isCongruent_7
#print axioms CongruentNumbers.verify_point_E6
#print axioms CongruentNumbers.verify_point_E5
#print axioms CongruentNumbers.inT9aClass_20000005
#print axioms CongruentNumbers.inT9aClass_20000006
#print axioms CongruentNumbers.not_squarefree_20000004
#print axioms CongruentNumbers.not_inT9aClass_20000004
#print axioms CongruentNumbers.witness_20002710
#print axioms CongruentNumbers.witness_20450390
#print axioms CongruentNumbers.witness_20863254
#print axioms CongruentNumbers.witness_20300694
#print axioms CongruentNumbers.witness_20723701
#print axioms CongruentNumbers.witness_21209893
#print axioms CongruentNumbers.witness_22330205
#print axioms CongruentNumbers.witness_24424646
#print axioms CongruentNumbers.left3_all_five_certified
#print axioms CongruentNumbers.t9a_record_witnesses_certified

-- Conductor/root-number rules, |L'_approx| > 4 B soundness, and hybrid bridge (AnalyticBridge.lean)
#print axioms CongruentNumbers.conductor_t9a_class5
#print axioms CongruentNumbers.conductor_t9a_class6
#print axioms CongruentNumbers.t9a_classes_disjoint
#print axioms CongruentNumbers.mod_eight_of_inT9aClass
#print axioms CongruentNumbers.rootNumberSign_eq_neg_one_of_inT9aClass
#print axioms CongruentNumbers.conductor_pos_of_inT9aClass
#print axioms CongruentNumbers.mod_four_ne_zero_of_inT9aClass
#print axioms CongruentNumbers.lprime_flag_threshold_sound
#print axioms CongruentNumbers.lprime_ne_zero_of_gap
#print axioms CongruentNumbers.lprime_lower_bound_of_ratio
#print axioms CongruentNumbers.lprime_range3_gap
#print axioms CongruentNumbers.t9a_partition_counts
#print axioms CongruentNumbers.t9a_congruent_of_hybrid_cert
#print axioms CongruentNumbers.t9a_congruent_of_inT9aClass_slope
#print axioms CongruentNumbers.t9a_finset_congruent_of_partition
#print axioms CongruentNumbers.t9a_finset_congruent_of_hybrid_cover

-- Real-arithmetic error-budget and rounding propagation (RoundingBounds.lean)
#print axioms CongruentNumbers.highamGamma_zero
#print axioms CongruentNumbers.highamGamma_nonneg
#print axioms CongruentNumbers.highamGamma_mono
#print axioms CongruentNumbers.highamGamma_step
#print axioms CongruentNumbers.one_add_highamGamma_eq
#print axioms CongruentNumbers.higham_prod_step
#print axioms CongruentNumbers.higham_prod_error_bound
#print axioms CongruentNumbers.higham_prod_lower_bound
#print axioms CongruentNumbers.higham_seq_sum_error_bound
#print axioms CongruentNumbers.horner4_rounding_bound
#print axioms CongruentNumbers.lem_eone_propagation_under_48
#print axioms CongruentNumbers.lem_eone_tail_arg_bound
#print axioms CongruentNumbers.lem_eone_budget_le_eps
#print axioms CongruentNumbers.two_level_block_sum_error_bound
#print axioms CongruentNumbers.cast_and_print_error_bound
#print axioms CongruentNumbers.lem_round_propagation
#print axioms CongruentNumbers.lem_round_of_e1_bound
#print axioms CongruentNumbers.lem_round_tail_flag_sound

-- Verified trial-division squarefree checker and entry/chunk checkers (SmallChecker.lean)
#print axioms CongruentNumbers.sqfOddAux_sound
#print axioms CongruentNumbers.sqfCheck_sound
#print axioms CongruentNumbers.t9aCheck_sound
#print axioms CongruentNumbers.smallEntryOK_sound
#print axioms CongruentNumbers.smallChunkOK_sound
#print axioms CongruentNumbers.smallChunkOK_append
#print axioms CongruentNumbers.strictlyIncreasing_pairwise
#print axioms CongruentNumbers.strictlyIncreasing_nodup

-- Kernel certificate for all 1,406 numbers of S (Small/ChunkNN.lean, SmallSet.lean)
#print axioms CongruentNumbers.smallChunk00_ok
#print axioms CongruentNumbers.smallChunk01_ok
#print axioms CongruentNumbers.smallChunk02_ok
#print axioms CongruentNumbers.smallChunk03_ok
#print axioms CongruentNumbers.smallChunk04_ok
#print axioms CongruentNumbers.smallChunk05_ok
#print axioms CongruentNumbers.smallChunk06_ok
#print axioms CongruentNumbers.smallChunk07_ok
#print axioms CongruentNumbers.smallChunk08_ok
#print axioms CongruentNumbers.smallChunk09_ok
#print axioms CongruentNumbers.smallChunk10_ok
#print axioms CongruentNumbers.smallChunk11_ok
#print axioms CongruentNumbers.smallChunk12_ok
#print axioms CongruentNumbers.smallChunk13_ok
#print axioms CongruentNumbers.smallChunk14_ok
#print axioms CongruentNumbers.smallList_eq_certs_fst
#print axioms CongruentNumbers.smallCerts_ok
#print axioms CongruentNumbers.small_set_certified
#print axioms CongruentNumbers.smallList_length
#print axioms CongruentNumbers.smallList_sorted
#print axioms CongruentNumbers.smallList_nodup

-- Non-vacuity and definition calibration witnesses (Sanity.lean)
#print axioms CongruentNumbers.Sanity.small_set_certified_nonvacuous
#print axioms CongruentNumbers.Sanity.congruent_iff_elliptic_point_nonvacuous
#print axioms CongruentNumbers.Sanity.congruent_iff_three_squares_ap_nonvacuous
#print axioms CongruentNumbers.Sanity.two_torsion_classification_nonvacuous
#print axioms CongruentNumbers.Sanity.isCongruent_mul_sq_iff_nonvacuous
#print axioms CongruentNumbers.Sanity.rootNumberSign_eq_neg_one_of_inT9aClass_nonvacuous
#print axioms CongruentNumbers.Sanity.lprime_flag_threshold_sound_nonvacuous
#print axioms CongruentNumbers.Sanity.t9a_finset_congruent_of_partition_nonvacuous
#print axioms CongruentNumbers.Sanity.t9a_congruent_of_inT9aClass_slope_nonvacuous
#print axioms CongruentNumbers.Sanity.checkTriangleCert_sound_nonvacuous
#print axioms CongruentNumbers.Sanity.checkTriangleCert_elliptic_nonvacuous
#print axioms CongruentNumbers.Sanity.t9a_record_witnesses_certified_nonvacuous
#print axioms CongruentNumbers.Sanity.higham_prod_error_bound_nonvacuous
#print axioms CongruentNumbers.Sanity.higham_seq_sum_error_bound_nonvacuous
#print axioms CongruentNumbers.Sanity.horner4_rounding_bound_nonvacuous
#print axioms CongruentNumbers.Sanity.lem_eone_propagation_under_48_nonvacuous
#print axioms CongruentNumbers.Sanity.lem_eone_tail_arg_bound_nonvacuous
#print axioms CongruentNumbers.Sanity.lem_eone_budget_le_eps_nonvacuous
#print axioms CongruentNumbers.Sanity.two_level_block_sum_error_bound_nonvacuous
#print axioms CongruentNumbers.Sanity.lem_round_propagation_nonvacuous
#print axioms CongruentNumbers.Sanity.lem_round_of_e1_bound_nonvacuous
#print axioms CongruentNumbers.Sanity.isCongruent_6_pos
#print axioms CongruentNumbers.Sanity.not_isCongruent_zero_neg
#print axioms CongruentNumbers.Sanity.onCurve_6_12_36_pos
#print axioms CongruentNumbers.Sanity.not_onCurve_6_1_1_neg
#print axioms CongruentNumbers.Sanity.hasNonTwoTorsionPoint_6_pos
#print axioms CongruentNumbers.Sanity.not_hasNonTwoTorsionPoint_1_neg
#print axioms CongruentNumbers.Sanity.isThreeSquaresAP_6_pos
#print axioms CongruentNumbers.Sanity.not_isThreeSquaresAP_1_neg
#print axioms CongruentNumbers.Sanity.inT9aClass_20000005_pos
#print axioms CongruentNumbers.Sanity.not_inT9aClass_20000004_neg
#print axioms CongruentNumbers.Sanity.not_inT9aClass_5_neg
#print axioms CongruentNumbers.Sanity.checkTriangleCert_6_pos
#print axioms CongruentNumbers.Sanity.checkTriangleCert_6_bad_hyp_neg
#print axioms CongruentNumbers.Sanity.checkTriangleCert_5_wrong_area_neg
#print axioms CongruentNumbers.Sanity.rootNumberSign_5_pos
#print axioms CongruentNumbers.Sanity.rootNumberSign_5_ne_one_neg
#print axioms CongruentNumbers.Sanity.gzkHypothesis_trivial_pos
#print axioms CongruentNumbers.Sanity.not_gzkHypothesis_constant_neg
#print axioms CongruentNumbers.Sanity.rootNumberVanishing_zero_pos
#print axioms CongruentNumbers.Sanity.not_rootNumberVanishing_one_neg
#print axioms CongruentNumbers.Sanity.analyticSlopeCert_6_pos
#print axioms CongruentNumbers.Sanity.not_analyticSlopeCert_zero_neg
#print axioms CongruentNumbers.Sanity.smallList_head_pos
#print axioms CongruentNumbers.Sanity.smallList_not_mem_zero_neg
#print axioms CongruentNumbers.Sanity.smallList_not_mem_20000005_neg
#print axioms CongruentNumbers.Sanity.unitRoundoff_pos
#print axioms CongruentNumbers.Sanity.unitRoundoff_ne_zero_neg
#print axioms CongruentNumbers.Sanity.highamGamma_zero_pos
#print axioms CongruentNumbers.Sanity.highamGamma_one_ne_zero_neg
#print axioms CongruentNumbers.Sanity.e1HalfStep_pos
#print axioms CongruentNumbers.Sanity.e1HalfStep_ne_half_neg
#print axioms CongruentNumbers.Sanity.e1Eps_pos
#print axioms CongruentNumbers.Sanity.e1Eps_ne_zero_neg
#print axioms CongruentNumbers.Sanity.poly4_const_pos
#print axioms CongruentNumbers.Sanity.poly4_const_ne_zero_neg
#print axioms CongruentNumbers.Sanity.horner4Rounded_exact_pos
#print axioms CongruentNumbers.Sanity.horner4Rounded_exact_ne_zero_neg
#print axioms CongruentNumbers.Sanity.e1SevenPartBudget_grid_pos
#print axioms CongruentNumbers.Sanity.e1SevenPartBudget_overflow_neg
#print axioms CongruentNumbers.Sanity.roundRho_zero_pos
#print axioms CongruentNumbers.Sanity.roundRho_pos_ne_zero_neg
#print axioms CongruentNumbers.Sanity.roundBound_zero_pos
#print axioms CongruentNumbers.Sanity.roundBound_l1_ne_zero_neg
