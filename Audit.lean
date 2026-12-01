import MLDSA44FaultLimits
open MLDSA44FaultLimits

-- Parameters and encoding sizes
#print axioms MLDSA44.sigBytes_eq
#print axioms MLDSA44.sigBytes_split
#print axioms MLDSA44.packed_key_bits
#print axioms MLDSA44.three_rows
-- Key binding and masking (§4, §7, §8)
#print axioms KeyBinding.kdfInput_injective
#print axioms KeyBinding.key_binding
#print axioms KeyBinding.release_correct
#print axioms KeyBinding.bypass_restores_iff
#print axioms KeyBinding.bypass_scrambled
#print axioms KeyBinding.mismatch_bypass_scrambled
#print axioms KeyBinding.public_key_decodes
#print axioms KeyBinding.double_absorb_cancels
-- Accumulators (§4, §9)
#print axioms Accumulators.orToken_eq_zero_iff
#print axioms Accumulators.orAcc_eq_zero_iff
#print axioms Accumulators.orAcc_reverse_eq_zero_iff
#print axioms Accumulators.sumToken_eq_zero_iff
#print axioms Accumulators.sumToken_collision
#print axioms Accumulators.sumToken_sound_iff
#print axioms Accumulators.sumToken32_max_length
-- Release decision (§9)
#print axioms ReleaseDecision.w5Checked_one_fault_releases
#print axioms ReleaseDecision.w5Hardened_correct
#print axioms ReleaseDecision.w5Hardened_one_fault_safe
#print axioms ReleaseDecision.w5Hardened_two_faults_release
#print axioms ReleaseDecision.w5Hardened_three_faults_release
#print axioms ReleaseDecision.weak_mask_spec_insufficient
#print axioms ReleaseDecision.accImpl_one_fault_safe
-- Fig. 2 of the ESL letter (evaluated W5 hardened release)
#print axioms ReleaseFig2.fig2_correct
#print axioms ReleaseFig2.fig2_single_fault_safe
#print axioms ReleaseFig2.fig2_evidence_fault_releases
#print axioms ReleaseFig2.fig2_evidence_fault_safe
#print axioms ReleaseFig2.fig2_only_evidence_fault_releases
#print axioms ReleaseFig2.fig2_two_faults_release
#print axioms ReleaseFig2.fig2_acc_single_fault_safe
-- The evaluated C functions (src/w5h/w6.c)
#print axioms EvaluatedCode.okMaskC_exact
#print axioms EvaluatedCode.withCount_short
#print axioms EvaluatedCode.tokFwdC_sound
#print axioms EvaluatedCode.tokBwdC_sound
#print axioms EvaluatedCode.code_correct
#print axioms EvaluatedCode.code_single_fault_safe
#print axioms EvaluatedCode.code_only_evidence_fault_releases
#print axioms EvaluatedCode.code_evidence_fault_releases
#print axioms EvaluatedCode.code_two_faults_release
-- Stage constants (§4, w6.c l. 35-41)
#print axioms StageConstants.all_lt
#print axioms StageConstants.magic_eq_xor_steps
#print axioms StageConstants.magic_weights
#print axioms StageConstants.step_weights
#print axioms StageConstants.min_distance
#print axioms StageConstants.min_distance_attained
#print axioms StageConstants.stage_eq_iff_ver
#print axioms StageConstants.stage_eq_iff_bnd
#print axioms StageConstants.stage_eq_iff_msk
#print axioms StageConstants.stage_partial_far
-- Key recovery (§6)
#print axioms KeyRecovery.differential_relation
#print axioms KeyRecovery.recover_row
#print axioms KeyRecovery.recover_from_known_mask
#print axioms KeyRecovery.recover_unaffected_rows
#print axioms KeyRecovery.distinct_rows_recover_all
#print axioms KeyRecovery.one_row_fault_recovers_three
#print axioms KeyRecovery.distinct_rows_cover
-- Counter (§6, §7)
#print axioms Counter.reachable_iff
#print axioms Counter.fifty_one_unreachable
#print axioms Counter.trial64_flip
#print axioms Counter.trial64_nonces_disjoint
#print axioms Counter.residue_check_detects_iff
#print axioms Counter.single_bit_detected_iff
#print axioms Counter.adjacent_bits_detected_iff
#print axioms Counter.f2c_prime_candidates
-- Numbers
#print axioms Numbers.wilson_zero_200
#print axioms Numbers.wilson_zero_400
#print axioms Numbers.wilson_zero_1400
#print axioms Numbers.wilson_zero_1199
#print axioms Numbers.wilson_zero_1200
#print axioms Numbers.m3_partial_exposure_sites
#print axioms Numbers.phase3_totals
#print axioms Numbers.stack_percentages
#print axioms Numbers.o1_totals
#print axioms Numbers.o1_pointer_flip
#print axioms Numbers.w6d_post_sign_totals
