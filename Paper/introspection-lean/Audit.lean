import Introspection

#check Introspection.theorem_five

#print axioms Introspection.theorem_five
#print axioms Introspection.Sampled.sampled_decomposition
#print axioms Introspection.ClaimTwo.sampled_bound
#print axioms Introspection.ClaimThree.sampled_bound
#print axioms Introspection.ClaimFour.sampled_bound
#print axioms Introspection.Rows.adaptive_row_search
#print axioms Introspection.Cost.verification_cap
#print axioms Introspection.Cost.verification_expectation
#print axioms Introspection.Tapes.timeout

#check Introspection.Retry.corollary_one
#print axioms Introspection.Retry.corollary_one
#print axioms Introspection.Retry.retry_bound
#print axioms Introspection.Retry.retry_bound_expected
#print axioms Introspection.Retry.corollary_one_expected
#print axioms Introspection.Retry.corollary_one_simulated
#print axioms Introspection.Retry.roundSuccess_ge
#print axioms Introspection.Retry.roundsMean_le
#print axioms Introspection.Retry.retry_bound_uniform
#print axioms Introspection.Retry.corollary_one_uniform
#print axioms Introspection.Retry.roundsMean_id_le
#print axioms Introspection.Retry.roundsMean_sq_le
#check @Introspection.Script.Construction.unforgeable
#print axioms Introspection.Script.Construction.unforgeable
#print axioms Introspection.Script.Construction.unforgeable_exists
#print axioms Introspection.Script.Construction.step1
#print axioms Introspection.Script.Construction.step2
#print axioms Introspection.Script.Construction.step3
#print axioms Introspection.Script.Construction.simReduction_within
#print axioms Introspection.Script.Construction.botReduction_within
#print axioms Introspection.Script.Construction.sign_eq_some_iff
#print axioms Introspection.Script.Construction.sign_eq_none_iff
#print axioms Introspection.Script.Toy.forgerBound
#print axioms Introspection.Script.Toy.simulatable
#print axioms Introspection.Script.Toy.unforgeable

#print axioms Introspection.Malleable.CommitReveal.advantage_le
#print axioms Introspection.Malleable.CommitReveal.advantage_le_of_injective
#print axioms Introspection.Malleable.CommitReveal.advantage_le_add_collision
#print axioms Introspection.Malleable.CommitReveal.advantage_le_paper
#check @Introspection.Malleable.Chain.advantage_le
#print axioms Introspection.Malleable.Chain.advantage_le
#print axioms Introspection.Malleable.Chain.advantage_le_paper
#print axioms Introspection.Malleable.Chain.iterScheme_eq
#check @Introspection.Malleable.Chain.advantage_le_typed
#print axioms Introspection.Malleable.Chain.advantage_le_typed
#print axioms Introspection.Malleable.Chain.advantage_distinct_le
#print axioms Introspection.Malleable.Chain.advantage_distinct_le_paper
#print axioms Introspection.Malleable.advantage_withRetry_le
#print axioms Introspection.Malleable.Chain.advantage_rerun_le
#print axioms Introspection.Malleable.Chain.advantage_rerun_le_paper
#check @Introspection.Malleable.Chain.Redraw.advantage_redraw_le
#print axioms Introspection.Malleable.Chain.Redraw.advantage_redraw_le
#print axioms Introspection.Malleable.Chain.Redraw.advantage_redraw_le_paper
#print axioms Introspection.Malleable.Chain.Redraw.advantage_redraw_cap_le_paper
#print axioms Introspection.Malleable.Chain.RerunMul.advantage_rerun_le_mul
#print axioms Introspection.Malleable.Chain.RerunMul.advantage_rerun_le_mul_paper
#print axioms Introspection.Malleable.Chain.Kdf.advantageLeak_kdf_le
#print axioms Introspection.Malleable.Chain.Kdf.advantageLeakDistinct_kdf_le_paper
#print axioms Introspection.Malleable.Chain.Kdf.advantageLeakDistinct_kdf_split_le_paper
#check @Introspection.PQSB.legacy_at_rest
#print axioms Introspection.PQSB.legacy_at_rest
#check @Introspection.PQSB.segwit_at_rest
#print axioms Introspection.PQSB.segwit_at_rest
#check @Introspection.PQSB.favilla_at_rest
#print axioms Introspection.PQSB.favilla_at_rest
#print axioms Introspection.PQSB.favilla_at_rest_distinct
#check @Introspection.PQSB.legacy_at_rest_script
#print axioms Introspection.PQSB.legacy_at_rest_script
#print axioms Introspection.PQSB.legacy_at_rest_of_script
#print axioms Introspection.Malleable.Chain.advantage_distinctA_le
#print axioms Introspection.Malleable.Chain.advantage_distinctA_le_paper
#print axioms Introspection.Malleable.Chain.Redraw.advantage_redrawA_le
#print axioms Introspection.Malleable.Chain.Redraw.advantage_redrawA_le_paper
#print axioms Introspection.Malleable.Chain.Redraw.advantage_redraw_capA_le_paper
#check @Introspection.PQSB.legacy_at_rest_real
#print axioms Introspection.PQSB.legacy_at_rest_real
#print axioms Introspection.PQSB.legacy_at_rest_script_real
#print axioms Introspection.PQSB.segwit_at_rest_real
#print axioms Introspection.Malleable.Chain.Unbounded.advantageOpt_redraw_eq
#print axioms Introspection.Malleable.Chain.Unbounded.advantageOpt_rerun_eq
#print axioms Introspection.Malleable.Chain.Unbounded.advantageReal_redraw_le
#print axioms Introspection.Malleable.Chain.Unbounded.advantageReal_redrawA_le
#print axioms Introspection.Malleable.Chain.Unbounded.advantageReal_rerun_le
#print axioms Introspection.Malleable.Chain.Unbounded.tendsto_advantageReal
#check @Introspection.PQSB.segwit_lock_at_rest
#print axioms Introspection.PQSB.segwit_lock_at_rest
#check @Introspection.PQSB.legacy_lock_at_rest
#print axioms Introspection.PQSB.legacy_lock_at_rest
#print axioms Introspection.PQSB.Script.segwit_opening
#print axioms Introspection.PQSB.Script.legacy_opening
#check @Introspection.PQSB.favilla_key_at_rest
#print axioms Introspection.PQSB.favilla_key_at_rest
#print axioms Introspection.PQSB.favilla_key_at_rest_joint
#print axioms Introspection.PQSB.favilla_key_made
#print axioms Introspection.PQSB.favilla_key_made_key
#check @Introspection.PQSB.legacy_at_rest_real_per_loop
#print axioms Introspection.PQSB.legacy_at_rest_real_per_loop
#print axioms Introspection.Malleable.Chain.Unbounded.advantageReal_redrawFuel_eq_iSup
#check @Introspection.PQSB.segwit_lock_at_rest_real
#print axioms Introspection.PQSB.segwit_lock_at_rest_real
#print axioms Introspection.PQSB.legacy_lock_at_rest_real
#check @Introspection.PQSB.favilla_key_lock_at_rest
#print axioms Introspection.PQSB.favilla_key_lock_at_rest
#print axioms Introspection.PQSB.favilla_key_lock_at_rest_joint
#print axioms Introspection.PQSB.legacy_aliasOpen
#print axioms Introspection.PQSB.legacy_aliasOK
#check @Introspection.PQSB.Script.segwit_pool
#print axioms Introspection.PQSB.Script.segwit_pool
#check @Introspection.PQSB.Script.segwit_impl
#print axioms Introspection.PQSB.Script.segwit_impl
#print axioms Introspection.PQSB.Script.segwit_opening_any
#check @Introspection.PQSB.segwit_lock_at_rest_any
#print axioms Introspection.PQSB.segwit_lock_at_rest_any
#print axioms Introspection.PQSB.segwit_lock_at_rest_any_real
