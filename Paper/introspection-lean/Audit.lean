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
#check @Introspection.Script.Construction.ForgerBound.union
#print axioms Introspection.Script.Construction.ForgerBound.union
#print axioms Introspection.Script.Construction.ForgerBound.union_tries
#print axioms Introspection.Script.Construction.ForgerBound.union_picksWin
#print axioms Introspection.Josh.UnionToy.forgerBound
#print axioms Introspection.Josh.UnionToy.union_tight
#print axioms Introspection.Josh.UnionToy.released
#print axioms Introspection.Josh.UnionToy.union_le
#check @Introspection.PQSB.tags_forgerBound_real_80
#print axioms Introspection.PQSB.tags_forgerBound_real
#print axioms Introspection.PQSB.tags_forgerBound_real_80
#print axioms Introspection.PQSB.tags_forgerBound_real_88
#print axioms Introspection.PQSB.segwit_forgerBound_real
#print axioms Introspection.PQSB.segwit_forgerBound_real_80
#print axioms Introspection.PQSB.segwit_forgerBound_real_88
#check @Introspection.PQSB.tags_pick_real_80
#print axioms Introspection.PQSB.tags_pick_real_80
#print axioms Introspection.PQSB.tags_pick_real_88
#print axioms Introspection.PQSB.segwit_pick_real_80
#print axioms Introspection.PQSB.segwit_pick_real_88
#check @Introspection.Script.Construction.ForgerBound.pick_le
#print axioms Introspection.Script.Construction.ForgerBound.sign_le
#print axioms Introspection.Script.Construction.ForgerBound.pick_le
#print axioms Introspection.Script.Construction.ForgerBound.pick_le_rounds
#print axioms Introspection.Script.Construction.ForgerBound.step3_pick
#print axioms Introspection.Script.Construction.ForgerBound.sign_label_le
#print axioms Introspection.Script.Construction.ForgerBound.pick_label_le
#print axioms Introspection.Script.Construction.exists_picker
#print axioms Introspection.Script.Construction.pick_eq_sum_of_disjoint
#print axioms Introspection.Script.Construction.pick_ge_of_disjoint
#print axioms Introspection.Script.Construction.honest_imp_pick
#print axioms Introspection.Script.Construction.passing_card_pos
#print axioms Introspection.Script.challenges_collide_pair
#print axioms Introspection.Script.challenges_collide
#print axioms Introspection.Josh.PickToy.opens_eq
#print axioms Introspection.Josh.PickToy.pick_eq
#print axioms Introspection.Josh.PickToy.pick_eq_of_distinct
#print axioms Introspection.Josh.PickToy.disjoint_of_distinct
#print axioms Introspection.Josh.PickToy.sign_vs_pick
#print axioms Introspection.Josh.PickToy.sign_lt_pick
#print axioms Introspection.Josh.PickToy.distinct_answers_typical
#print axioms Introspection.Josh.PickToy.pick_typical
#print axioms Introspection.Josh.PickToy.sign_label_eq
#print axioms Introspection.Josh.PickToy.pick_label_eq
#print axioms Introspection.Script.prEvent_uniformTable_cell_mem
#print axioms Introspection.PQSB.tags_rounds_real_80
#print axioms Introspection.PQSB.tags_rounds_real_88
#print axioms Introspection.PQSB.segwit_rounds_real_80
#print axioms Introspection.PQSB.segwit_rounds_real_88
#check @Introspection.Josh.pair_cost_ge
#print axioms Introspection.Josh.pair_cost_ge
#print axioms Introspection.Josh.pair_cost_sub
#print axioms Introspection.Josh.pair_cost_at_opt
#print axioms Introspection.Josh.pair_cost_isLeast
#print axioms Introspection.Josh.pair_cost_gt
#print axioms Introspection.Josh.pair_cost_cap
#check @Introspection.Josh.nonce32_card
#print axioms Introspection.Josh.nonce32_card
#print axioms Introspection.Josh.nonce32_card_ennreal
#print axioms Introspection.Josh.nonce_term_ge_one_of_small_room
#check @Introspection.Script.Construction.unforgeable_nonce32
#print axioms Introspection.Script.Construction.unforgeable_nonce32
#print axioms Introspection.PQSB.tagsAimOk_never
#check @Introspection.PQSB.tags_lock_in_flight_real_80_nonce32
#print axioms Introspection.PQSB.tags_lock_in_flight_real_80_nonce32
#print axioms Introspection.PQSB.tags_lock_in_flight_real_88_nonce32
#print axioms Introspection.PQSB.favilla_key_lock_in_flight_80_nonce32
#print axioms Introspection.PQSB.favilla_key_lock_in_flight_88_nonce32
#check @Introspection.Malleable.HashChain.advantage_distinct_le_256
#print axioms Introspection.Malleable.HashChain.two_mul_inv_two_pow_succ
#print axioms Introspection.Malleable.HashChain.advantage_distinct_le_pow
#print axioms Introspection.Malleable.HashChain.advantage_distinct_le_256
#print axioms Introspection.Malleable.HashChain.advantage_distinct_le_160
#check @Introspection.PQSB.favilla_eps_le_192
#print axioms Introspection.PQSB.leak_term_scalar
#print axioms Introspection.PQSB.favilla_eps_le_192
#print axioms Introspection.PQSB.favilla_eps_79
#print axioms Introspection.PQSB.offGen_le_192
#print axioms Introspection.PQSB.offGenMulti_le_of
#print axioms Introspection.PQSB.leak_term_key79
#print axioms Introspection.PQSB.offGen_le_key79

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
#check @Introspection.PQSB.Script.legacy_impl
#print axioms Introspection.PQSB.Script.legacy_impl
#print axioms Introspection.PQSB.Script.Legacy.legacyRest_eq
#check @Introspection.PQSB.legacy_bridge
#print axioms Introspection.PQSB.legacy_bridge
#check @Introspection.PQSB.legacy_lock_at_rest_impl
#print axioms Introspection.PQSB.legacy_lock_at_rest_impl
#check @Introspection.PQSB.legacy_lock_at_rest_impl_real
#print axioms Introspection.PQSB.legacy_lock_at_rest_impl_real
#print axioms Introspection.Malleable.Chain.Unbounded.redrawFuel_fresh
#check @Introspection.PQSB.favilla_key64_code_at_rest
#print axioms Introspection.PQSB.favilla_key64_code_at_rest
#print axioms Introspection.PQSB.favilla_key64_code_at_rest_joint
#print axioms Introspection.PQSB.favilla_key64_at_rest
#print axioms Introspection.PQSB.favilla_key64_at_rest_joint
#print axioms Introspection.PQSB.favilla_key64_made
#print axioms Introspection.PQSB.favilla_key64_made_key
#check @Introspection.PQSB.favilla_key64_lock_at_rest
#print axioms Introspection.PQSB.favilla_key64_lock_at_rest
#print axioms Introspection.PQSB.favilla_key64_lock_at_rest_joint
#check @Introspection.PQSB.favilla_key_at_rest_hmac
#print axioms Introspection.PQSB.favilla_key_at_rest_hmac
#print axioms Introspection.PQSB.favilla_key_made_hmac_key
#print axioms Introspection.PQSB.favilla_key_at_rest_hmac_key
#print axioms Introspection.PQSB.hmacAdvA_isQueryBoundP
#print axioms Introspection.PQSB.hmacAdvMade_isQueryBoundP
#print axioms Introspection.PQSB.keyPrfComp_isQueryBoundP
#print axioms Introspection.PQSB.keyMadeComp_isQueryBoundP
#print axioms Introspection.PQSB.prfAdvantage_keyPrfDistLazy
#print axioms Introspection.PQSB.prfAdvantage_keyMadeDistLazy
#print axioms Introspection.PQSB.favilla_key_at_rest_prf_ro
#print axioms Introspection.PQSB.favilla_key_at_rest_prf_ro_key
#print axioms Introspection.PQSB.favilla_key_made_prf_ro_key
#print axioms Introspection.PQSB.favilla_key_at_rest_prf
#print axioms Introspection.Malleable.Chain.Derive.prf_le
#print axioms Introspection.Malleable.Chain.Derive.keyEvent_prf_le
#print axioms Introspection.Malleable.Chain.Derive.prfAdvantage_map
#print axioms Introspection.Malleable.Chain.Derive.prfAdvantage_eq_std
#print axioms Introspection.Malleable.Chain.Derive.prfAdvantage_prfDistLazy
#print axioms Introspection.Malleable.Chain.Derive.lazyComp_isQueryBoundP
#print axioms Introspection.Malleable.Chain.Derive.rootDist_ge
#check @Introspection.PQSB.favilla_key64_at_rest_hmac
#print axioms Introspection.PQSB.favilla_key64_at_rest_hmac
#print axioms Introspection.PQSB.favilla_key64_code_at_rest_hmac
#print axioms Introspection.PQSB.favilla_key64_made_hmac_key
#print axioms Introspection.PQSB.favilla_key64_at_rest_hmac_key
#print axioms Introspection.PQSB.favilla_key64_code_at_rest_hmac_key
#print axioms Introspection.PQSB.prfAdvantage_hmacItem64
#print axioms Introspection.PQSB.favilla_key64_at_rest_prf_ro
#print axioms Introspection.PQSB.favilla_key64_code_at_rest_prf_ro
#print axioms Introspection.PQSB.favilla_key64_made_prf_ro_key
#print axioms Introspection.PQSB.favilla_key64_at_rest_prf_ro_key
#print axioms Introspection.PQSB.favilla_key64_code_at_rest_prf_ro_key
#print axioms Introspection.PQSB.keyMsgI_injective
#print axioms Introspection.PQSB.keyMsgI_ne_scalMsg
#print axioms Introspection.Malleable.Chain.Derive.prfAdvantage_key_equiv
#print axioms Introspection.Malleable.Chain.Derive.rootDist_pairDraw
#print axioms Introspection.PQSB.keyTry_factor
#print axioms Introspection.PQSB.favilla_key_timing_joint
#print axioms Introspection.PQSB.favilla_key_timing
#print axioms Introspection.PQSB.favilla_key_timing_made_key
#print axioms Introspection.PQSB.keyTry_cmp_leak
#print axioms Introspection.PQSB.offGenObs_le
#print axioms Introspection.PQSB.favilla_key_cmp_joint
#print axioms Introspection.PQSB.favilla_key_cmp
#print axioms Introspection.PQSB.favilla_key_cmp_made_key
#print axioms Introspection.PQSB.favilla_key_timing_lock_at_rest_joint
#print axioms Introspection.PQSB.favilla_key_timing_lock_at_rest
#print axioms Introspection.PQSB.favilla_key_cmp_lock_at_rest_joint
#print axioms Introspection.PQSB.favilla_key_cmp_lock_at_rest
#check @Introspection.PQSB.favilla_key_multi_at_rest
#print axioms Introspection.PQSB.favilla_key_multi_at_rest
#print axioms Introspection.PQSB.favilla_key_multi_at_rest_joint
#print axioms Introspection.PQSB.favilla_key_multi_made_key
#check @Introspection.PQSB.favilla_key_multi_lock_at_rest
#print axioms Introspection.PQSB.favilla_key_multi_lock_at_rest
#print axioms Introspection.PQSB.favilla_key_multi_lock_at_rest_joint
#check @Introspection.PQSB.favilla_key_multi_per_vault_at_rest
#print axioms Introspection.PQSB.favilla_key_multi_per_vault_at_rest
#print axioms Introspection.PQSB.favilla_key_multi_per_vault_at_rest_joint
#print axioms Introspection.PQSB.favilla_key_multi_refused_key
#check @Introspection.PQSB.favilla_key_multi_per_vault_lock_at_rest
#print axioms Introspection.PQSB.favilla_key_multi_per_vault_lock_at_rest
#print axioms Introspection.PQSB.favilla_key_multi_per_vault_lock_at_rest_joint
#print axioms Introspection.Script.Construction.ofLock_accepts
#check @Introspection.Script.Construction.unforgeable_le_of_base
#print axioms Introspection.Script.Construction.unforgeable_le_of_base
#print axioms Introspection.Script.Construction.unforgeable_joint_le_of_base
#print axioms Introspection.Script.Construction.flight_le_of_base
#print axioms Introspection.Script.Construction.flight_joint_le_of_base
#print axioms Introspection.Script.Construction.flight_le_of_base_split
#print axioms Introspection.Script.Construction.simulatable_publicSearch
#check @Introspection.PQSB.segwit_lock_in_flight
#print axioms Introspection.PQSB.segwit_lock_in_flight
#check @Introspection.PQSB.legacy_lock_in_flight
#print axioms Introspection.PQSB.legacy_lock_in_flight
#check @Introspection.PQSB.favilla_key_lock_in_flight_joint
#print axioms Introspection.PQSB.favilla_key_lock_in_flight_joint
#check @Introspection.PQSB.favilla_key_lock_in_flight
#print axioms Introspection.PQSB.favilla_key_lock_in_flight
#check @Introspection.PQSB.segwit_bridge
#print axioms Introspection.PQSB.segwit_bridge
#print axioms Introspection.PQSB.segwitFill_read
#print axioms Introspection.PQSB.segwitExtAll_pad
#check @Introspection.PQSB.segwit_lock_in_flight_keys
#print axioms Introspection.PQSB.segwit_lock_in_flight_keys
#check @Introspection.PQSB.favilla_key_lock_in_flight_joint_keys
#print axioms Introspection.PQSB.favilla_key_lock_in_flight_joint_keys
#check @Introspection.PQSB.favilla_key_lock_in_flight_keys
#print axioms Introspection.PQSB.favilla_key_lock_in_flight_keys
#check @Introspection.Script.Construction.flightAdvantageJointAbort_le
#print axioms Introspection.Script.Construction.flightAdvantageJointAbort_le
#print axioms Introspection.Script.Construction.flightWinsAbort_cover
#print axioms Introspection.Script.Construction.aborted_le
#print axioms Introspection.PQSB.favillaStop_le
#check @Introspection.PQSB.favilla_key_lock_in_flight_stop
#print axioms Introspection.PQSB.favilla_key_lock_in_flight_stop
#check @Introspection.PQSB.favilla_key_lock_in_flight_stop_num
#print axioms Introspection.PQSB.favilla_key_lock_in_flight_stop_num
#print axioms Introspection.PQSB.pqvExact_of_coarse
#print axioms Introspection.PQSB.pqv_len_of_exact
#print axioms Introspection.PQSB.pqv_loop_iff
#check @Introspection.PQSB.favStops_eq_false_iff
#print axioms Introspection.PQSB.favStops_eq_false_iff
#check @Introspection.PQSB.segwit_lock_in_flight_real
#print axioms Introspection.PQSB.segwit_lock_in_flight_real
#check @Introspection.PQSB.legacy_lock_in_flight_real
#print axioms Introspection.PQSB.legacy_lock_in_flight_real
#print axioms Introspection.PQSB.segwit_lock_in_flight_real_keys
#print axioms Introspection.PQSB.legacy_lock_in_flight_real_impl
#print axioms Introspection.Malleable.Chain.Unbounded.prEvent_redrawFuel
#print axioms Introspection.Script.Construction.flightAdvantageReal_le
#print axioms Introspection.Script.Construction.flightAdvantageOpt_untilOk_le
#print axioms Introspection.Script.Construction.flightAdvantageOpt_redrawFuel_le
#print axioms Introspection.Script.Construction.simulatable_of_congr
#check @Introspection.PQSB.secp256k1_order_prime
#print axioms Introspection.PQSB.secp256k1_order_prime
#print axioms Introspection.PQSB.curveOrder_prime
#print axioms Introspection.PQSB.curveOrder_eq_secpQ
#print axioms Introspection.PQSB.fact_prime_secpQ
#check @Introspection.PQSB.secp256k1_field_prime
#print axioms Introspection.PQSB.secp256k1_field_prime
#check @Introspection.PQSB.segwit_lock_in_flight_ecdsa
#print axioms Introspection.PQSB.segwit_lock_in_flight_ecdsa
#check @Introspection.PQSB.segwit_lock_in_flight_88
#print axioms Introspection.PQSB.segwit_lock_in_flight_88
#check @Introspection.PQSB.legacy_lock_in_flight_ecdsa
#print axioms Introspection.PQSB.legacy_lock_in_flight_ecdsa
#check @Introspection.PQSB.segwitKeyOk_of_support
#print axioms Introspection.PQSB.segwitKeyOk_of_support
#check @Introspection.Script.Construction.flight_le_of_base_guard
#print axioms Introspection.Script.Construction.flight_le_of_base_guard
#check @Introspection.PQSB.segwit_simulatable
#print axioms Introspection.PQSB.segwit_simulatable
#check @Introspection.PQSB.legacy_forgerBound
#print axioms Introspection.PQSB.legacy_forgerBound
#check @Introspection.PQSB.legacy_alias_le
#print axioms Introspection.PQSB.legacy_alias_le
#check @Introspection.PQSB.prob_pinned_le
#print axioms Introspection.PQSB.prob_pinned_le
#check @Introspection.PQSB.segwit_alpha_88
#print axioms Introspection.PQSB.segwit_alpha_88
#check @Introspection.PQSB.legacy_alpha_124
#print axioms Introspection.PQSB.legacy_alpha_124
#check @Introspection.PQSB.legacy_simulatable_distinct
#print axioms Introspection.PQSB.legacy_simulatable_distinct
#check @Introspection.PQSB.legacy_lock_in_flight_ecdsa_distinct
#print axioms Introspection.PQSB.legacy_lock_in_flight_ecdsa_distinct
#check @Introspection.PQSB.legacy_lock_in_flight_ecdsa_140
#print axioms Introspection.PQSB.legacy_lock_in_flight_ecdsa_140
#check @Introspection.Script.Construction.simulatable_of_pointwise
#print axioms Introspection.Script.Construction.simulatable_of_pointwise
#check @Introspection.PQSB.legacySignOk_of_support
#print axioms Introspection.PQSB.legacySignOk_of_support
#check @Introspection.PQSB.legacy_gamma_140
#print axioms Introspection.PQSB.legacy_gamma_140
#check @Introspection.PQSB.legacy_alpha_140
#print axioms Introspection.PQSB.legacy_alpha_140
#check @Introspection.PQSB.segwit_lock_in_flight_real_ecdsa
#print axioms Introspection.PQSB.segwit_lock_in_flight_real_ecdsa
#check @Introspection.PQSB.segwit_lock_in_flight_real_88
#print axioms Introspection.PQSB.segwit_lock_in_flight_real_88
#check @Introspection.Script.Construction.flight_joint_le_of_base_guard
#print axioms Introspection.Script.Construction.flight_joint_le_of_base_guard
#check @Introspection.PQSB.legacy_lock_in_flight_real_ecdsa
#print axioms Introspection.PQSB.legacy_lock_in_flight_real_ecdsa
#check @Introspection.PQSB.legacy_lock_in_flight_real_ecdsa_distinct
#print axioms Introspection.PQSB.legacy_lock_in_flight_real_ecdsa_distinct
#check @Introspection.PQSB.legacy_lock_in_flight_real_ecdsa_140
#print axioms Introspection.PQSB.legacy_lock_in_flight_real_ecdsa_140
#check @Introspection.PQSB.prob_keyOk_not_legacyKeyOk_le
#print axioms Introspection.PQSB.prob_keyOk_not_legacyKeyOk_le
#check @Introspection.PQSB.favilla_key_lock_in_flight_joint_ecdsa
#print axioms Introspection.PQSB.favilla_key_lock_in_flight_joint_ecdsa
#check @Introspection.PQSB.favilla_key_lock_in_flight_keys_ecdsa
#print axioms Introspection.PQSB.favilla_key_lock_in_flight_keys_ecdsa
#check @Introspection.PQSB.favilla_key_lock_in_flight_stop_ecdsa
#print axioms Introspection.PQSB.favilla_key_lock_in_flight_stop_ecdsa
#check @Introspection.PQSB.favilla_key_lock_in_flight_stop_num_ecdsa
#print axioms Introspection.PQSB.favilla_key_lock_in_flight_stop_num_ecdsa
#check @Introspection.PQSB.favilla_key_lock_in_flight_80
#print axioms Introspection.PQSB.favilla_key_lock_in_flight_80
#check @Introspection.PQSB.favilla_key_lock_in_flight_88
#print axioms Introspection.PQSB.favilla_key_lock_in_flight_88
#check @Introspection.PQSB.favilla_forgerBound
#print axioms Introspection.PQSB.favilla_forgerBound
#check @Introspection.PQSB.favKeyOk_of_support
#print axioms Introspection.PQSB.favKeyOk_of_support
#check @Introspection.PQSB.segwit_alpha_80
#print axioms Introspection.PQSB.segwit_alpha_80
#check @Introspection.Script.Construction.flightAdvantageJoint_le_guard
#print axioms Introspection.Script.Construction.flightAdvantageJoint_le_guard
#check @Introspection.PQSB.segwit_at_rest_wide
#print axioms Introspection.PQSB.segwit_at_rest_wide
#check @Introspection.PQSB.segwit_at_rest_real_wide
#print axioms Introspection.PQSB.segwit_at_rest_real_wide
#check @Introspection.PQSB.Script.tags_impl
#print axioms Introspection.PQSB.Script.tags_impl
#check @Introspection.PQSB.Script.tags_opening
#print axioms Introspection.PQSB.Script.tags_opening
#check @Introspection.PQSB.tags_lock_at_rest
#print axioms Introspection.PQSB.tags_lock_at_rest
#check @Introspection.PQSB.tags_lock_at_rest_real
#print axioms Introspection.PQSB.tags_lock_at_rest_real
#check @Introspection.PQSB.lock_in_flight
#print axioms Introspection.PQSB.lock_in_flight
#check @Introspection.PQSB.lock_in_flight_real
#print axioms Introspection.PQSB.lock_in_flight_real
#check @Introspection.PQSB.lock_flight_valid
#print axioms Introspection.PQSB.lock_flight_valid
#check @Introspection.PQSB.pool_bridge
#print axioms Introspection.PQSB.pool_bridge
#check @Introspection.PQSB.pool_forger_event
#print axioms Introspection.PQSB.pool_forger_event
#check @Introspection.PQSB.pool_forgerBound
#print axioms Introspection.PQSB.pool_forgerBound
#check @Introspection.PQSB.pool_simulatable
#print axioms Introspection.PQSB.pool_simulatable
#check @Introspection.PQSB.prob_orders_le
#print axioms Introspection.PQSB.prob_orders_le
#check @Introspection.PQSB.segwitSearch_eq_poolSearch
#print axioms Introspection.PQSB.segwitSearch_eq_poolSearch
#check @Introspection.PQSB.pool_lock_in_flight_ecdsa
#print axioms Introspection.PQSB.pool_lock_in_flight_ecdsa
#check @Introspection.PQSB.pool_lock_in_flight_real_ecdsa
#print axioms Introspection.PQSB.pool_lock_in_flight_real_ecdsa
#check @Introspection.PQSB.tags_lock_in_flight_ecdsa
#print axioms Introspection.PQSB.tags_lock_in_flight_ecdsa
#check @Introspection.PQSB.tags_lock_in_flight_real_ecdsa
#print axioms Introspection.PQSB.tags_lock_in_flight_real_ecdsa
#check @Introspection.PQSB.tags_lock_in_flight_real_64
#print axioms Introspection.PQSB.tags_lock_in_flight_real_64
#check @Introspection.PQSB.tags_lock_in_flight_real_72
#print axioms Introspection.PQSB.tags_lock_in_flight_real_72
#check @Introspection.PQSB.tags_lock_in_flight_real_77
#print axioms Introspection.PQSB.tags_lock_in_flight_real_77
#check @Introspection.PQSB.tags_lock_in_flight_real_79
#print axioms Introspection.PQSB.tags_lock_in_flight_real_79
#check @Introspection.PQSB.tags_lock_in_flight_real_80
#print axioms Introspection.PQSB.tags_lock_in_flight_real_80
#check @Introspection.PQSB.tags_lock_in_flight_real_85
#print axioms Introspection.PQSB.tags_lock_in_flight_real_85
#check @Introspection.PQSB.tags_lock_in_flight_real_87
#print axioms Introspection.PQSB.tags_lock_in_flight_real_87
#check @Introspection.PQSB.tags_lock_in_flight_real_88
#print axioms Introspection.PQSB.tags_lock_in_flight_real_88
#check @Introspection.PQSB.tags_lock_in_flight_real_93
#print axioms Introspection.PQSB.tags_lock_in_flight_real_93
#check @Introspection.PQSB.tags_lock_in_flight_real_95
#print axioms Introspection.PQSB.tags_lock_in_flight_real_95
#check @Introspection.PQSB.tags_lock_in_flight_80
#print axioms Introspection.PQSB.tags_lock_in_flight_80
#check @Introspection.PQSB.tags_alpha_64
#print axioms Introspection.PQSB.tags_alpha_64
#check @Introspection.PQSB.tags_alpha_72
#print axioms Introspection.PQSB.tags_alpha_72
#check @Introspection.PQSB.tags_alpha_77
#print axioms Introspection.PQSB.tags_alpha_77
#check @Introspection.PQSB.tags_alpha_79
#print axioms Introspection.PQSB.tags_alpha_79
#check @Introspection.PQSB.tags_alpha_80
#print axioms Introspection.PQSB.tags_alpha_80
#check @Introspection.PQSB.tags_alpha_85
#print axioms Introspection.PQSB.tags_alpha_85
#check @Introspection.PQSB.tags_alpha_87
#print axioms Introspection.PQSB.tags_alpha_87
#check @Introspection.PQSB.tags_alpha_88
#print axioms Introspection.PQSB.tags_alpha_88
#check @Introspection.PQSB.tags_alpha_93
#print axioms Introspection.PQSB.tags_alpha_93
#check @Introspection.PQSB.tags_alpha_95
#print axioms Introspection.PQSB.tags_alpha_95
#check @Introspection.PQSB.tags_alpha_96
#print axioms Introspection.PQSB.tags_alpha_96

#print axioms Introspection.Malleable.HashChain.advantage_distinct_le
#print axioms Introspection.Malleable.HashChain.advantage_distinct_tight_le
#print axioms Introspection.Malleable.HashChain.advantage_le_of_injective
#print axioms Introspection.Malleable.HashChain.advantage_le_add_collision
#print axioms Introspection.Malleable.HashChain.advantage_le_add_choose
#print axioms Introspection.Malleable.HashChain.advantage_le_tight
#print axioms Introspection.Malleable.HashChain.not_chainDistinct_le
#print axioms Introspection.Malleable.HashChain.guesserRoot_advantage_ge
#print axioms Introspection.Malleable.HashChain.guesserLink_advantage_ge
#print axioms Introspection.Malleable.HashChain.example_twoLink_le
#print axioms Introspection.Malleable.HashChain.example_threeLink_le

#print axioms Introspection.PQSB.favilla_sums_126
#print axioms Introspection.PQSB.favilla_num_126
#print axioms Introspection.PQSB.favilla_eps_le_126
#print axioms Introspection.PQSB.favilla_num_coincide_126
#print axioms Introspection.PQSB.offGen_le_126
#print axioms Introspection.PQSB.offGen_not_injective_126
#print axioms Introspection.PQSB.favilla_key_at_rest_joint_126
#print axioms Introspection.PQSB.favilla_key_made_126
#print axioms Introspection.PQSB.keyBits_tags_113
#print axioms Introspection.PQSB.key_rho_113
#print axioms Introspection.PQSB.key_num_113
#print axioms Introspection.PQSB.inv_one_sub_key_113
#print axioms Introspection.PQSB.favilla_key_made_key_113
#check @Introspection.PQSB.favilla_key_at_rest_113
#print axioms Introspection.PQSB.favilla_key_at_rest_113
#print axioms Introspection.PQSB.favilla_sums_125
#print axioms Introspection.PQSB.favilla_num64_125
#print axioms Introspection.PQSB.favilla_key64_at_rest_joint_125
#print axioms Introspection.PQSB.favilla_key64_made_125
#print axioms Introspection.PQSB.favilla_key64_code_at_rest_joint_125
#print axioms Introspection.PQSB.favilla_key64_made_key_113
#print axioms Introspection.PQSB.favilla_key64_at_rest_113
#print axioms Introspection.PQSB.favilla_key64_code_at_rest_113
#print axioms Introspection.PQSB.favilla_tags_hext
#print axioms Introspection.PQSB.favilla_key_tags_lock_at_rest_joint
#print axioms Introspection.PQSB.favilla_key_tags_lock_at_rest_113
#print axioms Introspection.PQSB.favilla_key_tags_lock_at_rest_80
#print axioms Introspection.PQSB.favilla_key_tags_lock_at_rest_88
#print axioms Introspection.PQSB.favilla64_tags_hext
#print axioms Introspection.PQSB.favilla_key64_tags_lock_at_rest_joint_125
#print axioms Introspection.PQSB.favilla_key64_tags_lock_at_rest_113
#print axioms Introspection.PQSB.favilla_key_not_made_ideal_126
#print axioms Introspection.PQSB.favilla_key64_at_rest_prf_ro_125
#print axioms Introspection.PQSB.favilla_key64_made_prf_ro_125
#print axioms Introspection.PQSB.favilla_key64_code_at_rest_prf_ro_125
#print axioms Introspection.PQSB.favilla_key64_at_rest_hmac_125
#print axioms Introspection.PQSB.favilla_key64_code_at_rest_hmac_125
#print axioms Introspection.PQSB.favilla_key64_made_prf_ro_key_113
#print axioms Introspection.PQSB.favilla_key64_at_rest_prf_ro_key_113
#print axioms Introspection.PQSB.favilla_key64_code_at_rest_prf_ro_key_113
#print axioms Introspection.PQSB.favilla_key64_made_hmac_key_113
#print axioms Introspection.PQSB.favilla_key64_at_rest_hmac_key_113
#print axioms Introspection.PQSB.favilla_key64_code_at_rest_hmac_key_113
#print axioms Introspection.PQSB.favilla_key_timing_joint_126
#print axioms Introspection.PQSB.favilla_key_timing_made_key_113
#print axioms Introspection.PQSB.favilla_key_timing_113
#print axioms Introspection.PQSB.obs_num_120
#print axioms Introspection.PQSB.offGenObs_le_120
#print axioms Introspection.PQSB.favilla_num_cmp_126
#print axioms Introspection.PQSB.favilla_key_cmp_joint_120
#print axioms Introspection.PQSB.favilla_key_cmp_made_key_113
#print axioms Introspection.PQSB.favilla_key_cmp_113
#print axioms Introspection.PQSB.favilla_multi_num_126
#print axioms Introspection.PQSB.collMulti_le_126
#print axioms Introspection.PQSB.key_multi_num_aux_113
#print axioms Introspection.PQSB.two_pow_aux_113
#print axioms Introspection.PQSB.inv_one_sub_key_multi_113
#print axioms Introspection.PQSB.favillaKeyMulti_distinct_le_num_126
#print axioms Introspection.PQSB.favilla_key_multi_at_rest_joint_126
#print axioms Introspection.PQSB.favilla_key_multi_made_key_113
#print axioms Introspection.PQSB.favilla_key_multi_at_rest_113
#print axioms Introspection.PQSB.favilla_key_multi_per_vault_at_rest_joint_126
#print axioms Introspection.PQSB.favilla_key_multi_per_vault_at_rest_113
#print axioms Introspection.PQSB.favilla_key_multi_refused_key_113
#print axioms Introspection.Josh.not_shaped_of_last_sha256
#print axioms Introspection.Josh.allSha256_not_shaped
#print axioms Introspection.Josh.allSha256_inner
#print axioms Introspection.Josh.last32_links_not_disjoint
#print axioms Introspection.Josh.read_sha256_surj
#print axioms Introspection.Josh.last32_hits_secret
#check @Introspection.Script.Construction.unforgeable_salted
#print axioms Introspection.Script.Construction.unforgeable_salted
#print axioms Introspection.Script.Construction.unforgeable_salted_exists
#print axioms Introspection.Script.Construction.unforgeable_salted_nonce32
#print axioms Introspection.Script.salt_term_le
#print axioms Introspection.Script.Construction.step1_salt
#print axioms Introspection.Script.Construction.step2_all
#print axioms Introspection.Script.Construction.step3_all
#print axioms Introspection.Script.Construction.rounds_dominated_pass
