/-
The theorems and the axioms each one rests on. `lake build` prints the lists. A list without
`sorryAx` means the proof is complete. `propext`, `Classical.choice` and `Quot.sound` are the three
axioms of Lean's own library, which Mathlib's field of integers modulo a prime already uses.
-/
import GateProof.Curve
import GateProof.Model
import GateProof.Strict
import GateProof.Lock
import GateProof.Pick
import GateProof.Tight
import GateProof.Shown
import GateProof.Preimage
import GateProof.Tries
import GateProof.Choices
import GateProof.XCases
import GateProof.XParse
import GateProof.Contracts
import GateProof.Schedule
import GateProof.Pool
import GateProof.PoolScript
import GateProof.PoolBound
import GateProof.PoolLock
import GateProof.PoolParty
import GateProof.PoolBanked
import GateProof.Exact
import GateProof.Secp
import GateProof.SecpPrime
import GateProof.Width
import GateProof.Chain
import GateProof.ChainScript
import GateProof.ChainTen
import GateProof.NoClamp
import GateProof.ChainNoClamp64
import GateProof.ChainNoClamp68
import GateProof.ChainNoClamp72
import GateProof.ChainNoClamp76
import GateProof.ChainNoClamp80
import GateProof.ChainNoClamp84
import GateProof.ChainNoClamp88
import GateProof.ChainNoClamp92
import GateProof.Pins
import GateProof.PinsBytes
import GateProof.PinsCount
import GateProof.PinsChance
import GateProof.PinsCases
import GateProof.PinLevel80
import GateProof.PinLevel88
import GateProof.PinLevel64
import GateProof.PinLevel72
import GateProof.PinLevel77
import GateProof.PinLevel79
import GateProof.PinLevel85
import GateProof.PinLevel87
import GateProof.PinLevel93
import GateProof.PinLevel95
import GateProof.PinLevel91
import GateProof.ChainFirst
import GateProof.TagFirstChance
import GateProof.TagLevel8
import GateProof.TagLevel9
import GateProof.TagFirstLevel64
import GateProof.TagFirstLevel72
import GateProof.TagFirstLevel77
import GateProof.TagFirstLevel79
import GateProof.TagFirstLevel80
import GateProof.TagFirstLevel85
import GateProof.TagFirstLevel87
import GateProof.TagFirstLevel88
import GateProof.TagFirstLevel93
import GateProof.TagFirstLevel95
import GateProof.TagFirstLevel96
import GateProof.TagFirstLevel100
import GateProof.TagFirstLevel104
import GateProof.TagFirstNear64
import GateProof.TagFirstNear72
import GateProof.TagFirstNear77
import GateProof.TagFirstNear79
import GateProof.TagFirstNear85
import GateProof.TagFirstNear87
import GateProof.TagFirstNear93
import GateProof.Hints

open Gate

-- S1 to S4
#print axioms verify_iff_recover
#print axioms verify_neg_s
#print axioms opening_verify_iff
#print axioms checks_T_iff
#print axioms owner_passes
-- S5 to S8
#print axioms same_first_number
#print axioms passes_same_first_number
#print axioms other_first_number_unique
#print axioms opposite_first_number
#print axioms other_type_unique_pair
-- S9 and S10
#print axioms derIntLen_le_iff
#print axioms construction_len_iff
#print axioms card_nearSet
#print axioms card_passSet
#print axioms passSet_disjoint
#print axioms passAll_disjoint_of_apart
#print axioms card_table
-- S11
#print axioms card_intendedPairs
#print axioms gatePass_subset
#print axioms card_otherPairs_le
#print axioms gate_count
#print axioms card_otherTypeTuples_le
#print axioms gate_transaction
#print axioms gate_transaction_intended
-- on a curve
#print axioms verifyPt_iff
#print axioms FirstCoord.onlyPair
#print axioms FirstCoord.lam_le_two
#print axioms FirstCoord.lam_le_four
#print axioms gate_count_curve
#print axioms exchanged_keys
#print axioms not_short_of_long
-- the owner's side conditions
#print axioms owner_passes_strict_iff
#print axioms gate_count_strict
-- a signature of another type, with one pair of digests held fixed
#print axioms card_otherType_fixed_XY_le
#print axioms card_otherType_fixed_X'Y'_le
-- from a count to a chance
#print axioms chance_part
#print axioms chance_pi
#print axioms gate_chance
#print axioms gate_chance_two_digests
-- the lock
#print axioms GateSetup.chance_one
#print axioms GateSetup.chance_table
#print axioms lock_chance_one_opening
#print axioms lock_chance_owner
-- the script
#print axioms gateScript_accepts_iff
#print axioms gateScript_sound
#print axioms gateScript_txPass2
#print axioms run_pickOps
#print axioms TightGate.run_ops
#print axioms lock_accepts_iff
-- the script as emitted, from any witness
#print axioms drop_posX
#print axioms drop_posMid
#print axioms BGate.run_sound
#print axioms lock_sound
#print axioms lock_sound_bytes
-- the shown opening and the hidden ones
#print axioms gate_cases
#print axioms gate_three_cases
#print axioms inEvent_txPass
#print axioms lock_three_cases
#print axioms gateScript_sound_or_hash
#print axioms cellValue_inj
#print axioms card_cellValues
#print axioms chance_hidden_le
-- the signing preimage and repeated tries
#print axioms varint_inj
#print axioms serOuts_inj
#print axioms preimage_eq_iff
#print axioms preimage_code
#print axioms preimage_all_outputs
#print axioms preimage_ne_of_outputs_ne
#print axioms preimage_all_tx
#print axioms preimage_single
#print axioms preimage_single_no_output
#print axioms preimage_none
#print axioms chance_fibre_le
#print axioms chance_tries_le
#print axioms mem_txPass_iff
#print axioms gate_chance_given
#print axioms lock_chance_given
#print axioms lock_chance_tries
-- the owner with secret choices of the digests
#print axioms chance_inter_private_eq
#print axioms chance_inter_private_le
#print axioms chance_biUnion_ge
#print axioms chance_hit
#print axioms chance_hit_inter
#print axioms chance_firsts
#print axioms chance_seconds
#print axioms chance_pairs_ge
#print axioms ChoiceGate.ownerHit_passes
#print axioms owner_firsts_eq
#print axioms owner_seconds_eq
#print axioms owner_pairs_ge
#print axioms owner_le
#print axioms ChoiceGate.lower_le
#print axioms lock_owner_choices
#print axioms lock_choices_gap
-- the length test inside the second check
#print axioms run_foldedX
#print axioms run_foldedX_eq
#print axioms BGate.runF_eq
#print axioms runGatesF_eq
-- a script with branches, separators inside them and the alt stack
#print axioms xrun_append
#print axioms tree_run
#print axioms choice_from_any
#print axioms bankPick_from_any
#print axioms folded_from_any
#print axioms mid_from_any
#print axioms xgate_sound
#print axioms xgates_sound
#print axioms sched_from_any
#print axioms xlock_sound
#print axioms XGatesRun.altRead
#print axioms XGatesRun.altCaps_length
#print axioms XGatesRun.altCaps_met
-- the party with one spend at a lock with choices and schedules
#print axioms inEvent_of_checks
#print axioms xgate_cases
#print axioms xlock_cases
#print axioms sched_strict
#print axioms inEvent_passGiven
-- schedules: the owner and the party
#print axioms chance_schedules_ge
#print axioms lock_owner_schedules
#print axioms lock_owner_one_schedule
#print axioms lock_schedules_gap
-- research: a pool of openings with an order, and a digest shared by two gates
#print axioms pool_one_combination
#print axioms pool_owner_eq
#print axioms hit_disjoint
#print axioms chance_chain_intended
#print axioms chance_chain_le
-- a gate that asks for an exact length
#print axioms exactSigs_subset
#print axioms exactSigs_r0
#print axioms GateSetup.card_diffsExact
#print axioms hitsOn_exact_passes
#print axioms hitsOn_firsts_eq
#print axioms hitsOn_pairs_ge
#print axioms hitsOn_le
#print axioms lock_hitsOn
-- the layout of gate_lock.py: middle choices of 3 and 4, the length test in front, the schedules with OP_ROLL
#print axioms rollSecret_from_any
#print axioms mid_from_any
#print axioms front_from_any
#print axioms roll_from_any
#print axioms schedR_from_any
-- from bytes to a script of the model
#print axioms readOp_bytes
#print axioms parseSeq_bytes
#print axioms parse_bytes
#print axioms Prog.norm_bytes
#print axioms xrun_norm
#print axioms parse_eq_norm_bytes
-- the pool: what its count of the stack holds, and the owner when two families can pass together
#print axioms chosen_sublist
#print axioms famBlocks_from_any
#print axioms count_from_any
#print axioms poolBuilt_from_any
#print axioms poolSelect_from_any
#print axioms pool_exact_families
#print axioms card_commonPairs_le
#print axioms card_common_le
#print axioms hit_inter_same
#print axioms chance_hit_same_le
#print axioms GateSetup.diffs_subset
#print axioms owner_common_le
#print axioms prod_inter_le
#print axioms pool_owner_ge
-- the contracts with Bitcoin Core, by name
#print axioms CurveContract.equation
#print axioms lower_form
#print axioms Env.numberContract
#print axioms xlock_cases_named
#print axioms parsed_lock_runs
-- the lock with one pool of commitments for all gates: the script, and a party with one spend
#print axioms poolPick_from_any
#print axioms poolPicks_from_any
#print axioms pgate_sound
#print axioms pgates_sound
#print axioms poollock_sound
#print axioms poollock_used_nodup
#print axioms PGatesRun.places
#print axioms codes_ne
#print axioms poollock_codes
#print axioms pool_cases
#print axioms pool_party_le
#print axioms pool_party_tries
#print axioms card_exactDiffs
#print axioms pool_owner_exact
#print axioms pool_party_intended
-- the pool in two banks, and picks without the clamp
#print axioms banked_owner_le
#print axioms banked_owner_ge
#print axioms poolPickU_from_any
#print axioms poolPicksU_from_any
#print axioms pool_cases_core
#print axioms codes_of_run
#print axioms bpoollock_sound
#print axioms bpool_cases
#print axioms bpool_pool_from_any
#print axioms PGatesRun.places_unique
#print axioms bpool_codes_same
#print axioms bpoollock_codes
#print axioms BPoolLock.active_not_other
#print axioms bpool_other_bank
#print axioms bpoollock_sound_long
-- secp256k1
#print axioms secp_large_of_len
#print axioms same_first_coordinate
#print axioms secp_onlyPair
#print axioms pratt
#print axioms secpN_prime
#print axioms secp_gate_count
-- the lengths for a first number of any byte length
#print axioms sigLen_le_iff_w
#print axioms construction_len_iff_w
#print axioms shortSigs_r0_w
#print axioms exactSigs_r0_w
#print axioms gate_count_script_w
#print axioms gate_count_curve_w
#print axioms secp_onlyPair_w
#print axioms secp_gate_count_w
#print axioms halfGenR_len
#print axioms lenBoundW_21_58
#print axioms lenBoundW_21_59
#print axioms gate_chance_w
#print axioms two_mul_halfScalar
#print axioms half_setup
-- the chain: neighbouring gates share a digest
#print axioms chance_pairEvent_inter
#print axioms chance_pairEvent
#print axioms chance_chainHit
#print axioms chance_chain_forced
#print axioms chain_party_le
#print axioms chance_otherGiven_le
#print axioms chain_party_gates
#print axioms chain_party_tries
#print axioms chance_chainWay
#print axioms chain_owner_exact
#print axioms chain_banked_owner_le
#print axioms chain_banked_owner_ge
-- the script of the chain, and the lock without banks
#print axioms PGatesRun.chain_at
#print axioms PGatesRun.chain_shared
#print axioms PGatesRun.chain_places
#print axioms chain_codes_of_run
#print axioms PGatesRun.chain_unique
#print axioms chain_case3
#print axioms poollock_chain_codes
#print axioms bpoollock_chain_codes
#print axioms bpool_chain_codes_same
#print axioms CPoolLock.prog_all
#print axioms cpoollock_sound
#print axioms cpoollock_sound_long
#print axioms cpool_cases
#print axioms cpoollock_chain_codes
#print axioms outOfPool_next_fails
#print axioms cpool_bytes_sound
#print axioms cpool_bytes_chain
-- the ten gates of the chain, as bytes, checked by the kernel
#print axioms ChainTen.bytes_eq
#print axioms ChainTen.parse_eq
#print axioms ChainTen.valid
#print axioms ChainTen.long
#print axioms ChainTen.chain
#print axioms ChainTen.shape
#print axioms ChainTen.sound
-- the P2WSH lock without a clamp (qsb2/p2wsh.py), and contract 5
#print axioms KeyLengthContract.none_of_len
#print axioms KeyLengthContract.none_20
#print axioms unIdx_nil
#print axioms eraseIdx_app
#print axioms npick_keep
#print axioms npicks_keep
#print axioms npick_from_any
#print axioms npicks_from_any
#print axioms unIdx_rebuild
#print axioms iflat_H
#print axioms nfirst_gate_fails
#print axioms nlast_below_fails
#print axioms npoollock_sound
#print axioms npoollock_sound_contracts
#print axioms npool_cases
#print axioms npoollock_chain_codes
#print axioms npool_bytes_sound
#print axioms npool_bytes_chain
-- the eight levels of qsb2/p2wsh.py without a clamp, as bytes, checked by the kernel
#print axioms ChainNoClamp64.bytes_eq
#print axioms ChainNoClamp64.parse_eq
#print axioms ChainNoClamp64.valid
#print axioms ChainNoClamp64.len20
#print axioms ChainNoClamp64.chain
#print axioms ChainNoClamp64.shape
#print axioms ChainNoClamp64.sound
#print axioms ChainNoClamp68.bytes_eq
#print axioms ChainNoClamp68.parse_eq
#print axioms ChainNoClamp68.valid
#print axioms ChainNoClamp68.len20
#print axioms ChainNoClamp68.chain
#print axioms ChainNoClamp68.shape
#print axioms ChainNoClamp68.sound
#print axioms ChainNoClamp72.bytes_eq
#print axioms ChainNoClamp72.parse_eq
#print axioms ChainNoClamp72.valid
#print axioms ChainNoClamp72.len20
#print axioms ChainNoClamp72.chain
#print axioms ChainNoClamp72.shape
#print axioms ChainNoClamp72.sound
#print axioms ChainNoClamp76.bytes_eq
#print axioms ChainNoClamp76.parse_eq
#print axioms ChainNoClamp76.valid
#print axioms ChainNoClamp76.len20
#print axioms ChainNoClamp76.chain
#print axioms ChainNoClamp76.shape
#print axioms ChainNoClamp76.sound
#print axioms ChainNoClamp80.bytes_eq
#print axioms ChainNoClamp80.parse_eq
#print axioms ChainNoClamp80.valid
#print axioms ChainNoClamp80.len20
#print axioms ChainNoClamp80.chain
#print axioms ChainNoClamp80.shape
#print axioms ChainNoClamp80.sound
#print axioms ChainNoClamp84.bytes_eq
#print axioms ChainNoClamp84.parse_eq
#print axioms ChainNoClamp84.valid
#print axioms ChainNoClamp84.len20
#print axioms ChainNoClamp84.chain
#print axioms ChainNoClamp84.shape
#print axioms ChainNoClamp84.sound
#print axioms ChainNoClamp88.bytes_eq
#print axioms ChainNoClamp88.parse_eq
#print axioms ChainNoClamp88.valid
#print axioms ChainNoClamp88.len20
#print axioms ChainNoClamp88.chain
#print axioms ChainNoClamp88.shape
#print axioms ChainNoClamp88.sound
#print axioms ChainNoClamp92.bytes_eq
#print axioms ChainNoClamp92.parse_eq
#print axioms ChainNoClamp92.valid
#print axioms ChainNoClamp92.len20
#print axioms ChainNoClamp92.chain
#print axioms ChainNoClamp92.shape
#print axioms ChainNoClamp92.sound
-- the P2WSH lock with pins (qsb2/p2wsh_pins.py): the model and claim 1
#print axioms prun_append
#print axioms prun_base
#print axioms copy_from_any
#print axioms addOps_from_any
#print axioms tagOps_from_any
#print axioms roll_top_from_any
#print axioms half1_keep
#print axioms half2_keep
#print axioms pinPos_keep
#print axioms ppicks_keep
#print axioms half1_honest
#print axioms half2_honest
#print axioms pinPos_honest
#print axioms ppicks_from_any
#print axioms pcnt_succ
#print axioms pcnt_eq
#print axioms pinRun_perm
#print axioms pinRun_length
#print axioms unPin_nil
#print axioms unPin_rebuild
#print axioms pflat_at
#print axioms pinlock_sound
-- the lock with pins as bytes
#print axioms readPOp_bytes
#print axioms pparseSeq_bytes
#print axioms pparse_bytes
#print axioms POp.norm_bytes
#print axioms pstep_norm
#print axioms prun_norm
#print axioms norm_flatMap_bytes
#print axioms pin_bytes_sound
#print axioms pinlock_chain_codes
#print axioms pin_bytes_chain
-- claim 3: the count of arrangements
#print axioms orders_cons
#print axioms orders_perm
#print axioms mem_orders
#print axioms orders_nodup
#print axioms orders_countP_cons
#print axioms orders_length
#print axioms pwalk_unpinned
#print axioms arrangements_eq
#print axioms arrangements_ge
-- claims 2 and 3: a party with one spend, and contract 6
#print axioms pinRun_pwalk
#print axioms pmap_id'
#print axioms pin_party
-- claim 4: the chance
#print axioms width_covers_55
#print axioms chain_party_le_admitted
#print axioms chain_party_gates_admitted
#print axioms chain_party_tries_admitted
#print axioms ofOrder_injective
#print axioms admittedSet_injective
#print axioms admittedSet_card_le
#print axioms ofOrder_mem_admittedSet
#print axioms chain_party_pins
#print axioms chain_party_pins_tries
-- claim 4 with several gates apart in the second part
#print axioms pairsEvent_update
#print axioms chance_pairsEvent
#print axioms farApart_places
#print axioms farGates_injective
#print axioms chain_party_le_far
#print axioms chain_party_gates_far
#print axioms chain_party_tries_far
#print axioms chain_party_pins_far
#print axioms chain_party_pins_far_tries
-- levels 80 and 88 of qsb2/p2wsh_pins.py, as bytes, checked by the kernel
#print axioms PinLevel80.bytes_eq
#print axioms PinLevel80.parse_eq
#print axioms PinLevel80.valid
#print axioms PinLevel80.len20
#print axioms PinLevel80.chain
#print axioms PinLevel80.shape
#print axioms PinLevel80.sound
#print axioms PinLevel88.bytes_eq
#print axioms PinLevel88.parse_eq
#print axioms PinLevel88.valid
#print axioms PinLevel88.len20
#print axioms PinLevel88.chain
#print axioms PinLevel88.shape
#print axioms PinLevel88.sound

-- the second part of the bound in the quoted form: the first gate that passes by another signature
#print axioms firstOther_update
#print axioms chance_firstOther
#print axioms chain_party_le_first
#print axioms chain_party_le_first_perms
#print axioms chain_party_gates_first
#print axioms chain_party_tries_first
#print axioms chain_party_pins_first
#print axioms chain_party_pins_first_tries
-- levels 64 and 72 of the PQSB repository, 77, 79, 85, 87 and 93 of qsb2/p2wsh_pins.py at 36660a8, 95 of the PQSB repository,
-- and the paper's third SegWit profile (91), as bytes
#print axioms PinLevel64.bytes_eq
#print axioms PinLevel64.parse_eq
#print axioms PinLevel64.valid
#print axioms PinLevel64.len20
#print axioms PinLevel64.chain
#print axioms PinLevel64.shape
#print axioms PinLevel64.sound
#print axioms PinLevel72.bytes_eq
#print axioms PinLevel72.parse_eq
#print axioms PinLevel72.valid
#print axioms PinLevel72.len20
#print axioms PinLevel72.chain
#print axioms PinLevel72.shape
#print axioms PinLevel72.sound
#print axioms PinLevel77.bytes_eq
#print axioms PinLevel77.parse_eq
#print axioms PinLevel77.valid
#print axioms PinLevel77.len20
#print axioms PinLevel77.chain
#print axioms PinLevel77.shape
#print axioms PinLevel77.sound
#print axioms PinLevel79.bytes_eq
#print axioms PinLevel79.parse_eq
#print axioms PinLevel79.valid
#print axioms PinLevel79.len20
#print axioms PinLevel79.chain
#print axioms PinLevel79.shape
#print axioms PinLevel79.sound
#print axioms PinLevel85.bytes_eq
#print axioms PinLevel85.parse_eq
#print axioms PinLevel85.valid
#print axioms PinLevel85.len20
#print axioms PinLevel85.chain
#print axioms PinLevel85.shape
#print axioms PinLevel85.sound
#print axioms PinLevel87.bytes_eq
#print axioms PinLevel87.parse_eq
#print axioms PinLevel87.valid
#print axioms PinLevel87.len20
#print axioms PinLevel87.chain
#print axioms PinLevel87.shape
#print axioms PinLevel87.sound
#print axioms PinLevel93.bytes_eq
#print axioms PinLevel93.parse_eq
#print axioms PinLevel93.valid
#print axioms PinLevel93.len20
#print axioms PinLevel93.chain
#print axioms PinLevel93.shape
#print axioms PinLevel93.sound
#print axioms PinLevel95.bytes_eq
#print axioms PinLevel95.parse_eq
#print axioms PinLevel95.valid
#print axioms PinLevel95.len20
#print axioms PinLevel95.chain
#print axioms PinLevel95.shape
#print axioms PinLevel95.sound
#print axioms PinLevel91.bytes_eq
#print axioms PinLevel91.parse_eq
#print axioms PinLevel91.valid
#print axioms PinLevel91.len20
#print axioms PinLevel91.chain
#print axioms PinLevel91.shape
#print axioms PinLevel91.sound

-- the candidate with tags over groups, checked first, interleaved: claim 1, the model and the program
#print axioms IntContract.short
#print axioms IntContract.numOf_some
#print axioms IntContract.numOf_ofInt
#print axioms irun_append
#print axioms irun_base
#print axioms fetchStep_any
#print axioms vroll_any
#print axioms tagchk_any
#print axioms hchk_any
#print axioms join3_case
#print axioms join_any
#print axioms stepsOps_append
#print axioms stepsOps_cons
#print axioms genFetches_count
#print axioms forall2_left
#print axioms get_three_ge
#print axioms get_three_lt
#print axioms get_three_past
#print axioms rev_read
#print axioms named_read
#print axioms nodup_idxOf_get
#print axioms nodup_erase_get
#print axioms forall2_map_left
#print axioms twalkJoins_of_inv
#print axioms long_not_num
#print axioms fetches_keep
#print axioms vroll_three
#print axioms genEv_grp_top
#print axioms grp_keep
#print axioms look_keep
#print axioms free_keep
#print axioms genEv_pool
#print axioms evOK_pool
#print axioms ev_keep
#print axioms evs_keep
#print axioms genFetches_below
#print axioms foldl_erase_nodup
#print axioms foldl_erase_mem
#print axioms fetches_honest
#print axioms grp_honest
#print axioms look_honest
#print axioms free_honest
#print axioms evs_honest
#print axioms twf_length
#print axioms genEvs_pool
#print axioms cstepEvs_length
#print axioms twalkRun_left
#print axioms twalkRun_done
#print axioms twalkRun_grps
#print axioms layout_prefix
#print axioms flat_length
#print axioms belowEnd_length
#print axioms tlock_sound
-- the candidate given as bytes
#print axioms readIOp_bytes
#print axioms tparseSeq_bytes
#print axioms tparse_bytes
#print axioms IOp.norm_bytes
#print axioms istep_norm
#print axioms irun_norm
#print axioms inorm_flatMap_bytes
#print axioms tag_bytes_sound
#print axioms tlock_chain_codes
#print axioms tag_bytes_chain
-- claims 2 and 3: the walk and a party with one spend
#print axioms twalkRun_perm
#print axioms takenOf_perm
#print axioms twalkRun_congr
#print axioms belowEnd_rev
#print axioms flat_blocks
#print axioms idxOf_lt_of_mem
#print axioms get_idxOf_self
#print axioms getD_idxOf
#print axioms idxOf_inj
#print axioms orders_of_injective
#print axioms tag_party
-- claim 4: the chance
#print axioms ofOrderN_injective
#print axioms admittedT_injective
#print axioms filter_any_le
#print axioms admittedT_card_le
#print axioms chain_party_tag_first
#print axioms chain_party_tag_first_tries
#print axioms ofOrderN_mem_admittedT
-- the two layouts of research/tagfirst at 33dbd7b, as bytes, checked by the kernel
#print axioms TagLevel8.bytes_eq
#print axioms TagLevel8.parse_eq
#print axioms TagLevel8.ok
#print axioms TagLevel8.cover
#print axioms TagLevel8.nodup
#print axioms TagLevel8.len20
#print axioms TagLevel8.chain
#print axioms TagLevel8.shape
#print axioms TagLevel8.sound
#print axioms TagLevel9.bytes_eq
#print axioms TagLevel9.parse_eq
#print axioms TagLevel9.ok
#print axioms TagLevel9.cover
#print axioms TagLevel9.nodup
#print axioms TagLevel9.len20
#print axioms TagLevel9.chain
#print axioms TagLevel9.shape
#print axioms TagLevel9.sound
-- the levels of research/tagfirst/levels/levels.json (branch tagfirst-levels), as bytes, checked by the kernel
#print axioms TagFirstLevel64.bytes_eq
#print axioms TagFirstLevel64.parse_eq
#print axioms TagFirstLevel64.ok
#print axioms TagFirstLevel64.cover
#print axioms TagFirstLevel64.nodup
#print axioms TagFirstLevel64.len20
#print axioms TagFirstLevel64.chain
#print axioms TagFirstLevel64.shape
#print axioms TagFirstLevel64.sound
#print axioms TagFirstLevel72.bytes_eq
#print axioms TagFirstLevel72.parse_eq
#print axioms TagFirstLevel72.ok
#print axioms TagFirstLevel72.cover
#print axioms TagFirstLevel72.nodup
#print axioms TagFirstLevel72.len20
#print axioms TagFirstLevel72.chain
#print axioms TagFirstLevel72.shape
#print axioms TagFirstLevel72.sound
#print axioms TagFirstLevel77.bytes_eq
#print axioms TagFirstLevel77.parse_eq
#print axioms TagFirstLevel77.ok
#print axioms TagFirstLevel77.cover
#print axioms TagFirstLevel77.nodup
#print axioms TagFirstLevel77.len20
#print axioms TagFirstLevel77.chain
#print axioms TagFirstLevel77.shape
#print axioms TagFirstLevel77.sound
#print axioms TagFirstLevel79.bytes_eq
#print axioms TagFirstLevel79.parse_eq
#print axioms TagFirstLevel79.ok
#print axioms TagFirstLevel79.cover
#print axioms TagFirstLevel79.nodup
#print axioms TagFirstLevel79.len20
#print axioms TagFirstLevel79.chain
#print axioms TagFirstLevel79.shape
#print axioms TagFirstLevel79.sound
#print axioms TagFirstLevel80.bytes_eq
#print axioms TagFirstLevel80.parse_eq
#print axioms TagFirstLevel80.ok
#print axioms TagFirstLevel80.cover
#print axioms TagFirstLevel80.nodup
#print axioms TagFirstLevel80.len20
#print axioms TagFirstLevel80.chain
#print axioms TagFirstLevel80.shape
#print axioms TagFirstLevel80.sound
#print axioms TagFirstLevel85.bytes_eq
#print axioms TagFirstLevel85.parse_eq
#print axioms TagFirstLevel85.ok
#print axioms TagFirstLevel85.cover
#print axioms TagFirstLevel85.nodup
#print axioms TagFirstLevel85.len20
#print axioms TagFirstLevel85.chain
#print axioms TagFirstLevel85.shape
#print axioms TagFirstLevel85.sound
#print axioms TagFirstLevel87.bytes_eq
#print axioms TagFirstLevel87.parse_eq
#print axioms TagFirstLevel87.ok
#print axioms TagFirstLevel87.cover
#print axioms TagFirstLevel87.nodup
#print axioms TagFirstLevel87.len20
#print axioms TagFirstLevel87.chain
#print axioms TagFirstLevel87.shape
#print axioms TagFirstLevel87.sound
#print axioms TagFirstLevel88.bytes_eq
#print axioms TagFirstLevel88.parse_eq
#print axioms TagFirstLevel88.ok
#print axioms TagFirstLevel88.cover
#print axioms TagFirstLevel88.nodup
#print axioms TagFirstLevel88.len20
#print axioms TagFirstLevel88.chain
#print axioms TagFirstLevel88.shape
#print axioms TagFirstLevel88.sound
#print axioms TagFirstLevel93.bytes_eq
#print axioms TagFirstLevel93.parse_eq
#print axioms TagFirstLevel93.ok
#print axioms TagFirstLevel93.cover
#print axioms TagFirstLevel93.nodup
#print axioms TagFirstLevel93.len20
#print axioms TagFirstLevel93.chain
#print axioms TagFirstLevel93.shape
#print axioms TagFirstLevel93.sound
#print axioms TagFirstLevel95.bytes_eq
#print axioms TagFirstLevel95.parse_eq
#print axioms TagFirstLevel95.ok
#print axioms TagFirstLevel95.cover
#print axioms TagFirstLevel95.nodup
#print axioms TagFirstLevel95.len20
#print axioms TagFirstLevel95.chain
#print axioms TagFirstLevel95.shape
#print axioms TagFirstLevel95.sound
#print axioms TagFirstLevel96.bytes_eq
#print axioms TagFirstLevel96.parse_eq
#print axioms TagFirstLevel96.ok
#print axioms TagFirstLevel96.cover
#print axioms TagFirstLevel96.nodup
#print axioms TagFirstLevel96.len20
#print axioms TagFirstLevel96.chain
#print axioms TagFirstLevel96.shape
#print axioms TagFirstLevel96.sound
#print axioms TagFirstLevel100.bytes_eq
#print axioms TagFirstLevel100.parse_eq
#print axioms TagFirstLevel100.ok
#print axioms TagFirstLevel100.cover
#print axioms TagFirstLevel100.nodup
#print axioms TagFirstLevel100.len20
#print axioms TagFirstLevel100.chain
#print axioms TagFirstLevel100.shape
#print axioms TagFirstLevel100.sound
#print axioms TagFirstLevel104.bytes_eq
#print axioms TagFirstLevel104.parse_eq
#print axioms TagFirstLevel104.ok
#print axioms TagFirstLevel104.cover
#print axioms TagFirstLevel104.nodup
#print axioms TagFirstLevel104.len20
#print axioms TagFirstLevel104.chain
#print axioms TagFirstLevel104.shape
#print axioms TagFirstLevel104.sound
#print axioms TagFirstNear64.bytes_eq
#print axioms TagFirstNear64.parse_eq
#print axioms TagFirstNear64.ok
#print axioms TagFirstNear64.cover
#print axioms TagFirstNear64.nodup
#print axioms TagFirstNear64.len20
#print axioms TagFirstNear64.chain
#print axioms TagFirstNear64.shape
#print axioms TagFirstNear64.sound
#print axioms TagFirstNear72.bytes_eq
#print axioms TagFirstNear72.parse_eq
#print axioms TagFirstNear72.ok
#print axioms TagFirstNear72.cover
#print axioms TagFirstNear72.nodup
#print axioms TagFirstNear72.len20
#print axioms TagFirstNear72.chain
#print axioms TagFirstNear72.shape
#print axioms TagFirstNear72.sound
#print axioms TagFirstNear77.bytes_eq
#print axioms TagFirstNear77.parse_eq
#print axioms TagFirstNear77.ok
#print axioms TagFirstNear77.cover
#print axioms TagFirstNear77.nodup
#print axioms TagFirstNear77.len20
#print axioms TagFirstNear77.chain
#print axioms TagFirstNear77.shape
#print axioms TagFirstNear77.sound
#print axioms TagFirstNear79.bytes_eq
#print axioms TagFirstNear79.parse_eq
#print axioms TagFirstNear79.ok
#print axioms TagFirstNear79.cover
#print axioms TagFirstNear79.nodup
#print axioms TagFirstNear79.len20
#print axioms TagFirstNear79.chain
#print axioms TagFirstNear79.shape
#print axioms TagFirstNear79.sound
#print axioms TagFirstNear85.bytes_eq
#print axioms TagFirstNear85.parse_eq
#print axioms TagFirstNear85.ok
#print axioms TagFirstNear85.cover
#print axioms TagFirstNear85.nodup
#print axioms TagFirstNear85.len20
#print axioms TagFirstNear85.chain
#print axioms TagFirstNear85.shape
#print axioms TagFirstNear85.sound
#print axioms TagFirstNear87.bytes_eq
#print axioms TagFirstNear87.parse_eq
#print axioms TagFirstNear87.ok
#print axioms TagFirstNear87.cover
#print axioms TagFirstNear87.nodup
#print axioms TagFirstNear87.len20
#print axioms TagFirstNear87.chain
#print axioms TagFirstNear87.shape
#print axioms TagFirstNear87.sound
#print axioms TagFirstNear93.bytes_eq
#print axioms TagFirstNear93.parse_eq
#print axioms TagFirstNear93.ok
#print axioms TagFirstNear93.cover
#print axioms TagFirstNear93.nodup
#print axioms TagFirstNear93.len20
#print axioms TagFirstNear93.chain
#print axioms TagFirstNear93.shape
#print axioms TagFirstNear93.sound
-- search hints: the setup rule from the high parts, the search's test over a hint's range
#print axioms apart_of_hints
#print axioms hints_apart
#print axioms inRange_of_hint
#print axioms fold_step
#print axioms lip_le
#print axioms between_of_tight
#print axioms hint_range
#print axioms near_iff_fold
#print axioms hint_exact
#print axioms chance_hidden_hint_le
