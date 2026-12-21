-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgentProofs

/-! Prints the axioms each theorem in `LeanAgentProofs` depends on. Not part of the library; run it with
`lake env lean proofs/Axioms.lean` after `lake build LeanAgentProofs`. Every line should list only
`propext`, `Classical.choice`, and `Quot.sound` (or no axioms). -/

-- LeanAgentProofs.Compaction
#print axioms LeanAgentProofs.Compaction.isCutRole_eq
#print axioms LeanAgentProofs.Compaction.applyEdit_size_le
#print axioms LeanAgentProofs.Compaction.contextMessages_size_le
#print axioms LeanAgentProofs.Compaction.projectEntries_size
#print axioms LeanAgentProofs.Compaction.projectEntries_msgs_size_le
#print axioms LeanAgentProofs.Compaction.forIn_option_inv
#print axioms LeanAgentProofs.Compaction.loop_option_inv
#print axioms LeanAgentProofs.Compaction.ite_some
#print axioms LeanAgentProofs.Compaction.drop_flatMap_skip
#print axioms LeanAgentProofs.Compaction.extract_flatMap_toList
#print axioms LeanAgentProofs.prepareCompaction_firstKept

-- LeanAgentProofs.Transcript
#print axioms LeanAgentProofs.Transcript.mem_leadingResultIds_append
#print axioms LeanAgentProofs.Transcript.leadingResultIds_map_append
#print axioms LeanAgentProofs.Transcript.leadingResultIds_map
#print axioms LeanAgentProofs.Transcript.leadingResultIds_results_append
#print axioms LeanAgentProofs.Transcript.Paired.append
#print axioms LeanAgentProofs.Transcript.Paired.of_noAssistant
#print axioms LeanAgentProofs.Transcript.forIn_bind_inv
#print axioms LeanAgentProofs.Transcript.Attached.mono
#print axioms LeanAgentProofs.Transcript.Attached.append
#print axioms LeanAgentProofs.Transcript.Attached.of_systems
#print axioms LeanAgentProofs.Transcript.Attached.results
#print axioms LeanAgentProofs.Transcript.leadingResultIds_append_of_noResultHead
#print axioms LeanAgentProofs.Transcript.NodupRuns.append
#print axioms LeanAgentProofs.Transcript.NodupRuns.of_noAssistant
#print axioms LeanAgentProofs.Transcript.leadingResultIds_of_systems
#print axioms LeanAgentProofs.Transcript.noResultHead_of_systems
#print axioms LeanAgentProofs.Transcript.noAssistant_of_systems
#print axioms LeanAgentProofs.Transcript.Good.append_single
#print axioms LeanAgentProofs.Transcript.Good.append_systems
#print axioms LeanAgentProofs.Transcript.missing_foldl
#print axioms LeanAgentProofs.Transcript.missingCalls_spec
#print axioms LeanAgentProofs.Transcript.noAssistant_map_toolResult
#print axioms LeanAgentProofs.Transcript.noAssistant_append
#print axioms LeanAgentProofs.Transcript.mem_callIds_of_mem
#print axioms LeanAgentProofs.Transcript.flush_good
#print axioms LeanAgentProofs.Transcript.replayable_of
#print axioms LeanAgentProofs.Transcript.PassInv.closed
#print axioms LeanAgentProofs.Transcript.PassInv.assistant
#print axioms LeanAgentProofs.Transcript.PassInv.user
#print axioms LeanAgentProofs.Transcript.PassInv.toolResult
#print axioms LeanAgentProofs.Transcript.PassInv.hold
#print axioms LeanAgentProofs.Transcript.PassInv.system
#print axioms LeanAgentProofs.Transcript.transformMessages_good_list
#print axioms LeanAgentProofs.Transcript.exists_of_mem_leadingResultIds
#print axioms LeanAgentProofs.Transcript.Paired.answered
#print axioms LeanAgentProofs.Transcript.Paired.run_mem
#print axioms LeanAgentProofs.Transcript.Attached.tail
#print axioms LeanAgentProofs.Transcript.Attached.leading
#print axioms LeanAgentProofs.Transcript.Attached.run_ids
#print axioms LeanAgentProofs.Transcript.NodupRuns.run_nodup
#print axioms LeanAgentProofs.Transcript.Attached.result_source
#print axioms LeanAgentProofs.Transcript.mem_callIds
#print axioms LeanAgentProofs.Transcript.exists_toolCall_of_mem_callIds
#print axioms LeanAgentProofs.transformMessages_toolCall_answered
#print axioms LeanAgentProofs.transformMessages_result_has_call
#print axioms LeanAgentProofs.transformMessages_exactly_one_result
#print axioms LeanAgentProofs.transformMessages_no_failed_turns
#print axioms LeanAgentProofs.transformMessages_drops_orphan_result
#print axioms LeanAgentProofs.transformMessages_drops_duplicate_result

-- LeanAgentProofs.Session
#print axioms LeanAgentProofs.Session.loop_inv_id
#print axioms LeanAgentProofs.Session.loop_bind_id
#print axioms LeanAgentProofs.Session.find?_id
#print axioms LeanAgentProofs.Session.BranchInv.step
#print axioms LeanAgentProofs.branch_spec
#print axioms LeanAgentProofs.Content.ofJson_encode
#print axioms LeanAgentProofs.Session.contentOf_eq
#print axioms LeanAgentProofs.Session.filterMap_ofJson_encode
#print axioms LeanAgentProofs.Message.ofJson_user
#print axioms LeanAgentProofs.Message.ofJson_toolResult
#print axioms LeanAgentProofs.Session.eraseDups_of_nodup
#print axioms LeanAgentProofs.Session.filterMap_congr
#print axioms LeanAgentProofs.Session.decSection
#print axioms LeanAgentProofs.Session.orderSections_ofList
#print axioms LeanAgentProofs.Session.fromJson_toJson_strings
#print axioms LeanAgentProofs.Session.fromJson_arr_json
#print axioms LeanAgentProofs.Session.sys_lookup
#print axioms LeanAgentProofs.Session.sys_sections
#print axioms LeanAgentProofs.Session.sys_sectionOrder
#print axioms LeanAgentProofs.Session.sys_toolsAdded
#print axioms LeanAgentProofs.Session.sys_toolsRemoved
#print axioms LeanAgentProofs.Session.currentTools_map
#print axioms LeanAgentProofs.Session.currentSections_map
#print axioms LeanAgentProofs.Session.filterMap_map_congr
#print axioms LeanAgentProofs.Session.currentSystemMessage_map
#print axioms LeanAgentProofs.Session.assistant_role
#print axioms LeanAgentProofs.Message.ofJson_system
#print axioms LeanAgentProofs.Session.systemPart_reload
#print axioms LeanAgentProofs.currentSystemMessage_reload
#print axioms LeanAgentProofs.shipped_sections_order_kept
#print axioms LeanAgentProofs.older_sections_order
#print axioms LeanAgentProofs.selectSessions_cwd
#print axioms LeanAgentProofs.selectSessions_complete
#print axioms LeanAgentProofs.encodeCwd_collision

-- LeanAgentProofs.Truncation
#print axioms LeanAgentProofs.Truncation.forIn_id_inv
#print axioms LeanAgentProofs.Truncation.utf8ByteSize_intercalate_append
#print axioms LeanAgentProofs.Truncation.utf8ByteSize_intercalate_cons
#print axioms LeanAgentProofs.truncateHead_spec
#print axioms LeanAgentProofs.truncateHead_content_size_le
#print axioms LeanAgentProofs.Truncation.utf8ByteSize_ofList
#print axioms LeanAgentProofs.Truncation.utf8ByteSize_eq_bytesOf
#print axioms LeanAgentProofs.Truncation.go_spec
#print axioms LeanAgentProofs.tailWithinBytes_size_le
#print axioms LeanAgentProofs.tailWithinBytes_suffix
#print axioms LeanAgentProofs.tailWithinBytes_of_le
#print axioms LeanAgentProofs.Truncation.tailLines_eq
#print axioms LeanAgentProofs.truncateTail_spec
#print axioms LeanAgentProofs.truncateTail_content_size_le
#print axioms LeanAgentProofs.truncateTail_outputBytes_le
#print axioms LeanAgentProofs.Truncation.splitOn_emoji
#print axioms LeanAgentProofs.Truncation.splitOn_a_emoji
#print axioms LeanAgentProofs.truncateTail_emoji_two_bytes
#print axioms LeanAgentProofs.truncateTail_emoji_four_bytes

-- LeanAgentProofs.Providers
#print axioms LeanAgentProofs.clampMaxTokens_pos
#print axioms LeanAgentProofs.clampMaxTokens_le
#print axioms LeanAgentProofs.clampMaxTokens_fits
#print axioms LeanAgentProofs.Providers.mergeHeaders_eq
#print axioms LeanAgentProofs.Providers.headerStep_nodup
#print axioms LeanAgentProofs.Providers.mem_foldl_headerStep
#print axioms LeanAgentProofs.mergeHeaders_nodup
#print axioms LeanAgentProofs.mergeHeaders_last_wins
#print axioms LeanAgentProofs.mergeHeaders_sound

-- LeanAgentProofs.ToolCalls
#print axioms LeanAgentProofs.parseToolArguments_obj
#print axioms LeanAgentProofs.parseToolArguments_error_iff
#print axioms LeanAgentProofs.validateToolArguments_argumentsError
#print axioms LeanAgentProofs.parseToolArguments_rejected
#print axioms LeanAgentProofs.normalizeToolCallId_length
#print axioms LeanAgentProofs.normalizeToolCallId_chars
#print axioms LeanAgentProofs.normalizeToolCallId_of_valid
#print axioms LeanAgentProofs.shouldTerminateToolBatch_iff

-- LeanAgentProofs.Bedrock
#print axioms LeanAgentProofs.isRegionName_chars
#print axioms LeanAgentProofs.arnRegion_isRegionName
#print axioms LeanAgentProofs.bearerEndpoint_regional
#print axioms LeanAgentProofs.bearerEndpoint_pinned

-- LeanAgentProofs.SystemSnapshot
#print axioms LeanAgentProofs.Snapshot.forIn_id_yield
#print axioms LeanAgentProofs.Snapshot.currentSections_eq
#print axioms LeanAgentProofs.Snapshot.currentTools_eq
#print axioms LeanAgentProofs.Snapshot.keysNodup_upsert
#print axioms LeanAgentProofs.Snapshot.keysNodup_filter
#print axioms LeanAgentProofs.Snapshot.keysNodup_foldl
#print axioms LeanAgentProofs.Snapshot.currentSections_nodup
#print axioms LeanAgentProofs.Snapshot.currentTools_nodup
#print axioms LeanAgentProofs.Snapshot.foldl_upsert_fresh
#print axioms LeanAgentProofs.currentSystemSnapshot_sections
#print axioms LeanAgentProofs.currentSystemSnapshot_tools
#print axioms LeanAgentProofs.Snapshot.intercalate_nested
#print axioms LeanAgentProofs.Snapshot.intercalate_eq_empty
#print axioms LeanAgentProofs.Snapshot.currentSystemMessage_eq_render
#print axioms LeanAgentProofs.Snapshot.currentSystemSnapshot_eq
#print axioms LeanAgentProofs.Snapshot.contentsOf_ne_empty
#print axioms LeanAgentProofs.currentSystemSnapshot_render
#print axioms LeanAgentProofs.Snapshot.foldl_nonsystem
#print axioms LeanAgentProofs.Snapshot.secMsg_nonsystem
#print axioms LeanAgentProofs.Snapshot.toolMsg_nonsystem
#print axioms LeanAgentProofs.currentSystemSnapshot_context
#print axioms LeanAgentProofs.currentSystemSnapshot_stored
