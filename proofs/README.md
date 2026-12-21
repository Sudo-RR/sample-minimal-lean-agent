# Proofs

Machine-checked properties of the lean-agent harness. Every theorem is about the shipped `LeanAgent`
definitions: the proof files import `LeanAgent` and reason about its functions directly, with no copies.

The first round of proofs found four properties that were false: orphan and duplicate tool
results, system prompt section order after a reload, `truncateTail` exceeding its byte limit,
and sessions of different directories sharing a session directory. Each is now fixed in `LeanAgent/`
and proved, and is marked **Fixed** below. Section 11 was added after a later review found that
a stored model id could choose the host of a Bedrock request, and section 12 after one found that
a compaction made the next run send every system prompt section again.
[Changes to `LeanAgent/`](#changes-to-leanagent) lists the edits; `Tests.lean` has a regression
test for each.

## Checking

From the package directory:

```sh
lake build LeanAgentProofs                          # builds and checks every proof
lake env lean proofs/Axioms.lean             # prints the axioms each theorem uses
grep -rnE 'sor[r]y|adm[i]t|native_[d]ecide' proofs   # prints nothing
```

The brackets in the `grep` pattern stop it from matching this README.

`lake build` (the default target, `lean-agent`) and `lake test` do not build the proofs.

The axioms output lists only `propext`, `Classical.choice`, and `Quot.sound` (some theorems use
fewer). No proof is left unfinished or checked by compiled code, and no axioms are added.
Concrete examples are checked with `decide +kernel`, which has the kernel evaluate the
definitions and adds no axioms.

Lean 4.31 compiles `while` loops to `whileM`, which has an unfolding lemma
(`Lean.Loop.forIn_eq_of_monadTail`). Functions with `while` loops can therefore be proved about,
but the kernel cannot evaluate them. It cannot evaluate `String.splitOn` (well-founded
recursion) either, so the truncation examples unfold it by hand. `partial`
functions (such as `checkSchema` in `LeanAgent/Validate.lean`) and `IO` functions are out of reach, so
the properties below are stated for the pure functions they call.

`private% Mod Name` (in `LeanAgentProofs/Private.lean`) names a private `LeanAgent` helper, such as
`LeanAgent.isCutRole`, so that proofs can unfold it.

| File | Covers |
|---|---|
| `LeanAgentProofs/Compaction.lean` | 1 |
| `LeanAgentProofs/Transcript.lean` | 2 |
| `LeanAgentProofs/Session.lean` | 3, 4, 10 |
| `LeanAgentProofs/Truncation.lean` | 5 |
| `LeanAgentProofs/Providers.lean` | 6, 7 |
| `LeanAgentProofs/ToolCalls.lean` | 8, 9 |
| `LeanAgentProofs/Bedrock.lean` | 11 |
| `LeanAgentProofs/SystemSnapshot.lean` | 12 |

## 1. Compaction keeps tool calls with their results

When compaction picks where verbatim history resumes, the kept messages are nonempty and start
with a user or assistant message, never with a tool result. The latest entry with a user or
assistant message is always kept.

- Theorem: `LeanAgentProofs.prepareCompaction_firstKept`
- Covers: `prepareCompaction` (`LeanAgent/Compaction.lean`) and the entry projection it uses,
  `projectEntries`, `contextEntries`, and `Entry.contextMessages` (`LeanAgent/Session.lean`).
- Limits:
  - The statement is about the projected entries, after the previous compaction and context
    edits, and names the kept entry by id. If two entries share an id, `contextEntries` may
    later resolve the id to a different entry.
  - A kept history that starts at a user or assistant message keeps calls with their results
    only if each result follows its call before the next assistant message. The agent loop
    produces transcripts of that shape.
  - The cut can land on an entry with no messages, such as a model change, because
    compaction moves the cut back over such entries. The guarantee is therefore about the
    first kept message, not the first kept entry.
  - The kept history can start at an assistant message in the middle of a turn (a split turn),
    in which case the turn's earlier part is summarized separately.

## 2. Every tool call sent to a provider has exactly one result (Fixed)

Every provider replays the transcript through `transformMessages`. In its output:

- every tool call of every assistant message is followed by a result with the same id, with
  only tool results between the call and that result;
- every tool result follows an assistant message with a call of that id, again with only tool
  results in between;
- the run of results after an assistant message holds exactly one result per call id, and no
  other ids;
- errored and aborted assistant turns are not replayed.

This holds for every input transcript, model, id normalizer, and timestamp.

- Theorems: `LeanAgentProofs.transformMessages_toolCall_answered`,
  `LeanAgentProofs.transformMessages_result_has_call`, `LeanAgentProofs.transformMessages_exactly_one_result`,
  `LeanAgentProofs.transformMessages_no_failed_turns`; regression examples
  `LeanAgentProofs.transformMessages_drops_orphan_result` and
  `LeanAgentProofs.transformMessages_drops_duplicate_result`.
- Covers: `transformMessages` (`LeanAgent/Transcript.lean`).
- **Fixed:** `transformMessages` used to keep the result of an errored turn's call after
  dropping the turn, leaving a result with no matching call, and it kept a second result for
  the same call. It now keeps a result only if it answers a call of the turn it follows that
  has no result yet, and adds one synthetic result per missing call id. pi still keeps such
  results; dropping them only changes what is sent to a provider, not the session file.
- Limits:
  - "Exactly one" is per call id. If one assistant message repeats a call id, both calls share
    the one result.
  - Ids reused by different assistant messages are matched per turn.
  - `LeanAgentProofs.Transcript.leadingResultIds` appears in the exactly-one statement.

## 3. Resolving a session branch gives a well-formed path

`SessionState.branch` returns session entries ordered from the root, each the parent of the
next, ending at the requested entry (`fromId`, else the leaf). It is nonempty when that entry
exists. Its first entry is a root (no parent id, a self-reference, or a parent id that names no
entry) unless the walk took all `entries.size + 1` steps.

- Theorem: `LeanAgentProofs.branch_spec` (the statement is `LeanAgentProofs.BranchSpec`; roots are
  `LeanAgentProofs.IsRoot`)
- Covers: `SessionState.branch` (`LeanAgent/Session.lean`), which `contextMessages`, compaction, and
  `branchedFrom` use.
- Limits: a walk only takes all `entries.size + 1` steps when the parent links form a cycle,
  but that step is not proved. `branchedFrom` and `forkFrom` are `IO` and are not covered.

## 4. Session messages survive the JSON round trip, section order included (Fixed)

Content blocks, user messages, tool results, and system messages read back from their session
JSON unchanged. For system messages this includes the prompt sections, in their original
order, when the section names are distinct. As a result, reloading a transcript leaves the
system prompt that `currentSystemMessage` renders unchanged.

- Theorems: `LeanAgentProofs.Content.ofJson_encode`, `LeanAgentProofs.Message.ofJson_user`,
  `LeanAgentProofs.Message.ofJson_toolResult`, `LeanAgentProofs.Message.ofJson_system`,
  `LeanAgentProofs.currentSystemMessage_reload`; examples `LeanAgentProofs.shipped_sections_order_kept` (the
  sections `systemPromptParts` builds come back as `tools, rules, cwd`) and
  `LeanAgentProofs.older_sections_order` (the fallback below).
- Covers: `Content.encode` and the `ToJson Message` instance (`LeanAgent/Core.lean`);
  `Content.ofJson?`, `Message.ofJson?`, and `orderSections` (`LeanAgent/Session.lean`);
  `currentSystemMessage` (`LeanAgent/Transcript.lean`).
- **Fixed:** sections used to read back sorted by name, because `sections` is a JSON object
  and `Lean.Json` objects are ordered by key. On resume and after compaction,
  `AgentSession.reloadContext` rebuilds the context from the session's JSON entries, so the
  model then saw the sections in alphabetical order.
  - A system message is now also written with a `sectionOrder` array of the section names.
  - Reading uses `sectionOrder` when present. Without it (files from pi or older lean-agent),
    sections come in pi's prompt order (`promptSectionOrder`: `preamble`, `tools`, `rules`,
    `docs`, `addendum`, `project_context`, `skills`, `cwd`), then any others by name.
- Compatibility:
  - pi reads session lines with plain `JSON.parse` and reads only the fields it knows
    (`parseSessionEntries` and `loadEntriesFromFile` in pi's `session-manager.ts`,
    `getCurrentSystemMessage` in `transcript.ts`), so it ignores `sectionOrder`.
  - pi still sees a lean-agent session's sections in key order, because lean-agent cannot write
    JSON object keys in insertion order.
- Limits:
  - The round trip is at the `Json` level (`toJson`, then `Message.ofJson?`). The text
    printing and parsing in between are not covered.
  - Assistant messages are not covered: their usage costs are `Float`s, which proofs cannot
    evaluate. `currentSystemMessage_reload` only needs them to stay assistant messages, which
    is proved.
  - `currentSystemMessage_reload` is about the transcript's own messages. After a compaction the
    context starts from the compaction entry's snapshot instead; section 12 covers that.

## 5. Tool output truncation stays within its limits (Fixed)

`truncateHead` (used by `read`) keeps at most `maxLines` lines and `maxBytes` bytes. The kept
text is the first `outputLines` lines of the input, `outputBytes` is the kept text's real byte
size, and an untruncated result keeps every line.

`truncateTail` (used by `bash`) always stays within `maxBytes` and reports the real byte size of
what it returns. Unless the last line alone is over the byte limit, it keeps at most `maxLines`
lines, the text is the last `outputLines` lines, and an untruncated result keeps every line.
When the last line alone is over the limit (`lastLinePartial`), it returns `tailWithinBytes` of
that line: the longest character suffix within `maxBytes`, so no character is split.

- Theorems: `LeanAgentProofs.truncateHead_spec`, `LeanAgentProofs.truncateHead_content_size_le`,
  `LeanAgentProofs.truncateTail_spec`, `LeanAgentProofs.truncateTail_content_size_le`,
  `LeanAgentProofs.truncateTail_outputBytes_le`, `LeanAgentProofs.tailWithinBytes_size_le`,
  `LeanAgentProofs.tailWithinBytes_suffix`, `LeanAgentProofs.tailWithinBytes_of_le`; examples
  `LeanAgentProofs.truncateTail_emoji_two_bytes` (`"😀"` with 2 bytes gives `""`) and
  `LeanAgentProofs.truncateTail_emoji_four_bytes` (`"a😀"` with 4 bytes gives `"😀"`).
- Covers: `truncateHead`, `truncateTail`, and `tailWithinBytes` (`LeanAgent/Tools.lean`).
- **Fixed:** the last-line cut used to be made at a byte offset, which can fall inside a
  character. `decodeLossy` then turned each leftover continuation byte into a 3-byte U+FFFD, so
  `"😀"` with a 2-byte limit gave 6 bytes of replacement characters. The cut now moves forward
  to the next character boundary (`tailWithinBytes`), as pi's `truncateStringToBytesFromEnd`
  does.
- Limits: "lines" are `text.splitOn "\n"`. For `truncateTail`, one trailing empty line is
  dropped first (`LeanAgentProofs.tailLines`). "Keeps every line" is stated as a line count.

## 6. The output-token cap fits the context window

`clampMaxTokens` returns at least 1 when at least 1 token is requested, and for a model with a
known context window it never exceeds the request. When the estimated prompt plus 4096 tokens
fits the window, the estimated prompt, the cap, and 4096 tokens together fit the window.

- Theorems: `LeanAgentProofs.clampMaxTokens_pos`, `LeanAgentProofs.clampMaxTokens_le`,
  `LeanAgentProofs.clampMaxTokens_fits`
- Covers: `clampMaxTokens` (`LeanAgent/Providers/Common.lean`), used by the Anthropic, OpenAI, and
  Google providers.
- Limits: the bound is relative to `estimateContextTokens`, an estimate. The guaranteed margin
  is 4096 tokens, not the 15% the function aims for: when the 15% margin would leave less than
  32768 tokens, the cap falls back to the window minus the estimate minus 4096 (at most 32768).
  With `contextWindow = 0` the cap is `max 1 maxTokens`.

## 7. Merged headers have one value per name

`mergeHeaders` never sends two headers whose names differ only in case. The last value given
for a name wins, so a later layer (such as the caller's `headers` option) overrides an earlier
default. Every header sent was given by some layer.

- Theorems: `LeanAgentProofs.mergeHeaders_nodup`, `LeanAgentProofs.mergeHeaders_last_wins`,
  `LeanAgentProofs.mergeHeaders_sound`
- Covers: `mergeHeaders` (`LeanAgent/Providers/Common.lean`).
- Limits: names are compared with `String.toLower`, which lowercases ASCII letters only. HTTP
  header names are ASCII, so this is HTTP's case-insensitive comparison.

## 8. Malformed tool arguments are rejected, and batches terminate only by agreement

Parsed tool arguments are always a JSON object. `argumentsError` is unset exactly when the text
is blank or parses to an object. A call with an `argumentsError` always fails validation,
whatever the tool's schema. A tool batch stops the run only if it is nonempty and every result
asks to terminate.

- Theorems: `LeanAgentProofs.parseToolArguments_obj`, `LeanAgentProofs.parseToolArguments_error_iff`,
  `LeanAgentProofs.validateToolArguments_argumentsError`, `LeanAgentProofs.parseToolArguments_rejected`,
  `LeanAgentProofs.shouldTerminateToolBatch_iff`
- Covers: `parseToolArguments` (`LeanAgent/Providers/Common.lean`), `validateToolArguments`
  (`LeanAgent/Validate.lean`), `shouldTerminateToolBatch` (`LeanAgent/Loop.lean`).
- Limits: the loop step that turns a failed validation into an error result instead of running
  the tool (`prepareToolCall` in `LeanAgent/Loop.lean`) is `IO` and is not covered. Schema checking
  (`checkSchema`) is `partial` and is not covered.

## 9. Bedrock tool-call ids

`normalizeToolCallId` returns at most 64 characters, all in `[a-zA-Z0-9_-]`, and leaves ids
that already satisfy those rules unchanged.

- Theorems: `LeanAgentProofs.normalizeToolCallId_length`, `LeanAgentProofs.normalizeToolCallId_chars`,
  `LeanAgentProofs.normalizeToolCallId_of_valid`
- Covers: `normalizeToolCallId` (`LeanAgent/Transcript.lean`), which `convertMessages`
  (`LeanAgent/Bedrock.lean`) passes to `transformMessages`.
- Limits: different ids can normalize to the same id (for example `a.b` and `a_b`); this is not
  ruled out.

## 10. Sessions are chosen by their working directory (Fixed)

`selectSessions` keeps, for a cwd, exactly the sessions whose header `cwd` is that directory.
`listSessions` applies it, so `-c` and the resume picker only offer sessions of the current
directory. `--session <id>` reports a session of another directory as one from a different
project and offers to fork it.

- Theorems: `LeanAgentProofs.selectSessions_cwd` (every kept session has the requested cwd),
  `LeanAgentProofs.selectSessions_complete` (none of them is dropped); note
  `LeanAgentProofs.encodeCwd_collision`.
- Covers: `selectSessions` and `encodeCwd` (`LeanAgent/Session.lean`).
- **Fixed:** `/a/b` and `/a-b` map to the same session directory, `--a-b--`, because
  `encodeCwd` turns both `/` and `-` into `-` (`LeanAgentProofs.encodeCwd_collision`).
  `listSessions` used to filter by cwd only for a configured session directory, so `-c` in
  `/a-b` could resume the latest session from `/a/b`. pi behaves the same.
  - `encodeCwd` is unchanged, since pi uses the same directory names.
  - The collision is now harmless: every selection that depends on the cwd goes through
    `selectSessions`, which tells sessions apart by the `cwd` in their header.
- Limits: the wiring in `listSessions` is `IO`, so only `selectSessions` is proved;
  `Tests.lean` checks `-c` end to end. A session whose header `cwd` is spelled differently
  from the current directory (for example through a symlink) is no longer listed for it.

## 11. A stored model id cannot choose the host of a Bedrock bearer request (Fixed)

A Bedrock model id can be an inference profile ARN, whose region selects the endpoint. The region
`arnRegion` takes from an id is always a region name: not empty, and only lower-case ASCII
letters, digits, and hyphens. Without a pinned endpoint, `bearerEndpoint` either returns
`https://bedrock-runtime.<region>.amazonaws.com` for a region name or fails, so a bearer-token
request is not sent anywhere else.

- Theorems: `LeanAgentProofs.isRegionName_chars`, `LeanAgentProofs.arnRegion_isRegionName`,
  `LeanAgentProofs.bearerEndpoint_regional`, `LeanAgentProofs.bearerEndpoint_pinned`
- Covers: `isRegionName`, `arnRegion`, and `bearerEndpoint` (`LeanAgent/Bedrock.lean`).
- **Fixed:** `arnRegion` used to return any nonempty field, and the bearer-token URL was built
  from it unchecked. The stored model catalog can add a model id on a built-in endpoint
  (`mergeOverlay`), so an id such as `arn:aws:bedrock:x.example/:1:...` sent the token and the
  conversation to `bedrock-runtime.x.example`.
- Limits:
  - A pinned endpoint (`--base-url`, or a `models.json` provider's) is used as given
    (`bearerEndpoint_pinned`).
  - `converseViaBearer`, which looks up a profile's region and runs curl, is `IO` and is not
    covered; it builds its URL with `bearerEndpoint`.
  - The SigV4 path gives the region to the AWS CLI, which builds the endpoint itself.
  - A region name need not be a real region: `abc` gives `bedrock-runtime.abc.amazonaws.com`,
    and so does a service label such as `s3`. Every such host is under `amazonaws.com`.
  - With no region or profile configured, the catalog's standard endpoint counts as pinned (pi's
    rule), so a request goes there even when the id is an ARN of another region.

## 12. A compaction keeps the system prompt's sections (Fixed)

A compaction entry stores the current system state as one system message, and the context after
the compaction starts from it. `currentSystemSnapshot` builds that message: the base prompts, the
replayed sections by name, and the current tools. It reads back from its session JSON unchanged.
Replaying it gives the transcript's sections, in their order, and its tools, and it renders to
the same prompt. The kept messages that follow it in the context are not system messages, so the
context after a compaction replays to the same sections and tools. `promptUpdate` compares the
prompt with these sections, so an unchanged prompt is not sent again.

- Theorems: `LeanAgentProofs.currentSystemSnapshot_stored`,
  `LeanAgentProofs.currentSystemSnapshot_sections`, `LeanAgentProofs.currentSystemSnapshot_tools`,
  `LeanAgentProofs.currentSystemSnapshot_render`, `LeanAgentProofs.currentSystemSnapshot_context`.
- Covers: `currentSystemSnapshot`, `currentSections`, `currentTools`, and `currentSystemMessage`
  (`LeanAgent/Transcript.lean`); the `ToJson Message` instance and `Message.ofJson?`, through
  section 4's `Message.ofJson_system`.
- **Fixed:** `appendCompaction` used to store `currentSystemMessage`, the rendered prompt, which
  folds the sections into `content` and has no `sections`. The context after a compaction then
  had no current sections, so the next run's `promptUpdate` sent every section again and the
  model saw each one twice (a 587-character prompt grew to 1,032). pi's snapshot keeps the
  sections, so the port introduced this. `appendCompaction` now stores `currentSystemSnapshot`.
- Limits:
  - `appendCompaction`, `promptUpdate`, and `reloadContext` are `IO` and are not covered.
    `Tests.lean` checks the prompt after a compaction end to end.
  - `currentSystemSnapshot_context` assumes that the messages after the snapshot are not system
    messages. `contextEntries` drops the kept entries' system messages, but that is not proved.
    System messages written after the compaction are new prompt updates and replay as usual.
  - The stored snapshot has timestamp 0. Sections and tools do not depend on it, and the stored
    and context theorems allow any timestamp. `currentSystemSnapshot_render` is about the
    snapshot before its timestamp is cleared.

## Changes to `LeanAgent/`

| File | Change | Fixes |
|---|---|---|
| `LeanAgent/Transcript.lean` | `transformMessages` keeps a tool result only if it answers a call of the turn it follows that has no result yet; `flush` adds one synthetic result per missing call id | Section 2: orphan and duplicate results |
| `LeanAgent/Core.lean` | The `ToJson Message` instance also writes `sectionOrder`, the section names in order, for a system message with sections | Section 4: section order |
| `LeanAgent/Session.lean` | New `promptSectionOrder` and `orderSections`; `Message.ofJson?` orders a system message's sections with them | Section 4: section order |
| `LeanAgent/Tools.lean` | New `tailWithinBytes`; `truncateTail`'s last-line cut uses it instead of `decodeLossy` of a byte suffix | Section 5: byte limit |
| `LeanAgent/Session.lean` | New `selectSessions`; `listSessions` uses it for every cwd, not only with a configured session directory | Section 10: colliding directories |
| `LeanAgent/Bedrock.lean` | New `isRegionName` and `bearerEndpoint`; `arnRegion` returns only region names, and `converseViaBearer` builds its URL with `bearerEndpoint` | Section 11: Bedrock host |
| `LeanAgent/Transcript.lean` | New `currentSystemSnapshot`, the current system state with its sections kept by name | Section 12: sections sent twice |
| `LeanAgent/Compaction.lean` | `appendCompaction` stores `currentSystemSnapshot` instead of `currentSystemMessage` | Section 12: sections sent twice |

The regression tests are the `tool result pairing`, `system section order`, `tail truncation`,
and `sessions of colliding directories` groups in `Tests.lean`; Section 11's are in the
`Bedrock auth` and `catalog overlay` groups, and section 12's is `system prompt after compaction`.
