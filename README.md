# Minimal Agent Harness in Lean

A minimal coding agent harness written in Lean 4 that runs on Amazon Bedrock. It is a port of
[pi](https://github.com/earendil-works/pi), the open-source coding agent harness: the agent loop,
Amazon Bedrock with pi's auth resolution, the Anthropic, OpenAI, and Google APIs, pi's model
catalog, sessions with resume and compaction, skills, prompt templates, extensions, an interactive
TUI, and print, JSON, and RPC modes. It was ported from pi commit `22fc026b8`; pi's MIT license
is in [THIRD-PARTY-LICENSES](THIRD-PARTY-LICENSES). The command is `lean-agent`.

> [!IMPORTANT]
> This is sample code for demonstration, not a supported project. It shows how a coding agent
> works on Amazon Bedrock, and how an agent written in Lean can be specified and verified. It is
> not intended for production use, and it will be archived in December 2027, 12 months after
> publication.

The executable uses `curl` for HTTP streaming, the AWS CLI v2 for SigV4 Bedrock requests,
`/bin/bash` for the `bash` tool, `stty` for the TUI, and `rg` and `fd` for `grep` and `find`
(when they are not installed, pinned releases are downloaded to `~/.lean-agent/bin` and checked
against SHA-256 hashes in the source). There are no Lean package dependencies.

lean-agent runs model-chosen commands as you, without asking. [SECURITY.md](SECURITY.md) describes
what that exposes, how credentials are kept from tools and extensions, and what is not covered.

## Third-party services

lean-agent uses Amazon Bedrock by default. It can also call other model providers' APIs with your
own keys, and refresh its model catalog from pi.dev on request:

- This code interacts with Anthropic which has terms published at https://www.anthropic.com/legal/commercial-terms and pricing described at https://claude.com/pricing. You should be familiar with the pricing and confirm that your use case complies with the terms before proceeding.
- This code interacts with OpenAI which has terms published at https://openai.com/policies/services-agreement/ and pricing described at https://openai.com/api/pricing/. You should be familiar with the pricing and confirm that your use case complies with the terms before proceeding.
- This code interacts with Google Gemini which has terms published at https://aistudio.google.com/docs/terms and pricing described at https://aistudio.google.com/docs/pricing. You should be familiar with the pricing and confirm that your use case complies with the terms before proceeding.
- This code interacts with pi.dev which has terms published at https://pi.dev/terms and pricing described at https://pi.dev/terms (pi.dev publishes no prices: pi is free, MIT-licensed software). You should be familiar with the pricing and confirm that your use case complies with the terms before proceeding.

The model catalog also lists other providers reachable through OpenAI-compatible APIs (for
example OpenRouter, Groq, and xAI). The same applies to each of them: read its terms and pricing
before you use it with lean-agent.

## Layout

Run every command below from the repository root.

```
├── lakefile.toml                 Lake project: libraries `LeanAgent` and `LeanAgentProofs`, executables `lean-agent` and `leanAgentTests`
├── lean-toolchain                leanprover/lean4:v4.31.0
├── lake-manifest.json
├── Main.lean                     CLI entry point (lean-agent)
├── LeanAgent.lean                library root
├── LeanAgent/                    the harness (see the source map below)
│   └── Providers/                Anthropic, OpenAI Completions and Responses, Gemini
├── proofs/                       machine-checked properties of the harness (see proofs/README.md)
├── Tests.lean                    test driver (leanAgentTests, run by `lake test`)
├── scripts/UpdateCatalog.lean    regenerates LeanAgent/CatalogData.lean from pi.dev
├── scripts/pin-search-tools.sh   prints the pinned rg and fd releases for LeanAgent/SearchTools.lean
├── README.md
├── SECURITY.md
├── CONTRIBUTING.md, CODE_OF_CONDUCT.md
├── NOTICE
├── THIRD-PARTY-LICENSES          pi's MIT license, and what was ported from pi
└── LICENSE                       MIT-0
```

Lake writes its outputs to `.lake/`, which `.gitignore` excludes.

## Build and run

Requires Lean/Lake **4.31.0** (pinned in `lean-toolchain`; [elan](https://github.com/leanprover/elan)
installs it on the first `lake` call) and curl; AWS CLI v2 for SigV4 Bedrock. Validated on macOS.

```sh
lake build                        # builds .lake/build/bin/lean-agent
lake test                         # 41 test groups, no credentials needed

LEAN_AGENT=$PWD/.lake/build/bin/lean-agent
cd /path/to/project
$LEAN_AGENT                       # interactive TUI
$LEAN_AGENT -p "Fix the failing test"
$LEAN_AGENT -c                    # continue the last session here
$LEAN_AGENT --mode json "..." > events.jsonl
$LEAN_AGENT --mode rpc            # JSON commands on stdin
```

Run `lean-agent --help` for options. lean-agent keeps its files in `~/.lean-agent` (or
`LEAN_AGENT_DIR`), in pi's formats: `settings.json`, `auth.json`, `models.json`,
`models-store.json`, `trust.json`, `sessions/`, `skills/`, and `prompts/`. A project's own
settings and resources live in its `.lean-agent/` directory.

## Modes

- **Interactive** (default on a terminal): pi's core TUI. Finished messages and tool calls go to
  the scrollback, while the streaming reply, running tools, queued messages, the editor, and the
  footer are redrawn below them. The footer shows the cwd, git branch, and session name; token
  totals, cost, and context use; and the model with its thinking level.
  - Editing: a multi-line editor with history (Up and Down), word motion, Ctrl+W/U/K,
    bracketed paste, and Ctrl+J or a trailing `\` for newlines.
  - While the agent runs: Enter steers, Alt+Enter queues a follow-up, Alt+Up restores queued
    messages, and Esc aborts the run and a compaction in progress.
  - Other keys: Shift+Tab cycles thinking, Ctrl+P cycles models, Ctrl+L opens the model
    selector, Ctrl+O expands tool output, Ctrl+T hides thinking, Ctrl+C clears (twice quits),
    and Ctrl+D quits.
  - Slash commands, with autocomplete: `/model`, `/thinking`, `/new`, `/resume`, `/fork`,
    `/tree`, `/clone`, `/compact [focus]`, `/session`, `/name`, `/copy`, `/export`, `/hotkeys`,
    `/quit`, plus extension commands, prompt templates, and `/skill:<name>`.
  - `!cmd` runs bash and adds the output to the context; `!!cmd` keeps it out of the context.
    During a run, the output is added when the run ends, so the next turn sees it.
- **Print** (`-p`, or when stdin or stdout is not a terminal): runs each message and prints the
  final assistant text. Errors and truncated replies exit 1. Piped stdin is prepended to the
  first message.
- **JSON** (`--mode json`): the session header, then one line per event, in pi's shapes.
- **RPC** (`--mode rpc`): pi's JSONL protocol. It covers `prompt` (with `streamingBehavior`;
  the response says whether the message was `started`, `queued`, or `handled` by an extension),
  `steer`, `follow_up`, `abort`, `get_state`, `get_messages`, `set_model`,
  `get_available_models`, the thinking-level commands, `compact`, `bash`, `get_session_stats`,
  `new_session`, `switch_session`, `fork`, `clone`, `get_entries`, `set_session_name`, and
  `get_commands`. Extension dialogs use the `extension_ui_request`/`extension_ui_response`
  sub-protocol.

## Models and providers

| API | Providers (from the catalog) | Auth |
|---|---|---|
| `bedrock-converse-stream` | `amazon-bedrock` | bearer token, SigV4 through the AWS CLI, or unsigned |
| `anthropic-messages` | `anthropic`, and catalog providers using this API | `ANTHROPIC_API_KEY` |
| `openai-responses` | `openai` | `OPENAI_API_KEY` |
| `openai-completions` | OpenRouter, Groq, xAI, DeepSeek, Together, Cerebras, ..., and `models.json` providers | each provider's key variable |
| `google-generative-ai` | `google` | `GEMINI_API_KEY` |

The catalog is a snapshot of pi.dev's (`LeanAgent/CatalogData.lean`, 1,413 chat models from 34
providers). `--refresh-models` refreshes it from pi.dev into the shared `models-store.json`;
with `"refreshModelCatalog": true` in the global settings, the TUI and RPC modes refresh it
in the background. Neither happens with `--offline` or `LEAN_AGENT_OFFLINE`. The stored catalog
can update a model's metadata, but not where a built-in provider's requests go. Regenerate the
snapshot with `lake env lean --run scripts/UpdateCatalog.lean`.

Model handling follows pi:

- `--model` accepts an exact ID, `provider/id`, a fuzzy pattern, or any of these with a
  `:<thinking>` suffix. It reports matches that are ambiguous across providers.
- Without `--model`, the session's last model is restored, then the settings default, then each
  provider's default in pi's order.
- Thinking levels map and clamp per model, and costs use pi's tiered pricing.
- Keys resolve from `--api-key`, then `auth.json`, then `models.json`, then the environment.
- A `models.json` provider's `baseUrl` and `headers` also apply to the built-in models of a
  provider with its name. A model entry replaces the built-in model with its id as a whole and
  keeps none of its headers. An entry without `api` or `baseUrl` takes them from its provider,
  or else from a built-in model of that provider, in pi's order: the one with its id, one with
  its API, an `openai-completions` one, the first. A Bedrock entry takes no `baseUrl` that way:
  its endpoint follows the region, so an inference profile ARN goes to its own region.
- `--base-url` applies to every model of the selected model's provider, so it holds after
  `/model`, `/resume`, and `/fork`.

All five APIs stream over SSE through curl, except SigV4 Bedrock: `aws bedrock-runtime converse`
returns the whole reply at once.

## Bedrock auth

Resolution follows pi's `bedrock-converse-stream.ts` (`resolveBedrockTarget`):

| Setting | Order |
|---|---|
| Auth | `AWS_BEDROCK_SKIP_AUTH=1` (unsigned, for proxies), else a bearer token from `AWS_BEARER_TOKEN_BEDROCK`, else SigV4 |
| Credentials (SigV4) | `--profile`, else the AWS credential chain: environment keys, `AWS_PROFILE`, then the `default` profile, SSO, `credential_process`, ... |
| Region | the ARN's region, `--region`, `AWS_REGION`, `AWS_DEFAULT_REGION`, a pinned endpoint's region, then `us-east-1` unless `AWS_PROFILE` supplies one |
| Endpoint | `--base-url` for VPC endpoints or proxies |

Bedrock counts as configured when AWS environment credentials or `~/.aws/credentials` or
`~/.aws/config` exist. That is how the `default` profile works without flags. pi itself does
not check the shared files.

## Sessions and compaction

Sessions use pi's v3 JSONL format in `~/.lean-agent/sessions/--<cwd>--/<timestamp>_<id>.jsonl`.
Each file is a header followed by a tree of entries, and a file is written only once it holds a
user or assistant message.

- The session flags are pi's: `-c`, `-r`, `--session <path|id>`, `--fork`, `--session-dir`,
  `--no-session`, and `--name`.
- Opening a session restores its active branch, model, and thinking level.
- `/fork`, `/tree`, and `/clone` branch like pi's (without branch summaries).

Compaction uses pi's prompts, settings (`compaction.reserveTokens` 16384,
`compaction.keepRecentTokens` 20000), token estimates, and cut-point rules.

- **Triggers:** compaction runs at the threshold, after a context overflow (compact, then retry
  once), or on `/compact`. One compaction runs at a time.
- **`/compact`** stops the run in progress first, as in pi. A prompt sent while it runs is
  refused. A message that an extension sends while it runs is delivered when it ends, and so is
  a message that was queued while the run was stopping.
- **Cut point:** the cut never separates a tool call from its result. A cut inside a turn
  summarizes that turn's prefix separately.
- **Summary:** pi's read and modified file lists are appended.
- **Retries:** retryable errors (overloaded, rate limits, 5xx, network) back off and retry
  (`retry.maxRetries` 3, `retry.baseDelayMs` 2000).

## Skills, prompt templates, settings, and trust

- **Skills** load from pi's locations: `--skill`, project `.lean-agent/skills` and ancestor
  `.agents/skills`, `settings.skills`, `~/.lean-agent/skills`, and `~/.agents/skills`. They
  appear in the system prompt's `<skills>` section and expand with `/skill:name`.
- **Prompt templates** load from `--prompt-template`, `.lean-agent/prompts`, `settings.prompts`, and
  `~/.lean-agent/prompts`. They support pi's `$1`, `$@`, `${N:-default}`, and `${@:N:L}`.
- **Settings** deep-merge `~/.lean-agent/settings.json` with the project's `.lean-agent/settings.json`.
  `toolCredentials`, which lets credentials through to tools (see [SECURITY.md](SECURITY.md)),
  is read from the global file only.
- **Trust:** project settings and resources (`.lean-agent/`, and `.agents/skills` up to the git
  root, or up to `/` outside a repository) load only for trusted projects. The decision follows
  pi's order: `--approve`/`--no-approve`, then `trust.json`, then `defaultProjectTrust`, then a
  prompt in the TUI, which lists what it found. A saved decision for a folder also covers the
  folders under it. In the home directory, `~/.lean-agent` and `~/.agents/skills` hold your own
  files and are not a project's.

## Extensions

pi loads TypeScript modules; lean-agent runs **external executables** and talks to them over
JSON lines on stdin and stdout, so extensions can be written in any language. The protocol is
documented in `LeanAgent/Extensions.lean`. It keeps the data-shaped parts of pi's API:

- **Registration:** tools, commands, flags, and event subscriptions.
- **Events:** pi's events, including `input`, `before_agent_start`, `context`, `tool_call`
  (block or rewrite arguments), `tool_result` (patch results), `session_start`,
  `session_before_compact`, and `model_select`. Handlers run in load order, and their results
  chain as in pi.
- **Actions:** `send_message`, `send_user_message`, `append_entry`, `set_session_name`,
  `set_active_tools`, `set_model`, `set_thinking_level`, `notify`, `set_status`, and `abort`.
- **UI requests:** `select`, `confirm`, `input`, and `editor`, answered by the TUI or the RPC
  client.

Executables are discovered from `-e` paths, then `~/.lean-agent/lean-extensions/`, then the
project's `.lean-agent/lean-extensions/` (trusted projects only), then the `leanExtensions` setting.
`-ne` turns discovery off.

## Source map

| Lean source | pi source | Contents |
|---|---|---|
| `LeanAgent/Core.lean` | `ai/src/types.ts`, `agent/src/types.ts` | Messages, content, usage, models, events, tools |
| `LeanAgent/Transcript.lean` | `ai/src/utils/transcript.ts`, `transform-messages.ts` | Tool and prompt-section replay, message transforms |
| `LeanAgent/Validate.lean` | `ai/src/utils/validation.ts` | Tool argument validation |
| `LeanAgent/Loop.lean` | `agent/src/agent-loop.ts` | The agent loop |
| `LeanAgent/Http.lean` | | Abortable processes, curl SSE streaming |
| `LeanAgent/Bedrock.lean` | `ai/src/api/bedrock-converse-stream.ts` | Bedrock provider |
| `LeanAgent/Providers/*.lean` | `ai/src/api/{anthropic,openai-completions,openai-responses,google}*.ts` | Streaming providers |
| `LeanAgent/Catalog.lean`, `LeanAgent/CatalogData.lean` | `ai/src/models*.ts`, `coding-agent/src/core/model-resolver.ts` | Catalog, auth, model resolution, costs |
| `LeanAgent/Tools.lean`, `LeanAgent/SearchTools.lean` | `coding-agent/src/core/tools/` | `read`, `bash`, `edit`, `write`, `grep`, `find`, `ls` |
| `LeanAgent/Credentials.lean` | | Credentials hidden from child processes and `read` |
| `LeanAgent/SystemPrompt.lean`, `LeanAgent/Settings.lean`, `LeanAgent/Resources.lean` | `system-prompt.ts`, `settings-manager.ts`, `skills.ts`, `prompt-templates.ts` | Prompt, settings, skills, templates, trust |
| `LeanAgent/Session.lean`, `LeanAgent/Compaction.lean` | `core/session-manager.ts`, `core/compaction/` | Sessions, compaction |
| `LeanAgent/Extensions.lean` | `core/extensions/` | Extension processes |
| `LeanAgent/AgentSession.lean`, `LeanAgent/Startup.lean` | `core/agent-session.ts`, `core/sdk.ts` | Session runtime: persistence, retry, compaction, queues |
| `LeanAgent/Rpc.lean`, `LeanAgent/Tui.lean` | `modes/rpc/`, `modes/interactive/`, `modes/json-event.ts` | RPC, JSON events, TUI |
| `Main.lean` | `coding-agent/src/main.ts`, `cli/args.ts` | CLI |
| `Tests.lean` | | Tests and HTTP fixtures |

## Differences from pi

- **Extensions** are processes speaking JSON lines, not TypeScript modules. There are no
  custom renderers, custom providers, MCP, or package installs. `/reload` is not ported:
  restart to pick up changed resources.
- **TUI:** the core layout, keys, and commands are ported; themes, custom keybindings,
  images, the `/tree` visual tree, branch summaries, `/login`, and `/settings` are not. A
  prompt typed during `/compact` is refused; pi sends it when the compaction ends.
  `--resume` opens the session picker in the TUI and starts a new session if the picker is
  cancelled; pi exits instead.
- **Providers:** OAuth logins are not ported, so `ANTHROPIC_OAUTH_TOKEN` is not read. Catalog
  models on other APIs (Azure, Vertex, Mistral, Codex, ...) are left out of the snapshot; a
  `models.json` model on one of them reports pi's "no API implementation" error. SigV4 Bedrock
  does not stream.
- **Not ported:** `@file` arguments, `--models` scoping, themes, HTML export (`/export`
  writes JSONL), the `<docs>` prompt section, and session-cwd recovery prompts.
- **Tool details:** images are not resized; path lookup skips pi's NFD variants; `edit`'s fuzzy
  matching omits NFKC; `ls` approximates ICU collation.
- **Credentials and downloads:** `bash`, user shell commands, and extensions start without
  provider keys or AWS credentials, `read`, `edit`, and `grep` refuse credential files, and a
  context file that links to one is not loaded.
  `grep` and `find` prefer installed `rg` and `fd`, and download only pinned, hash-checked
  releases; pi downloads the latest release unchecked. `--offline` also turns these downloads
  off.
- **Terminal output:** the TUI shows model, tool, and file text without its terminal control
  sequences (clipboard writes, cursor moves, hidden text); pi writes them through.
- **Model catalog:** the background refresh from pi.dev is off unless `refreshModelCatalog`
  is set, and a refreshed entry cannot change a built-in provider's API, endpoint, or headers.
  The region in a Bedrock ARN is used only if it is a region name.
- **Validation** covers the JSON Schema subset tool schemas use.

## Verification

`lake test` runs 41 test groups with no credentials, paid calls, or downloads.

- **Agent loop:** a scripted stream function checks event order, tool errors and validation,
  truncated replies, hooks, parallel and sequential ordering, steering, and follow-ups.
- **Providers:** each runs against loopback SSE fixtures, which check requests, headers,
  streaming events, usage, costs, and error shapes.
- **Sessions:** lazy flushing, reopening, branching, context edits, forks, listings, and ID
  resolution.
- **Compaction:** cut points, split turns, summary requests, and the compacted context.
- **Agent session:** persistence, retry after a 503, manual compaction, and an abort after a
  compaction between two turns, against a sequenced SSE fixture. After a compaction the system
  prompt is unchanged and sends each section once, also in the reopened session, and the output
  of a `!cmd` during a run reaches the next turn.
- **Compaction and abort:** a prompt is refused during a manual compaction, a second compaction
  does nothing, and a cancelled one is reported as cancelled. A message from an extension waits
  for the compaction to end, and a message queued while `/compact` stops the run starts a run
  afterwards. An abort before a run's first request or between its turns stops the run, and
  `/compact` stops a run in progress.
- **Two threads:** a run and a manual compaction that start at the same moment do not overlap,
  in each order of their steps and when two threads race, and a write to state that another
  thread reads is not lost.
- **Extensions:** a sample Python extension registers a tool, a command, and a flag. Its tool
  runs over the protocol, a `tool_call` handler blocks `bash`, `input` handlers swallow or
  rewrite prompts, its `notify` action reaches the session, and each prompt reports whether it
  was started, queued, or handled.
- **CLI and RPC:** the binary runs against fixtures with a Bedrock bearer token (with and
  without `AWS_PROFILE`) and with SigV4 through the AWS CLI, and RPC mode is driven over stdin,
  including `set_model` under `--base-url` and `compact`.
- **Credentials:** with provider keys and AWS credentials in its environment, the binary still
  authenticates, while its `bash` tool and an extension see none of them. `read`, `edit`, and
  `grep` refuse credential files, links to them, and the other names macOS and Linux have for
  them, and a wider `grep` leaves their lines out. A context file that links to one is skipped.
- **Pinned downloads:** an archive or binary with the wrong SHA-256 is not installed; a local
  copy runs only while it matches its pin; offline, nothing is downloaded.
- **Catalog overlay:** a stored entry for a built-in model keeps its endpoint, and new entries
  on a foreign or plain-HTTP endpoint, or for a provider with no built-in models, are dropped.
  A stored Bedrock ARN cannot name another host. A `models.json` provider's endpoint applies to
  the built-in models of a provider with its name.
- **Project trust:** `.agents/skills` loads only for a trusted project, and the agent directory
  and `~/.agents/skills` are not a project's, however `$HOME` spells the home directory.
- **Terminal text:** clipboard writes, titles, hyperlinks, cursor moves, `\r`, hidden text, and
  bidi overrides in model, tool, and file text reach the terminal as plain text, as does the
  project text that start-up warnings quote, and a crafted `bash` command shows in full in its
  header.

`proofs/` proves 12 properties of the harness's pure functions in Lean.
[proofs/README.md](proofs/README.md) lists them, how to check them, and their limits.

Live checks on Bedrock with `us.anthropic.claude-opus-5-5` and the `default` profile covered:

- print mode, `-c` continuation, and JSON mode with tool calls;
- the TUI driven through a pseudo-terminal: tool calls, Esc abort, Alt+Enter follow-ups,
  `/session`, `/model`, `/resume`, `!` bash, and the resume hint on exit;
- live streaming against a local OpenAI-compatible model from `models.json`.

## Security

See [SECURITY.md](SECURITY.md) for the security model, and [CONTRIBUTING.md](CONTRIBUTING.md#security-issue-notifications)
for reporting a security issue.

## License

This sample is licensed under the MIT-0 License; see [LICENSE](LICENSE). It is ported from pi,
whose MIT license and copyright notice are in [THIRD-PARTY-LICENSES](THIRD-PARTY-LICENSES).
