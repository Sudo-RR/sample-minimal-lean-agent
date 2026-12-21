# Security

lean-agent is a coding agent. It runs the tool calls a model chooses on your machine, with your
user's permissions. Read this before you point it at code or content you do not trust.

## What the model can do

- `bash`, `write`, and `edit` run without asking, as in pi. There is no approval step, sandbox,
  or guardrail. Text the model reads (a file in the workspace, `AGENTS.md`, a skill, or a
  tool's output) can steer it into running commands (prompt injection).
- Tool output, including whatever a command prints, goes to the model provider and into the
  session file under `~/.lean-agent/sessions/`. Session files are created with your umask.

## Credentials

lean-agent reads provider keys and AWS credentials to call models. The processes it starts do not
receive them: the `bash` tool, `!` commands in the TUI, the `bash` RPC command, and extension
processes all start without these environment variables:

- every provider key lean-agent reads (`ANTHROPIC_API_KEY`, `OPENAI_API_KEY`, `GEMINI_API_KEY`,
  ...; the full list is `providerTable` in `LeanAgent/Catalog.lean`), `ANTHROPIC_AUTH_TOKEN`, and
  `ANTHROPIC_OAUTH_TOKEN` (which pi reads and lean-agent does not);
- `AWS_ACCESS_KEY_ID`, `AWS_SECRET_ACCESS_KEY`, `AWS_SESSION_TOKEN`, `AWS_SECURITY_TOKEN`,
  `AWS_BEARER_TOKEN_BEDROCK`, and `AWS_CONTAINER_AUTHORIZATION_TOKEN`.

The `read`, `edit`, and `grep` tools refuse the AWS shared credentials file
(`AWS_SHARED_CREDENTIALS_FILE` or `~/.aws/credentials`), the AWS SSO, CLI, and login token caches
(`~/.aws/{sso,cli,login}/cache/`), and `~/.lean-agent/auth.json` and `models.json`. A context file
(`AGENTS.md`, `CLAUDE.md`) that links to one of them is not loaded. The refusal covers these other
names for the same files:

- symlinks, any letter case, and relative values of `LEAN_AGENT_DIR` and
  `AWS_SHARED_CREDENTIALS_FILE`;
- on macOS, the data volume's spelling (`/System/Volumes/Data/...`) and the prefixes `/.vol/`,
  `/.nofollow/`, and `/.resolve/`, which are refused outright;
- on Linux, `/proc/<pid>/environ` and `/proc/<pid>/cmdline`, which hold lean-agent's own
  environment and arguments.

A file that exists but has no canonical path is refused as well. A `grep` over a wider directory
leaves these files' lines out.

To let a task use them, set `toolCredentials` in the global `~/.lean-agent/settings.json`:

```json
"toolCredentials": {
  "passEnv": ["AWS_ACCESS_KEY_ID", "AWS_SECRET_ACCESS_KEY", "AWS_SESSION_TOKEN"],
  "allowRead": true
}
```

`passEnv` lists the variables to pass through; `allowRead` lets the tools open the files above.
A project's `.lean-agent/settings.json` cannot set `toolCredentials`. The code is in `LeanAgent/Credentials.lean`.

### What this does not stop

This keeps credentials out of commands, extensions, and the model's context by default. It
guards against accidents and is not a sandbox. Because `bash` runs as you, a steered model can
still:

- read credential files with `bash` (`cat ~/.aws/credentials`), and use `AWS_PROFILE`, SSO, or
  `credential_process` profiles, which stay in place so that the AWS CLI keeps working;
- read lean-agent's own environment, keys included, from the process list (`ps eww`, or
  `/proc/<pid>/environ` on Linux);
- read other secrets: SSH keys, `~/.netrc`, keychains, and environment variables not listed
  above, such as a key that a `models.json` provider reads with `$VAR`;
- edit `~/.lean-agent/settings.json` to loosen `toolCredentials` for later runs;
- send data anywhere your network allows.

Without `bash`, the other tools still show the names of credential files (`find`, `ls`) and can
overwrite them (`write`), and a context file can link to a secret that is not listed above.

Extensions are programs you choose to run, and they run as you.

To limit what a session can reach, run lean-agent in a container or VM that holds only the
credentials the task needs, prefer short-lived credentials, and use `--no-session` when tool
output should not be saved.

## Project trust

A project's own files can change what lean-agent does: its `.lean-agent/` directory (settings,
skills, prompt templates, and the extension executables in `lean-extensions/`), and skills in
`.agents/skills` in the working directory or a parent, up to the git root (up to `/` outside a
repository). lean-agent loads them only for a trusted project. The TUI asks once, lists what it
found, and saves the answer in `~/.lean-agent/trust.json`. Without a terminal (print, JSON, and
RPC modes), a project with no saved answer is untrusted unless you pass `--approve` or set
`defaultProjectTrust`.

- A saved answer for a folder also covers the folders under it, as in pi. Trust a parent folder
  only if you trust everything below it.
- `~/.lean-agent` and `~/.agents/skills` hold your own files. In your home directory they are not
  a project's, so starting lean-agent there asks for no trust decision.
- Context files (`AGENTS.md`, `CLAUDE.md`) load from the working directory and its parents
  whether or not the project is trusted. They are text for the model, and can steer it as
  described above.

## Terminal output

Model output, tool arguments and results, file contents, provider errors, session files, and
extension messages can contain terminal control sequences. The TUI shows all of them as plain
text. Before styling, it removes escape sequences (OSC 52 clipboard writes, window titles,
hyperlinks, cursor moves, erasing, and styling), carriage returns and other control characters,
and bidirectional overrides. The line writer then passes only the TUI's own styling. So a reply
cannot write your clipboard, and a `bash` header always shows the whole command. Print mode
does the same for the reply when stdout is a terminal (piped output is unchanged) and for
errors on stderr. Start-up warnings, which can quote a project's skill files, a session file, or
the stored model catalog, are plain text as well, and so is `--list-models` on a terminal. JSON
and RPC modes write JSON for programs. The code is `plainText` and `terminalLine` in
`LeanAgent/Tui.lean`.

## Model catalog

The models lean-agent knows, and where each provider's requests go, come from the snapshot built
into the binary (`LeanAgent/CatalogData.lean`). pi.dev's newer catalog, stored in
`~/.lean-agent/models-store.json`, can update a model's name, cost,
limits, thinking levels, and compatibility flags. It cannot change a built-in provider's API,
endpoint (`baseUrl`), or headers: a stored model with a built-in id keeps the built-in
endpoint, and a new model is added only on an endpoint that provider's built-in models already
use, all of which are HTTPS. So a compromised pi.dev or a modified `models-store.json` cannot
send a provider's key, or the conversation, to another host (`mergeOverlay` in
`LeanAgent/Catalog.lean`). A Bedrock model id can be an ARN that names its region. An ARN field
that is not a region name (lower-case letters, digits, and hyphens) is ignored, and a bearer-token
request goes only to `bedrock-runtime.<region>.amazonaws.com` or to an endpoint you chose
(`arnRegion` and `bearerEndpoint` in `LeanAgent/Bedrock.lean`).

lean-agent contacts pi.dev only with `--refresh-models`, or at TUI and RPC startup when the
global settings have `"refreshModelCatalog": true` (never with `--offline` or `LEAN_AGENT_OFFLINE=1`).
Endpoints you choose yourself are used as given: `--base-url` for every model of the selected
model's provider, and a `models.json` provider's `baseUrl` for its own models and for the built-in
models of a provider with its name. So a key goes to the endpoint it was configured with.

## Downloaded binaries

`grep` and `find` use `rg` and `fd` from your `PATH` when they are installed. Otherwise
lean-agent downloads ripgrep 16.0.0 or fd 10.5.2 from GitHub, over HTTPS only, and checks both
the archive's and the binary's SHA-256 against the hashes pinned in `LeanAgent/SearchTools.lean`. It
installs nothing on a mismatch. A binary in `~/.lean-agent/bin` that does not match the pin is
never run; a checked download replaces it. `--offline` or
`LEAN_AGENT_OFFLINE=1` turns downloads off. `scripts/pin-search-tools.sh` produces the pins for a new
release and checks each archive against the digest GitHub's release API reports.

## Reporting a security issue

If you discover a potential security issue in this project, notify AWS/Amazon Security through
the [vulnerability reporting page](http://aws.amazon.com/security/vulnerability-reporting/). Please
do **not** create a public GitHub issue.
