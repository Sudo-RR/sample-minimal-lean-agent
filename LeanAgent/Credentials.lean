-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.Catalog

/-! What child processes and the file tools can reach of the user's credentials (see SECURITY.md).

The `bash` tool, user shell commands (`!` in the TUI, `bash` in RPC mode), and extension
processes inherit lean-agent's environment, minus the variables below: every provider API key
from `providerTable`, and AWS credentials. lean-agent itself still reads them to call providers.
The `read`, `edit`, and `grep` tools refuse AWS credential files and caches, `auth.json`, and
`models.json`.

The global `settings.json` can loosen both; a project's `.lean-agent/settings.json` cannot:

```json
"toolCredentials": { "passEnv": ["AWS_ACCESS_KEY_ID", "AWS_SECRET_ACCESS_KEY"], "allowRead": true }
```
-/
namespace LeanAgent
open Lean

/-- AWS variables that carry credentials or tokens. `AWS_PROFILE` and `AWS_REGION` do not. -/
def awsCredentialEnvVars : List String :=
  ["AWS_ACCESS_KEY_ID", "AWS_SECRET_ACCESS_KEY", "AWS_SESSION_TOKEN", "AWS_SECURITY_TOKEN",
   "AWS_BEARER_TOKEN_BEDROCK", "AWS_CONTAINER_AUTHORIZATION_TOKEN"]

/-- Environment variables hidden from child processes: AWS credentials, every provider key
`Auth.apiKey` reads, `ANTHROPIC_AUTH_TOKEN`, and `ANTHROPIC_OAUTH_TOKEN`. lean-agent does not
read the last one (OAuth logins are not ported), but pi does, so a user may have it set. -/
def credentialEnvVars : List String :=
  (awsCredentialEnvVars ++ "ANTHROPIC_AUTH_TOKEN" :: "ANTHROPIC_OAUTH_TOKEN" ::
    providerTable.flatMap (·.envVars)).eraseDups

structure CredentialPolicy where
  /-- Credential variables that child processes still receive. -/
  passEnv : List String := []
  /-- Whether `read`, `edit`, and `grep` may open credential files. -/
  allowRead : Bool := false
  deriving Inhabited, Repr

/-- Environment overrides for a child process: each credential variable not passed through is
unset (`none`). `IO.Process.spawn` applies them on top of the inherited environment. -/
def CredentialPolicy.childEnv (p : CredentialPolicy) : Array (String × Option String) :=
  ((credentialEnvVars.filter (!p.passEnv.contains ·)).map (·, none)).toArray

/-- The policy in the global settings' `toolCredentials`. Callers pass the global settings only,
so that a project cannot loosen it. -/
def CredentialPolicy.ofGlobalSettings (global : Settings) : CredentialPolicy :=
  let s : Settings := { json := (global.get? "toolCredentials").getD (obj []) }
  { passEnv := s.strings "passEnv", allowRead := s.bool "allowRead" false }

/-- Absolute paths the file tools refuse (a trailing `/` covers a directory): the AWS shared
credentials file (`sharedCredentials`, which is `AWS_SHARED_CREDENTIALS_FILE`, and
`~/.aws/credentials`), the AWS SSO, CLI, and login token caches, and the `auth.json` and
`models.json` of the agent directory `agent`. Each also appears with symlinks resolved. -/
def credentialPathsFor (home cwd agent : String) (sharedCredentials : Option String) : IO (List String) := do
  -- A relative value names a path under the working directory, as it does where it is used.
  let absolute (p : String) : String := if p.startsWith "/" then p else s!"{cwd}/{p}"
  let agent := absolute agent
  -- The AWS CLI expands a leading `~` in `AWS_SHARED_CREDENTIALS_FILE`.
  let shared := (sharedCredentials.filter (!·.isEmpty)).toList.map fun p =>
    absolute (if p == "~" || p.startsWith "~/" then home ++ (p.drop 1).toString else p)
  let paths := shared ++ [s!"{home}/.aws/credentials", s!"{home}/.aws/sso/cache/", s!"{home}/.aws/cli/cache/",
    s!"{home}/.aws/login/cache/", s!"{agent}/auth.json", s!"{agent}/models.json"]
  let mut out := []
  for p in paths do
    let dir := p.endsWith "/"
    let norm := normalizeAbsolute p
    let real ← try pure (some (← IO.FS.realPath norm).toString) catch _ => pure none
    for q in norm :: real.toList do
      let q := if dir then q ++ "/" else q
      unless out.contains q do out := out ++ [q]
  return out

/-- `credentialPathsFor` this process: its home and working directories, `agentDir`, and
`AWS_SHARED_CREDENTIALS_FILE`. -/
def credentialPaths : IO (List String) := do
  credentialPathsFor ((← IO.getEnv "HOME").getD "") (← IO.currentDir).toString (← agentDir)
    (← IO.getEnv "AWS_SHARED_CREDENTIALS_FILE")

end LeanAgent
