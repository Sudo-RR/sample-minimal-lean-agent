-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.CatalogData
import LeanAgent.Settings

/-! The model catalog and provider registry, after pi's `packages/ai` catalog, `models.ts`, auth
helpers, and the coding agent's `model-resolver.ts`, MIT; see THIRD-PARTY-LICENSES.

Models come from the embedded snapshot (`LeanAgent/CatalogData.lean`), overlaid by the cache
`<agentDir>/models-store.json` when it is newer (refreshed from pi.dev; the overlay cannot
change a built-in provider's endpoints, see `mergeOverlay`), plus custom providers from
`<agentDir>/models.json`. -/
namespace LeanAgent
open Lean

/-! ## Models from JSON -/

private def num (j : Json) (k : String) : Float :=
  match field? j k with
  | some (.num n) => n.toFloat
  | _ => 0

def ModelCost.ofJson (j : Json) : ModelCost :=
  { input := num j "input", output := num j "output", cacheRead := num j "cacheRead", cacheWrite := num j "cacheWrite"
    tiers := ((field? j "tiers").bind (·.getArr?.toOption)).getD #[] |>.map fun t =>
      { inputTokensAbove := (t.getObjValAs? Nat "inputTokensAbove").toOption.getD 0, input := num t "input",
        output := num t "output", cacheRead := num t "cacheRead", cacheWrite := num t "cacheWrite" } }

/-- A catalog entry in pi's model JSON shape. -/
def Model.ofJson (j : Json) (defaults : Model := { id := "" }) : Option Model := do
  let id ← (j.getObjValAs? String "id").toOption
  let s (k : String) (d : String) := (j.getObjValAs? String k).toOption.getD d
  let headers := match field? j "headers" with
    | some (.obj kvs) => kvs.toList.filterMap (fun (k, v) => v.getStr?.toOption.map (k, ·)) |>.toArray
    | _ => defaults.headers
  return { id, name := s "name" id, api := s "api" defaults.api, provider := s "provider" defaults.provider,
           baseUrl := s "baseUrl" defaults.baseUrl,
           reasoning := (j.getObjValAs? Bool "reasoning").toOption.getD defaults.reasoning,
           input := ((j.getObjValAs? (Array String) "input").toOption).getD defaults.input,
           cost := ((field? j "cost").map ModelCost.ofJson).getD defaults.cost,
           contextWindow := (j.getObjValAs? Nat "contextWindow").toOption.getD defaults.contextWindow,
           maxTokens := (j.getObjValAs? Nat "maxTokens").toOption.getD defaults.maxTokens,
           thinkingLevelMap := (field? j "thinkingLevelMap").getD defaults.thinkingLevelMap,
           compat := (field? j "compat").getD defaults.compat, headers }

/-! ## Thinking levels (pi's `getSupportedThinkingLevels` and `clampThinkingLevel`) -/

def Model.supportedThinkingLevels (m : Model) : List String :=
  if !m.reasoning then ["off"]
  else thinkingLevels.filter fun l => match field? m.thinkingLevelMap l with
    | some .null => false
    | some _ => true
    | none => l != "xhigh" && l != "max"

/-- The nearest supported level, searching upward first. -/
def Model.clampThinkingLevel (m : Model) (level : String) : String :=
  let available := m.supportedThinkingLevels
  if available.contains level then level
  else
    let i := (thinkingLevels.idxOf? level).getD 0
    let up := (thinkingLevels.drop i).find? available.contains
    let down := ((thinkingLevels.take i).reverse).find? available.contains
    (up <|> down <|> available.head?).getD "off"

/-- The provider value for a level: the map's string, or the level itself when unmapped. -/
def Model.thinkingValue (m : Model) (level : String) : Option String :=
  match field? m.thinkingLevelMap level with
  | some (.str v) => some v
  | some .null => none
  | _ => some level

/-! ## Cost (pi's `calculateCost`) -/

/-- Catalog cost for a response; a tier applies to every token once the whole prompt exceeds it. -/
def calculateCost (m : Model) (u : Usage) : Usage := Id.run do
  let prompt := u.input + u.cacheRead + u.cacheWrite
  let mut rates : CostTier := { inputTokensAbove := 0, input := m.cost.input, output := m.cost.output,
                                cacheRead := m.cost.cacheRead, cacheWrite := m.cost.cacheWrite }
  let mut matched : Int := -1
  for t in m.cost.tiers do
    if prompt > t.inputTokensAbove && (t.inputTokensAbove : Int) > matched then
      rates := t
      matched := t.inputTokensAbove
  let longWrite := u.cacheWrite1h.toFloat
  let shortWrite := u.cacheWrite.toFloat - longWrite
  let input := rates.input / 1e6 * u.input.toFloat
  let output := rates.output / 1e6 * u.output.toFloat
  let cacheRead := rates.cacheRead / 1e6 * u.cacheRead.toFloat
  let cacheWrite := (rates.cacheWrite * shortWrite + rates.input * 2 * longWrite) / 1e6
  return { u with cost := { input, output, cacheRead, cacheWrite, total := input + output + cacheRead + cacheWrite } }

/-! ## Providers and API keys -/

structure ProviderInfo where
  id : String
  name : String
  /-- API-key environment variables, in precedence order. -/
  envVars : List String

/-- Providers whose APIs lean-agent implements (pi's provider table, API-key auth only). -/
def providerTable : List ProviderInfo := [
  ⟨"amazon-bedrock", "Amazon Bedrock", ["AWS_BEARER_TOKEN_BEDROCK"]⟩,
  ⟨"ant-ling", "Ant Ling", ["ANT_LING_API_KEY"]⟩,
  ⟨"anthropic", "Anthropic", ["ANTHROPIC_API_KEY"]⟩,
  ⟨"baseten", "Baseten", ["BASETEN_API_KEY"]⟩,
  ⟨"cerebras", "Cerebras", ["CEREBRAS_API_KEY"]⟩,
  ⟨"deepseek", "DeepSeek", ["DEEPSEEK_API_KEY"]⟩,
  ⟨"fireworks", "Fireworks", ["FIREWORKS_API_KEY"]⟩,
  ⟨"google", "Google", ["GEMINI_API_KEY"]⟩,
  ⟨"groq", "Groq", ["GROQ_API_KEY"]⟩,
  ⟨"huggingface", "Hugging Face", ["HF_TOKEN"]⟩,
  ⟨"kimi-coding", "Kimi For Coding", ["KIMI_API_KEY"]⟩,
  ⟨"meta", "Meta", ["META_API_KEY"]⟩,
  ⟨"minimax", "MiniMax", ["MINIMAX_API_KEY"]⟩,
  ⟨"minimax-cn", "MiniMax CN", ["MINIMAX_CN_API_KEY"]⟩,
  ⟨"moonshotai", "Moonshot AI", ["MOONSHOT_API_KEY"]⟩,
  ⟨"moonshotai-cn", "Moonshot AI CN", ["MOONSHOT_API_KEY"]⟩,
  ⟨"nvidia", "NVIDIA", ["NVIDIA_API_KEY"]⟩,
  ⟨"openai", "OpenAI", ["OPENAI_API_KEY"]⟩,
  ⟨"opencode", "OpenCode Zen", ["OPENCODE_API_KEY"]⟩,
  ⟨"opencode-go", "OpenCode Go", ["OPENCODE_API_KEY"]⟩,
  ⟨"openrouter", "OpenRouter", ["OPENROUTER_API_KEY"]⟩,
  ⟨"qwen-token-plan", "Qwen Token Plan Team", ["QWEN_TOKEN_PLAN_TEAM_API_KEY", "QWEN_TOKEN_PLAN_API_KEY"]⟩,
  ⟨"qwen-token-plan-cn", "Qwen Token Plan Team CN", ["QWEN_TOKEN_PLAN_TEAM_CN_API_KEY", "QWEN_TOKEN_PLAN_CN_API_KEY"]⟩,
  ⟨"qwen-token-plan-individual", "Qwen Token Plan Individual", ["QWEN_TOKEN_PLAN_INDIVIDUAL_API_KEY", "QWEN_TOKEN_PLAN_API_KEY"]⟩,
  ⟨"qwen-token-plan-individual-cn", "Qwen Token Plan Individual CN", ["QWEN_TOKEN_PLAN_INDIVIDUAL_CN_API_KEY", "QWEN_TOKEN_PLAN_CN_API_KEY"]⟩,
  ⟨"together", "Together", ["TOGETHER_API_KEY"]⟩,
  ⟨"vercel-ai-gateway", "Vercel AI Gateway", ["AI_GATEWAY_API_KEY"]⟩,
  ⟨"xai", "xAI", ["XAI_API_KEY"]⟩,
  ⟨"xiaomi", "Xiaomi", ["XIAOMI_API_KEY"]⟩,
  ⟨"xiaomi-token-plan-ams", "Xiaomi Token Plan AMS", ["XIAOMI_TOKEN_PLAN_AMS_API_KEY"]⟩,
  ⟨"xiaomi-token-plan-cn", "Xiaomi Token Plan CN", ["XIAOMI_TOKEN_PLAN_CN_API_KEY"]⟩,
  ⟨"xiaomi-token-plan-sgp", "Xiaomi Token Plan SGP", ["XIAOMI_TOKEN_PLAN_SGP_API_KEY"]⟩,
  ⟨"zai", "Z.AI", ["ZAI_API_KEY"]⟩,
  ⟨"zai-coding-cn", "Z.AI Coding CN", ["ZAI_CODING_CN_API_KEY"]⟩]

/-- pi's `defaultModelPerProvider`, in its order (which the initial-model fallback walks). -/
def defaultModelPerProvider : List (String × String) := [
  ("amazon-bedrock", "us.anthropic.claude-opus-5-5"), ("ant-ling", "Ring-2.6-1T"), ("anthropic", "claude-opus-5-5"),
  ("openai", "gpt-6.1-sol"), ("nvidia", "nvidia/nemotron-3.5-super-vl-120b-a12b"), ("deepseek", "deepseek-v4-pro"),
  ("google", "gemini-4-argon"), ("openrouter", "moonshotai/kimi-k2.7-code"), ("vercel-ai-gateway", "zai/glm-5.3"),
  ("xai", "grok-4.7"), ("groq", "openai/gpt-oss-120b"), ("cerebras", "gpt-oss-120b"), ("zai", "glm-5.3"),
  ("zai-coding-cn", "glm-5.3"), ("minimax", "MiniMax-M3"), ("minimax-cn", "MiniMax-M3"),
  ("moonshotai", "kimi-k2.7-code"), ("moonshotai-cn", "kimi-k2.7-code"), ("huggingface", "moonshotai/Kimi-K2.7-Code"),
  ("fireworks", "accounts/fireworks/models/kimi-k3"), ("together", "moonshotai/Kimi-K3"), ("baseten", "zai-org/GLM-5.3"),
  ("opencode", "kimi-k2.7-code"), ("opencode-go", "kimi-k3.1-pro"), ("kimi-coding", "kimi-for-coding"),
  ("meta", "muse-spark-1.3"), ("qwen-token-plan", "qwen3.8-max"), ("qwen-token-plan-cn", "qwen3.8-max"),
  ("qwen-token-plan-individual", "qwen3.8-max"), ("qwen-token-plan-individual-cn", "qwen3.8-max"),
  ("xiaomi", "mimo-v2.6-pro"), ("xiaomi-token-plan-cn", "mimo-v2.6-pro"), ("xiaomi-token-plan-ams", "mimo-v2.6-pro"),
  ("xiaomi-token-plan-sgp", "mimo-v2.6-pro")]

/-- pi's `resolveConfigValue`: `!command` runs the command, `$VAR`/`${VAR}` read the environment,
`$$` and `$!` escape. -/
def resolveConfigValue (value : String) : IO String := do
  if value.startsWith "!" then
    let out ← IO.Process.output { cmd := "/bin/sh", args := #["-c", (value.drop 1).toString] }
    return out.stdout.trimAscii.toString
  let cs := value.toList.toArray
  let mut out := ""
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '$' && i + 1 < cs.size then
      let n := cs[i+1]!
      if n == '$' || n == '!' then
        out := out.push n; i := i + 2; continue
      if n == '{' then
        let rest := String.ofList (cs.extract (i + 2) cs.size).toList
        let name := (rest.splitOn "}").head!
        out := out ++ ((← IO.getEnv name).getD "")
        i := i + 3 + name.length; continue
      if n.isAlpha || n == '_' then
        let mut j := i + 1
        while j < cs.size && (cs[j]!.isAlphanum || cs[j]! == '_') do j := j + 1
        out := out ++ ((← IO.getEnv (String.ofList (cs.extract (i + 1) j).toList)).getD "")
        i := j; continue
    out := out.push c
    i := i + 1
  return out

/-- Credentials: a runtime `--api-key` override, then `<agentDir>/auth.json` (an API-key entry
owns its provider), then the provider's environment variables. -/
structure Auth where
  runtime : List (String × String) := []
  stored : Json := obj []
  custom : List (String × String) := []

def loadAuth : IO Auth := do
  let stored ← readJsonFile s!"{← agentDir}/auth.json"
  return { stored }

private def nonEmptyEnv (k : String) : IO (Option String) := do
  return (← IO.getEnv k).filter (!·.trimAscii.isEmpty)

def Auth.apiKey (a : Auth) (provider : String) : IO (Option String) := do
  if let some k := a.runtime.lookup provider then return some k
  if let some cred := field? a.stored provider then
    if str cred "type" == "api_key" then
      if let some k := (cred.getObjValAs? String "key").toOption then return some (← resolveConfigValue k)
  if let some k := a.custom.lookup provider then return some k
  for v in ((providerTable.find? (·.id == provider)).map (·.envVars)).getD [] do
    if let some k ← nonEmptyEnv v then return some k
  return none

/-- Whether requests to `provider` can authenticate. Bedrock also counts AWS environment
credentials and, unlike pi, shared AWS config files (the `default` profile). -/
def Auth.configured (a : Auth) (provider : String) : IO Bool := do
  if (← a.apiKey provider).isSome then return true
  if provider == "amazon-bedrock" then
    for v in ["AWS_PROFILE", "AWS_ACCESS_KEY_ID", "AWS_CONTAINER_CREDENTIALS_RELATIVE_URI",
              "AWS_CONTAINER_CREDENTIALS_FULL_URI", "AWS_WEB_IDENTITY_TOKEN_FILE", "AWS_BEDROCK_SKIP_AUTH"] do
      if (← nonEmptyEnv v).isSome then return true
    let home := (← IO.getEnv "HOME").getD ""
    return (← System.FilePath.pathExists s!"{home}/.aws/credentials") || (← System.FilePath.pathExists s!"{home}/.aws/config")
  -- models.json providers without a key (local servers) are always usable.
  return provider == "anthropic" && (← nonEmptyEnv "ANTHROPIC_AUTH_TOKEN").isSome

/-! ## Catalog loading -/

/-- Parse a `{provider: [model]}` document. -/
def parseCatalog (j : Json) : Array Model :=
  match j with
  | .obj kvs => kvs.toList.toArray.flatMap fun (provider, models) =>
      ((models.getArr?.toOption).getD #[]).filterMap fun m => Model.ofJson m { id := "", provider }
  | _ => #[]

initialize builtinCache : IO.Ref (Option (Array Model)) ← IO.mkRef none

def builtinModels : IO (Array Model) := do
  if let some ms ← builtinCache.get then return ms
  let ms := match Json.parse catalogData with
    | .ok j => parseCatalog j
    | .error _ => #[]
  builtinCache.set (some ms)
  return ms

/-- Seconds since the Unix epoch for an RFC 1123 date (`Mon, 16 Nov 2026 13:44:57 GMT`). -/
def parseHttpDate (s : String) : Nat := Id.run do
  let months := ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]
  match (s.splitOn " ").filter (!·.isEmpty) with
  | [_, d, mon, y, hms, _] =>
    let some day := d.toNat? | return 0
    let some year := y.toNat? | return 0
    let some m := months.idxOf? mon | return 0
    let t := (hms.splitOn ":").map (·.toNat?.getD 0)
    let (yy, mm) := if m + 1 ≤ 2 then (year - 1, m + 1 + 9) else (year, m + 1 - 3)
    let era := yy / 400
    let yoe := yy - era * 400
    let doy := (153 * mm + 2) / 5 + day - 1
    let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
    return (era * 146097 + doe - 719468) * 86400 + t[0]! * 3600 + t[1]! * 60 + t[2]!
  | _ => return 0

def modelsStorePath : IO String := return s!"{← agentDir}/models-store.json"

/-- Where a model's requests and credentials go: its API, endpoint, and extra headers. -/
def Model.endpoint (m : Model) : String × String × Array (String × String) := (m.api, m.baseUrl, m.headers)

/-- Overlay `provider`'s built-in models in `base`. A model with a built-in id takes the overlay's
metadata (name, cost, limits, thinking levels, compat flags) but keeps its built-in endpoint. A
new id is added only when its endpoint is one the provider's built-in models use. So a changed
pi.dev catalog or `models-store.json` cannot send a provider's key, or the conversation, to
another host. Unlike pi, which takes the whole entry. -/
def mergeOverlay (base : Array Model) (provider : String) (overlay : Array Model) : Array Model :=
  let builtin := base.filter (·.provider == provider)
  let replaced := base.map fun m =>
    if m.provider != provider then m else match overlay.find? (·.id == m.id) with
      | some o => { o with provider, api := m.api, baseUrl := m.baseUrl, headers := m.headers }
      | none => m
  replaced ++ overlay.filter fun o =>
    !builtin.any (·.id == o.id) && builtin.any (·.endpoint == o.endpoint)

/-- Apply pi's cache: a provider's stored models win when their `lastModified` is newer than the
snapshot, within `mergeOverlay`'s limits. -/
def applyStore (base : Array Model) (store : Json) : Array Model :=
  match store with
  | .obj kvs => kvs.toList.foldl (init := base) fun acc (provider, entry) =>
    let lastModified := (entry.getObjValAs? Nat "lastModified").toOption.getD 0
    if lastModified ≤ catalogGeneratedAt * 1000 then acc
    else
      let models := ((entry.getObjValAs? (Array Json) "models").toOption.getD #[]).filterMap fun m =>
        (Model.ofJson m { id := "", provider }).map fun md => { md with provider }
      mergeOverlay acc provider models
  | _ => base

/-- Whether to refresh the catalog in the background at startup. pi always does in the TUI and
RPC modes; lean-agent only when the global settings' `refreshModelCatalog` is true, and never
offline. `--refresh-models` refreshes on request, unless offline. -/
def backgroundCatalogRefresh (global : Settings) (offline : Bool) (mode : String) : Bool :=
  !offline && (mode == "tui" || mode == "rpc") && global.bool "refreshModelCatalog" false

/-- Refresh each provider's catalog from pi.dev into the cache (pi's 4-hour interval and
ETag handling). Returns how many providers changed. -/
def refreshCatalog (force := false) : IO Nat := do
  let path ← modelsStorePath
  let store ← readJsonFile path
  let now ← nowMs
  let mut entries : List (String × Json) := match store with | .obj kvs => kvs.toList | _ => []
  let mut changed := 0
  for p in providerTable do
    let stored := entries.lookup p.id
    let checkedAt := (stored.bind (·.getObjValAs? Nat "checkedAt" |>.toOption)).getD 0
    let hasModified := (stored.bind (·.getObjValAs? Nat "lastModified" |>.toOption)).isSome
    if !force && hasModified && now - checkedAt < 4 * 60 * 60 * 1000 then continue
    let etag := stored.bind (·.getObjValAs? String "etag" |>.toOption)
    let result ← try
        IO.FS.withTempFile fun _ headerPath => do
          let out ← IO.Process.output { cmd := "curl", args := #["--silent", "--max-time", "4",
              "--header", "accept: application/json", "--dump-header", headerPath.toString, "--write-out", "\n%{http_code}"] ++
            ((etag.map fun e => #["--header", s!"if-none-match: {e}"]).getD #[]) ++
            #[s!"https://pi.dev/api/models/providers/{p.id}?types=chat"] }
          let headers ← IO.FS.readFile headerPath
          pure (some (out, headers))
      catch _ => pure none
    let some (out, headers) := result | continue
    let lines := out.stdout.splitOn "\n"
    let status := (lines.getLast?.getD "").trimAscii.toString
    let header (name : String) := ((headers.splitOn "\n").find? (·.toLower.startsWith (name ++ ":"))).map fun l =>
      ((l.drop (name.length + 1)).trimAscii).toString
    let base := (stored.getD (obj [])).setObjVal! "checkedAt" (toJson now)
    if status == "200" then
      let body := "\n".intercalate lines.dropLast
      let models := match Json.parse body with
        | .ok (.arr xs) => xs
        | .ok j => (j.getObjValAs? (Array Json) "models").toOption.getD #[]
        | .error _ => #[]
      let entry := obj <| [("models", toJson models), ("checkedAt", toJson now),
        ("lastModified", toJson ((header "last-modified").map (parseHttpDate · * 1000) |>.getD 0))] ++
        ((header "etag").map (fun e => [("etag", toJson e)])).getD []
      entries := (entries.filter (·.1 != p.id)) ++ [(p.id, entry)]
      changed := changed + 1
    else
      entries := (entries.filter (·.1 != p.id)) ++ [(p.id, base)]
  if let some parent := (System.FilePath.mk path).parent then IO.FS.createDirAll parent
  IO.FS.writeFile path (obj entries).compress
  return changed

/-- The endpoint settings of a `models.json` provider, which also apply to the built-in models of
a provider with its name (pi: "API base URL. Also applies to the provider's built-in models."). -/
structure ProviderOverride where
  baseUrl : Option String := none
  headers : Array (String × String) := #[]

/-- pi's `findModelDefaults`: the built-in model whose API and endpoint a `models.json` entry
falls back to. Of the provider's built-in `models` it is the one with the entry's `id`, else one
with its API (`api`, when the entry or its provider names one), else an `openai-completions` one,
else the first. A provider's models can differ in both: OpenRouter's first one speaks
`anthropic-messages`. -/
def findModelDefaults (models : Array Model) (id : String) (api : Option String) : Option Model :=
  (models.find? (·.id == id)) <|> (api.bind fun a => models.find? (·.api == a)) <|>
    (models.find? (·.api == "openai-completions")) <|> models[0]?

/-- The providers of a `models.json` document (local servers such as Ollama, or a proxy for a
built-in provider): their models, their API keys, and their endpoint settings. As in pi's
`modelFromJson`, an entry uses its own `api` and `baseUrl`, else its provider's, else those of the
built-in model it falls back to (`findModelDefaults`). It takes nothing else from a built-in
model: an entry with the id of a built-in model replaces that model.

A Bedrock entry takes no `baseUrl` from the built-in model. Bedrock finds its endpoint from the
region of a request, and the catalog's endpoint names `us-east-1`: an entry that inherited it
would send an inference profile ARN of another region there. -/
def parseCustomModels (doc : Json) (builtin : Array Model) :
    IO (Array Model × List (String × String) × List (String × ProviderOverride)) := do
  let some (.obj providers) := field? doc "providers" | return (#[], [], [])
  let mut models := #[]
  let mut keys := []
  let mut overrides := []
  for (id, p) in providers.toList do
    let known := builtin.filter (·.provider == id)
    let text (j : Json) (k : String) : Option String := ((j.getObjValAs? String k).toOption).filter (!·.isEmpty)
    let baseUrl := text p "baseUrl"
    let api := text p "api"
    let headers ← match field? p "headers" with
      | some (.obj kvs) => kvs.toList.toArray.filterMapM fun (k, v) => do
          match v.getStr?.toOption with
          | some s => return some (k, ← resolveConfigValue s)
          | none => return none
      | _ => pure #[]
    if baseUrl.isSome || !headers.isEmpty then overrides := overrides ++ [(id, { baseUrl, headers })]
    if let some key := (p.getObjValAs? String "apiKey").toOption then
      let resolved ← resolveConfigValue key
      unless resolved.isEmpty do keys := keys ++ [(id, resolved)]
    for m in ((p.getObjValAs? (Array Json) "models").toOption.getD #[]) do
      let fallback := findModelDefaults known (str m "id") (text m "api" <|> api)
      let defaults : Model := {
        id := "", provider := id
        api := (api <|> fallback.map (·.api)).getD "openai-completions"
        baseUrl := (baseUrl <|> (fallback.filter (·.api != "bedrock-converse-stream")).map (·.baseUrl)).getD ""
        reasoning := false, input := #["text"], contextWindow := 128000, maxTokens := 16384 }
      if let some model := Model.ofJson m defaults then
        -- The provider's headers, then the entry's own: a request keeps the later value of a name.
        models := models.push { model with provider := id, headers := headers ++ model.headers }
  return (models, keys, overrides)

/-- pi's rules for `models.json`: a provider's `baseUrl` and `headers` also apply to the built-in
models of that provider, and a model entry adds a model or replaces the one with its id on that
provider. So a provider's key goes to the endpoint that was configured with it. -/
def applyCustomProviders (base custom : Array Model) (overrides : List (String × ProviderOverride)) : Array Model :=
  let overridden := base.map fun m => match overrides.lookup m.provider with
    | some o => { m with baseUrl := o.baseUrl.getD m.baseUrl, headers := m.headers ++ o.headers }
    | none => m
  overridden.filter (fun m => !custom.any fun c => c.provider == m.provider && c.id == m.id) ++ custom

/-- Every known model: the snapshot, the newer cached overlay, and `<agentDir>/models.json`. -/
def loadModels : IO (Array Model × List (String × String)) := do
  let store ← readJsonFile (← modelsStorePath)
  let base := applyStore (← builtinModels) store
  let (custom, keys, overrides) ← parseCustomModels (← readJsonFile s!"{← agentDir}/models.json") base
  return (applyCustomProviders base custom overrides, keys)

/-! ## Resolving model references (pi's `model-resolver.ts`) -/

inductive ModelMatch where
  | found (model : Model) (thinking : Option String := none)
  | ambiguous (candidates : List Model)
  | notFound
  deriving Inhabited

private def lower (s : String) : String := s.toLower

private def hasSub (s part : String) : Bool := (s.splitOn part).length > 1

/-- Split `provider/model` when the prefix names a known provider (longest id wins). -/
def splitProviderPrefix (text : String) (models : Array Model) : Option (String × String) :=
  let providers := (models.map (·.provider)).toList.eraseDups.mergeSort fun a b => a.length ≥ b.length
  providers.findSome? fun p =>
    if lower text |>.startsWith (lower p ++ "/") then
      let rest := (text.drop (p.length + 1)).trimAscii.toString
      if rest.isEmpty then none else some (p, rest)
    else none

/-- Aliases (`-latest`, or no `-YYYYMMDD` suffix) first, then the highest id. -/
def bestFuzzy (ms : List Model) : Option Model :=
  let dated (id : String) := id.length > 9 && (id.takeEnd 9).toString.startsWith "-" &&
    ((id.takeEnd 8).toString.all Char.isDigit)
  let alias (m : Model) := m.id.endsWith "-latest" || !dated m.id
  let pool := if ms.any alias then ms.filter alias else ms
  (pool.mergeSort fun a b => a.id ≥ b.id).head?

/-- Exact id match, then provider-prefixed id, then substring fuzzy match; `:<level>` suffixes
are tried only after the full text, so ids containing colons resolve. -/
partial def resolveModelReference (text : String) (models : Array Model) (usable : String → Bool)
    (provider : Option String := none) (fuzzy := true) : ModelMatch :=
  let text := text.trimAscii.toString
  let pool := match provider with
    | some p => models.filter (lower ·.provider == lower p)
    | none => models
  let decide (named : Option Model) (raw : List Model) : ModelMatch :=
    let others := raw.filter fun m => !(named.any fun n => n.provider == m.provider && n.id == m.id)
    let candidates := named.toList ++ others
    match candidates with
    | [] => .notFound
    | first :: _ =>
      if candidates.all (·.provider == first.provider) then .found first
      else match named with
        | some n => if usable n.provider then .found n
          else match others.filter (usable ·.provider) with
            | [one] => .found one
            | [] => .found n
            | _ => .ambiguous candidates
        | none => match others.filter (usable ·.provider) with
          | [one] => .found one
          | _ => .ambiguous candidates
  let exact (t : String) : ModelMatch :=
    let raw := (pool.filter (lower ·.id == lower t)).toList
    let named := (splitProviderPrefix t pool).bind fun (p, rest) =>
      let mine := pool.filter (lower ·.provider == lower p)
      (mine.find? (lower ·.id == lower rest)) <|>
      (if fuzzy then bestFuzzy (mine.filter fun m => hasSub (lower m.id) (lower rest) ||
        hasSub (lower m.name) (lower rest)).toList else none)
    decide named raw
  let fuzzyMatch (t : String) : ModelMatch :=
    let hits := (pool.filter fun m => hasSub (lower m.id) (lower t) || hasSub (lower m.name) (lower t)).toList
    let spans := (hits.map (·.provider)).eraseDups.length > 1
    let filtered := if spans then (match hits.filter (usable ·.provider) with | [] => hits | us => us) else hits
    match bestFuzzy filtered with
    | none => .notFound
    | some best =>
      let same := filtered.filter (·.id == best.id)
      if (same.map (·.provider)).eraseDups.length > 1 then .ambiguous same else .found best
  let attempt (t : String) : ModelMatch :=
    match exact t with
    | .notFound => if fuzzy then fuzzyMatch t else .notFound
    | r => r
  match attempt text with
  | .notFound =>
    match text.splitOn ":" with
    | parts@(_ :: _ :: _) =>
      let level := parts.getLast!
      if thinkingLevels.contains level then
        match resolveModelReference (":".intercalate parts.dropLast) models usable provider fuzzy with
        | .found m _ => .found m (some level)
        | r => r
      else .notFound
    | _ => .notFound
  | r => r

/-- pi's `findInitialModel`: the saved default, then each provider's default model in pi's order,
then the first available model. -/
def findInitialModel (models : Array Model) (configured : String → Bool) (settings : Settings) : Option Model :=
  let available := models.filter (configured ·.provider)
  let saved := do
    let p ← settings.string? "defaultProvider"
    let id ← settings.string? "defaultModel"
    available.find? fun m => m.provider == p && m.id == id
  saved <|> defaultModelPerProvider.findSome? (fun (p, id) => available.find? fun m => m.provider == p && m.id == id)
    <|> available[0]?

/-- `200K`, `1M`, `1.5M`, as pi's `--list-models` prints token counts. -/
def formatTokens (n : Nat) : String :=
  if n ≥ 1000000 then
    let tenths := (n * 10 + 500000) / 1000000
    if tenths % 10 == 0 then s!"{tenths / 10}M" else s!"{tenths / 10}.{tenths % 10}M"
  else if n ≥ 1000 then s!"{(n + 500) / 1000}K" else toString n

end LeanAgent
