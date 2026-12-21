-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.Bedrock
import LeanAgent.Providers.OpenAICompletions
import LeanAgent.Providers.OpenAIResponses
import LeanAgent.Providers.Anthropic
import LeanAgent.Providers.Google

/-! Routing a model to its wire API (pi's provider `api` map). -/
namespace LeanAgent

def supportedApis : List String :=
  ["anthropic-messages", "openai-completions", "openai-responses", "google-generative-ai", "bedrock-converse-stream"]

/-- The stream function for every supported API; other APIs fail as pi reports them. -/
def providerStream (env : String → Option String) : StreamFn := fun model messages opts signal onEvent =>
  match model.api with
  | "bedrock-converse-stream" => bedrockStream env model messages opts signal onEvent
  | "anthropic-messages" => anthropicStream model messages opts signal onEvent
  | "openai-completions" => openaiCompletionsStream model messages opts signal onEvent
  | "openai-responses" => openaiResponsesStream model messages opts signal onEvent
  | "google-generative-ai" => geminiStream model messages opts signal onEvent
  | api => do
    let errorMessage := some s!"Provider {model.provider} has no API implementation for \"{api}\""
    let m : AssistantMessage := { api, provider := model.provider, model := model.id, stopReason := .error, errorMessage }
    onEvent { type := "error", snapshot := m }
    return m

end LeanAgent
