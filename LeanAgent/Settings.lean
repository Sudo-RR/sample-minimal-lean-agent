-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.SystemPrompt

/-! Settings, after pi's `settings-manager.ts`: `<agentDir>/settings.json` deep-merged with the
project's `.lean-agent/settings.json` (project values win; objects merge, arrays and scalars are
replaced). Setters write the global file, as pi does. -/
namespace LeanAgent
open Lean

partial def deepMerge (base overlay : Json) : Json :=
  match base, overlay with
  | .obj b, .obj o =>
    obj <| (b.toList.map fun (k, v) => (k, match (Json.obj o).getObjVal? k with
        | .ok v' => deepMerge v v'
        | .error _ => v)) ++
      (o.toList.filter fun (k, _) => ((Json.obj b).getObjVal? k).toOption.isNone)
  | _, o => o

def readJsonFile (path : String) : IO Json := do
  if !(← System.FilePath.pathExists path) then return obj []
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => return j
  | .error e => throw <| IO.userError s!"Invalid JSON in {path}: {e}"

def globalSettingsPath : IO String := return s!"{← agentDir}/settings.json"

structure Settings where
  json : Json := obj []
  deriving Inhabited

/-- Global settings merged with the project's, which load only for trusted projects. -/
def loadSettings (cwd : String) (trusted := true) : IO Settings := do
  let global ← readJsonFile (← globalSettingsPath)
  let project ← match ← (if trusted then projectConfigDir cwd else pure none) with
    | some dir => readJsonFile s!"{dir}/settings.json"
    | none => pure (obj [])
  return { json := deepMerge global project }

def Settings.get? (s : Settings) (key : String) : Option Json := field? s.json key

def Settings.string? (s : Settings) (key : String) : Option String :=
  (s.get? key).bind (·.getStr?.toOption)

def Settings.bool (s : Settings) (key : String) (default : Bool) : Bool :=
  ((s.get? key).bind (·.getBool?.toOption)).getD default

def Settings.nat (s : Settings) (key : String) (default : Nat) : Nat :=
  ((s.get? key).bind (·.getNat?.toOption)).getD default

/-- A nested setting such as `compaction.reserveTokens`. -/
def Settings.path? (s : Settings) (keys : List String) : Option Json :=
  keys.foldl (fun acc k => acc.bind (field? · k)) (some s.json)

def Settings.strings (s : Settings) (key : String) : List String :=
  match s.get? key with
  | some (.arr xs) => xs.toList.filterMap (·.getStr?.toOption)
  | _ => []

/-- Write keys into the global settings file, keeping everything else. -/
def saveGlobalSettings (updates : List (String × Json)) : IO Unit := do
  let path ← globalSettingsPath
  let current ← readJsonFile path
  if let some parent := (System.FilePath.mk path).parent then IO.FS.createDirAll parent
  IO.FS.writeFile path ((deepMerge current (obj updates)).pretty ++ "\n")

end LeanAgent
