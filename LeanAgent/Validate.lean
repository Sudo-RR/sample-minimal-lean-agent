-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent.Core

/-! Tool argument validation, after pi's `validateToolArguments` (`packages/ai/src/utils/validation.ts`).
pi compiles full JSON Schema with coercion; this port covers the subset tool schemas use:
`type`, `properties`, `required`, `items`, and `enum`. As in pi, models' common slips are
coerced: numeric and boolean strings, a single value for an array, and `null` for an
omitted optional property. -/
namespace LeanAgent
open Lean

private def typeName : Json → String
  | .null => "null" | .bool _ => "boolean" | .num _ => "number" | .str _ => "string"
  | .arr _ => "array" | .obj _ => "object"

private def isInteger (n : JsonNumber) : Bool := n.exponent == 0 || n.mantissa % (10 ^ n.exponent : Nat) == 0

/-- Coerce and check `value` against `schema`, collecting `(path, message)` errors. -/
partial def checkSchema (schema value : Json) (path : String) : StateM (Array (String × String)) Json := do
  let errorCount := (← get).size
  let coerced ← coerce
  -- As in pi, `enum` applies to the coerced value.
  if let some (.arr options) := field? schema "enum" then
    if (← get).size == errorCount && !options.contains coerced then
      modify (·.push (path, "must be equal to one of the allowed values"))
  return coerced
where coerce : StateM (Array (String × String)) Json := do
  let fail (msg : String) : StateM (Array (String × String)) Json := do
    modify (·.push (path, msg)); return value
  match str schema "type" with
  | "string" => match value with
    | .str _ => return value
    | .num n => return .str n.toString
    | .bool b => return .str (toString b)
    | _ => fail "must be string"
  | "number" | "integer" =>
    let wantInt := str schema "type" == "integer"
    let num? : Option JsonNumber := match value with
      | .num n => some n
      | .str s => match Json.parse s.trimAscii.toString with | .ok (.num n) => some n | _ => none
      | _ => none
    match num? with
    | some n => if wantInt && !isInteger n then fail "must be integer" else return .num n
    | none => fail s!"must be {str schema "type"}"
  | "boolean" => match value with
    | .bool _ => return value
    | .str "true" => return .bool true
    | .str "false" => return .bool false
    | _ => fail "must be boolean"
  | "array" =>
    let items := match value with | .arr xs => xs | v => #[v]
    match field? schema "items" with
    | some itemSchema => return .arr (← items.mapIdxM fun i v => checkSchema itemSchema v s!"{path}.{i}")
    | none => return .arr items
  | "object" => match value with
    | .obj kvs =>
      let properties := (field? schema "properties").getD (obj [])
      let required := ((field? schema "required").bind (·.getArr?.toOption)).getD #[]
      let mut result : List (String × Json) := []
      for (key, v) in kvs.toList do
        let isRequired := required.contains (.str key)
        match field? properties key with
        | some propSchema =>
          if v == .null && !isRequired then continue
          result := (key, ← checkSchema propSchema v (if path == "root" then key else s!"{path}.{key}")) :: result
        | none => result := (key, v) :: result
      for r in required do
        if let .str key := r then
          unless result.any (·.1 == key) do
            modify (·.push (path, s!"must have required property '{key}'"))
      return obj result.reverse
    | _ => fail "must be object"
  | _ => return value

/-- Validated (coerced) arguments, or pi's error text listing every failure. -/
def validateToolArguments (tool : Tool) (toolName : String) (arguments : Json)
    (argumentsError : Option String := none) : Except String Json := do
  if let some err := argumentsError then
    throw s!"Invalid arguments for tool \"{toolName}\": {err}"
  let (value, errors) := (checkSchema tool.parameters arguments "root").run #[]
  if errors.isEmpty then return value
  let lines := errors.toList.map fun (path, msg) => s!"  - {path}: {msg}"
  throw s!"Validation failed for tool \"{toolName}\":\n{"\n".intercalate lines}\n\nReceived arguments:\n{arguments.pretty}"

end LeanAgent
