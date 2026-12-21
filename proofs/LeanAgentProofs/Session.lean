-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: MIT-0

import LeanAgent
import LeanAgentProofs.Private
import Init.Internal.Order.While

/-! Sessions (`LeanAgent/Session.lean`): resolving a branch of the session tree, the JSON round trip of
persisted messages (system prompt section order included), and choosing the sessions of a
working directory. -/
namespace LeanAgentProofs
open LeanAgent

/-- `e` has no parent in the session: no parent id, a self-reference, or a parent id that names
no entry. -/
def IsRoot (s : SessionState) (e : Entry) : Prop :=
  e.parentId = none ∨ e.parentId = some e.id ∨ ∀ x ∈ s.entries, e.parentId ≠ some x.id

end LeanAgentProofs

namespace LeanAgentProofs.Session
open LeanAgent Lean

/-- Invariant rule for a `while` loop in `Id` that decreases a measure: `P` holds before each
iteration and `R` when the loop exits. -/
theorem loop_inv_id {β : Type} (f : Unit → β → Id (ForInStep β)) (P R : β → Prop) (μ : β → Nat)
    (hstep : ∀ b, P b → match (f () b).run with
      | .done b' => R b'
      | .yield b' => P b' ∧ μ b' < μ b)
    (b : β) (hb : P b) : R (Loop.forIn Loop.mk b f).run := by
  rw [Loop.forIn_eq_of_monadTail]
  have h := hstep b hb
  revert h
  show (match (f () b).run with | .done b' => R b' | .yield b' => P b' ∧ μ b' < μ b) →
    R (match (f () b).run with | .done val => val | .yield val => (Loop.forIn Loop.mk val f).run)
  cases (f () b).run with
  | done b' => exact id
  | yield b' =>
    intro ⟨h1, h2⟩
    exact loop_inv_id f P R μ hstep b' h1
termination_by μ b
decreasing_by exact h2

/-- `loop_inv_id` for `do let r ← <while loop>; k r` in `Id`. -/
theorem loop_bind_id {β γ : Type} {f : Unit → β → Id (ForInStep β)} {g : β → Id γ} {b : β}
    (P R : β → Prop) (μ : β → Nat) (Q : γ → Prop)
    (hstep : ∀ b, P b → match (f () b).run with
      | .done b' => R b'
      | .yield b' => P b' ∧ μ b' < μ b)
    (hb : P b) (hg : ∀ r, R r → Q (g r).run) : Q (forIn Loop.mk b f >>= g).run :=
  hg _ (loop_inv_id f P R μ hstep b hb)

/-! ## `SessionState.branch` -/

/-- What the `branch` loop maintains: `path` is leaf-first and parent-linked, and `cur` is the
parent of its last entry. -/
structure BranchInv (s : SessionState) (id : String) (cur : Option Entry) (guard : Nat)
    (path : Array Entry) : Prop where
  mem : ∀ e ∈ path, e ∈ s.entries
  curMem : ∀ e, cur = some e → e ∈ s.entries
  chain : ∀ k (h : k + 1 < path.size), path[k].parentId = some path[k + 1].id
  link : ∀ e l, cur = some e → path.back? = some l → l.parentId = some e.id
  head : ∀ f, path[0]? = some f → f.id = id
  start : path = #[] → cur = s.entries.find? (·.id == id)
  root : cur = none → ∀ l, path.back? = some l → IsRoot s l
  count : guard + path.size = s.entries.size + 1 ∨ cur = none

theorem find?_id {xs : Array Entry} {id : String} {e : Entry} (h : xs.find? (·.id == id) = some e) :
    e ∈ xs ∧ e.id = id := by
  refine ⟨Array.mem_of_find?_eq_some h, ?_⟩
  have := Array.find?_some h
  simpa using this

theorem BranchInv.step {s : SessionState} {id : String} {e : Entry} {guard : Nat} {path : Array Entry}
    (inv : BranchInv s id (some e) guard path) (hg : guard > 0) :
    BranchInv s id (e.parentId.bind fun p => if (p == e.id) = true then none else s.entries.find? (·.id == p))
      (guard - 1) (path.push e) := by
  constructor
  · intro x hx
    rcases Array.mem_push.1 hx with hx | rfl
    · exact inv.mem x hx
    · exact inv.curMem _ rfl
  · intro x hx
    cases hp : e.parentId with
    | none => simp [hp] at hx
    | some p =>
      simp only [hp, Option.bind_some] at hx
      split at hx
      · cases hx
      · exact (find?_id hx).1
  · intro k hk
    simp only [Array.size_push] at hk
    by_cases hlast : k + 1 < path.size
    · rw [Array.getElem_push_lt (by omega), Array.getElem_push_lt hlast]
      exact inv.chain k hlast
    · have hk' : k + 1 = path.size := by omega
      rw [Array.getElem_push_lt (by omega)]
      simp only [hk', Array.getElem_push_eq]
      have hb : path.back? = some path[k] := by
        rw [Array.back?_eq_getElem?]; simp [show path.size - 1 = k by omega]
      exact inv.link e path[k] rfl hb
  · intro x l hx hl
    simp only [Array.back?_push, Option.some.injEq] at hl
    subst hl
    cases hp : e.parentId with
    | none => simp [hp] at hx
    | some p =>
      simp only [hp, Option.bind_some] at hx
      split at hx
      · cases hx
      · rw [(find?_id hx).2]
  · intro f hf
    by_cases hemp : path = #[]
    · subst hemp
      simp only [List.push_toArray, List.nil_append, List.getElem?_toArray, List.getElem?_cons_zero,
        Option.some.injEq] at hf
      subst hf
      exact (find?_id ((inv.start rfl).symm)).2
    · have hpos : 0 < path.size := by
        rcases path with ⟨_ | _⟩ <;> simp_all
      rw [Array.getElem?_push_lt hpos] at hf
      exact inv.head f (by simpa [Array.getElem?_eq_getElem hpos] using hf)
  · intro h; simp at h
  · intro hnone l hl
    simp only [Array.back?_push, Option.some.injEq] at hl
    subst hl
    unfold IsRoot
    cases hp : e.parentId with
    | none => exact Or.inl rfl
    | some p =>
      simp only [hp, Option.bind_some] at hnone
      split at hnone
      · rename_i heq
        exact Or.inr (Or.inl (by simp_all))
      · refine Or.inr (Or.inr ?_)
        intro x hx heq
        have := Array.find?_eq_none.1 hnone x hx
        simp_all
  · left
    rcases inv.count with h | h
    · simp only [Array.size_push]; omega
    · cases h

end LeanAgentProofs.Session

namespace LeanAgentProofs
open LeanAgent Lean Session

/-! ## The session tree -/

/-- What `SessionState.branch` returns: session entries, root first, each the parent of the
next, ending at the requested entry (`fromId`, else the leaf), and nonempty when that entry
exists. The first entry is a root unless the walk used all `entries.size + 1` steps (a parent
chain longer than the session, which needs a cycle; that last step is not proved here). -/
def BranchSpec (s : SessionState) (fromId : Option String) (b : Array Entry) : Prop :=
  (∀ e ∈ b, e ∈ s.entries) ∧
  (∀ k (h : k + 1 < b.size), b[k + 1].parentId = some b[k].id) ∧
  (∀ l, b.back? = some l → some l.id = (fromId <|> s.leaf)) ∧
  (∀ r, b[0]? = some r → IsRoot s r ∨ b.size = s.entries.size + 1) ∧
  (∀ id, (fromId <|> s.leaf) = some id → (∃ e ∈ s.entries, e.id = id) → b ≠ #[])

theorem branch_spec (s : SessionState) (fromId : Option String) : BranchSpec s fromId (s.branch fromId) := by
  unfold SessionState.branch
  dsimp only
  split
  · rename_i id hid
    apply loop_bind_id (fun r => BranchInv s id r.fst r.snd.fst r.snd.snd)
      (fun r => BranchInv s id r.fst r.snd.fst r.snd.snd ∧ (r.fst = none ∨ r.snd.fst = 0))
      (fun r => r.snd.fst) (BranchSpec s fromId)
    · rintro ⟨cur, guard, path⟩ inv
      dsimp only at inv ⊢
      by_cases hg : guard > 0
      · cases cur with
        | some e =>
          simp only [hg, ↓reduceIte]
          exact ⟨inv.step hg, by dsimp only; omega⟩
        | none =>
          simp only [hg, ↓reduceIte]
          exact ⟨{ inv with count := Or.inr rfl }, Or.inl rfl⟩
      · simp only [hg, ↓reduceIte]
        exact ⟨inv, Or.inr (by dsimp only; omega)⟩
    · constructor
      · simp
      · intro e he; exact (find?_id he).1
      · simp
      · simp
      · simp
      · intro _; rfl
      · simp
      · left; simp
    · rintro ⟨cur, guard, path⟩ ⟨inv, hexit⟩
      dsimp only at inv hexit ⊢
      show BranchSpec s fromId path.reverse
      have hback : ∀ l, path.reverse[0]? = some l → path.back? = some l := by
        intro l hl
        rw [Array.back?_eq_getElem?]
        have hpos : 0 < path.size := by
          rcases path with ⟨_ | _⟩
          · simp at hl
          · simp
        rw [Array.getElem?_reverse hpos] at hl
        simpa using hl
      refine ⟨fun e he => inv.mem e (Array.mem_reverse.1 he), ?_, ?_, ?_, ?_⟩
      · intro k hk
        simp only [Array.size_reverse] at hk
        simp only [Array.getElem_reverse]
        have := inv.chain (path.size - 1 - (k + 1)) (by omega)
        simp only [show path.size - 1 - (k + 1) + 1 = path.size - 1 - k by omega] at this
        exact this
      · intro l hl
        rw [hid]
        have : path[0]? = some l := by
          rw [Array.back?_eq_getElem?] at hl
          simp only [Array.size_reverse] at hl
          rcases path with ⟨_ | ⟨x, xs⟩⟩
          · simp at hl
          · simp_all
        exact congrArg some (inv.head l this)
      · intro r hr
        rcases hexit with h | h
        · exact Or.inl (inv.root h r (hback r hr))
        · rcases inv.count with hc | hc
          · right; simp only [Array.size_reverse]; omega
          · exact Or.inl (inv.root hc r (hback r hr))
      · intro id' hid' ⟨e, he, heid⟩ hemp
        rw [hid] at hid'
        cases hid'
        have hp : path = #[] := by simpa using hemp
        have hcur := inv.start hp
        have hnone : cur = none := by
          rcases hexit with h | h
          · exact h
          · rcases inv.count with hc | hc
            · simp [hp] at hc; omega
            · exact hc
        rw [hnone] at hcur
        have := Array.find?_eq_none.1 hcur.symm e he
        simp_all
  · refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    rename_i hnone
    intro id hid
    exact absurd hid (hnone id)


/-! ## Persisted messages -/

/-- Every content block survives the session file's JSON encoding unchanged. -/
theorem Content.ofJson_encode (c : Content) : Content.ofJson? c.encode = some c := by
  cases c with
  | text t => rfl
  | image d m => rfl
  | thinking t s r =>
    by_cases h : s.isEmpty
    · have hs : s = "" := by simpa using h
      subst hs
      cases r <;> rfl
    · cases r
      · simp only [Content.encode, h]; rfl
      · simp only [Content.encode, h]; rfl
  | toolCall id name args err =>
    cases err <;> rfl

namespace Session

theorem contentOf_eq (j : Json) : (private% LeanAgent.Session LeanAgent.contentOf) j = match field? j "content" with
    | some (.str s) => #[.text s]
    | some (.arr xs) => xs.filterMap Content.ofJson?
    | _ => #[] := rfl

theorem filterMap_ofJson_encode (cs : Array Content) :
    (cs.map Content.encode).filterMap Content.ofJson? = cs := by
  rw [Array.filterMap_map]
  have : (Content.ofJson? ∘ Content.encode) = some := funext Content.ofJson_encode
  rw [this, Array.filterMap_some]

end Session

/-- A user message reads back from its session JSON unchanged. -/
theorem Message.ofJson_user (content : Array Content) (ts : Nat) :
    Message.ofJson? (toJson (LeanAgent.Message.user content ts)) = some (.user content ts) := by
  have hrole : str (toJson (LeanAgent.Message.user content ts)) "role" = "user" := rfl
  have hts : ((toJson (LeanAgent.Message.user content ts)).getObjValAs? Nat "timestamp").toOption = some ts := rfl
  have hc : field? (toJson (LeanAgent.Message.user content ts)) "content" =
    some (.arr (content.map Content.encode)) := rfl
  simp only [Message.ofJson?, hrole, hts, contentOf_eq, hc, filterMap_ofJson_encode]
  rfl

/-- A tool result reads back from its session JSON unchanged: id, name, content, details, error
flag, duration, and timestamp. -/
theorem Message.ofJson_toolResult (r : ToolResultMessage) :
    Message.ofJson? (toJson (LeanAgent.Message.toolResult r)) = some (.toolResult r) := by
  obtain ⟨id, name, content, details, isError, dur, ts⟩ := r
  cases dur with
  | none =>
    have hrole : str (toJson (LeanAgent.Message.toolResult ⟨id, name, content, details, isError, none, ts⟩))
      "role" = "toolResult" := rfl
    have hc : field? (toJson (LeanAgent.Message.toolResult ⟨id, name, content, details, isError, none, ts⟩))
      "content" = some (.arr (content.map Content.encode)) := rfl
    simp only [Message.ofJson?, hrole, contentOf_eq, hc, filterMap_ofJson_encode]
    rfl
  | some d =>
    have hrole : str (toJson (LeanAgent.Message.toolResult ⟨id, name, content, details, isError, some d, ts⟩))
      "role" = "toolResult" := rfl
    have hc : field? (toJson (LeanAgent.Message.toolResult ⟨id, name, content, details, isError, some d, ts⟩))
      "content" = some (.arr (content.map Content.encode)) := rfl
    simp only [Message.ofJson?, hrole, contentOf_eq, hc, filterMap_ofJson_encode]
    rfl

/-! ## System messages, including section order -/

namespace Session

/-- How `ToJson Message` writes one section value. -/
def encSection (p : String × Option String) : String × Json :=
  (p.1, match p.2 with | some s => toJson s | none => Json.null)

theorem eraseDups_of_nodup {l : List String} (h : l.Nodup) : l.eraseDups = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.eraseDups_cons]
    have ha : a ∉ l := (List.nodup_cons.1 h).1
    have hf : l.filter (fun b => !b == a) = l := by
      rw [List.filter_eq_self]
      intro b hb
      have : b ≠ a := fun e => ha (e ▸ hb)
      simpa using this
    rw [hf, ih (List.nodup_cons.1 h).2]

theorem filterMap_congr {α β : Type} {f g : α → Option β} {l : List α} (h : ∀ x ∈ l, f x = g x) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem decSection (p : String × Option String) : (encSection p).2.getStr?.toOption = p.2 := by
  obtain ⟨_, v⟩ := p
  cases v <;> rfl

theorem orderSections_ofList (S : List (String × Option String)) (h : (S.map (·.1)).Nodup) :
    orderSections (S.map (·.1)) (Std.TreeMap.Raw.ofList (S.map encSection) compare) = S.toArray := by
  have hwf : (Std.TreeMap.Raw.ofList (S.map encSection) compare).WF := Std.TreeMap.Raw.WF.ofList
  have hkeys : (S.map encSection).map Prod.fst = S.map (·.1) := by
    simp [encSection, List.map_map, Function.comp_def]
  have hdistinct : (S.map encSection).Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
    have h' : ((S.map encSection).map Prod.fst).Nodup := by rw [hkeys]; exact h
    rw [List.Nodup, List.pairwise_map] at h'
    refine h'.imp ?_
    intro a b hab heq
    exact hab (Std.LawfulEqCmp.compare_eq_iff_eq.1 heq)
  have hget : ∀ p ∈ S, (Std.TreeMap.Raw.ofList (S.map encSection) compare)[p.1]? = some (encSection p).2 := by
    intro p hp
    apply Std.TreeMap.Raw.getElem?_ofList_of_mem (k := p.1) (Std.ReflCmp.compare_self) hdistinct
    exact List.mem_map.2 ⟨p, hp, rfl⟩
  have hnone : ∀ n, n ∉ S.map (·.1) → (Std.TreeMap.Raw.ofList (S.map encSection) compare)[n]? = none := by
    intro n hn
    apply Std.TreeMap.Raw.getElem?_ofList_of_contains_eq_false
    rw [hkeys]
    simpa using hn
  have hmemkeys : ∀ k v, (k, v) ∈ (Std.TreeMap.Raw.ofList (S.map encSection) compare).toList → k ∈ S.map (·.1) := by
    intro k v hkv
    have h1 := (Std.TreeMap.Raw.mem_toList_iff_getElem?_eq_some hwf).1 hkv
    by_cases hk : k ∈ S.map (·.1)
    · exact hk
    · rw [hnone k hk] at h1; cases h1
  unfold orderSections
  dsimp only
  rw [List.eraseDups_append, eraseDups_of_nodup h, List.filterMap_append]
  -- names from `sectionOrder` give back `S`
  have h1 : (S.map (·.1)).filterMap (fun n => ((Std.TreeMap.Raw.ofList (S.map encSection) compare).get? n).map
      fun v => (n, v.getStr?.toOption)) = S := by
    rw [List.filterMap_map]
    conv => rhs; rw [← List.filterMap_some (l := S)]
    apply filterMap_congr
    intro p hp
    simp only [Function.comp_apply, Std.TreeMap.Raw.get?_eq_getElem?, hget p hp, Option.map_some]
    rw [decSection]
  -- the fallback names add nothing
  have h2 : ((promptSectionOrder.removeAll (S.map (·.1))).eraseDups).filterMap (fun n =>
      ((Std.TreeMap.Raw.ofList (S.map encSection) compare).get? n).map fun v => (n, v.getStr?.toOption)) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro n hn
    have : n ∉ S.map (·.1) := by
      have := List.mem_eraseDups.1 hn
      simp only [List.removeAll, List.mem_filter] at this
      simpa using this.2
    simp [Std.TreeMap.Raw.get?_eq_getElem?, hnone n this]
  -- every key is named
  have h3 : (Std.TreeMap.Raw.ofList (S.map encSection) compare).toList.filterMap (fun x =>
      if ((S.map (·.1)) ++ (promptSectionOrder.removeAll (S.map (·.1))).eraseDups).contains x.1 then none
      else some (x.1, x.2.getStr?.toOption)) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro ⟨k, v⟩ hkv
    have := hmemkeys k v hkv
    simp [this]
  rw [h1, h2, h3]
  simp


theorem fromJson_toJson_strings (xs : Array String) :
    (fromJson? (toJson xs) : Except String (Array String)) = .ok xs := by
  show (xs.map toJson).mapM fromJson? = _
  rw [Array.mapM_eq_mapM_toList]
  simp only [Array.toList_map, List.mapM_map]
  have : ∀ (l : List String), List.mapM (fun s => (fromJson? (toJson s) : Except String String)) l = .ok l := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simp only [List.mapM_cons, ih]; rfl
  rw [show (fromJson? ∘ toJson : String → Except String String) = fun s => fromJson? (toJson s) from rfl, this]
  rfl

theorem fromJson_arr_json (xs : Array Json) :
    (fromJson? (Json.arr xs) : Except String (Array Json)) = .ok xs := by
  show xs.mapM fromJson? = _
  rw [Array.mapM_eq_mapM_toList]
  have : ∀ (l : List Json), List.mapM (fun s => (fromJson? s : Except String Json)) l = .ok l := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simp only [List.mapM_cons, ih]; rfl
  rw [show (fromJson? : Json → Except String Json) = fun s => fromJson? s from rfl, this]
  rfl

theorem sys_lookup (m : SystemMessage) (k : String)
    (hk : k = "role" ∨ k = "content" ∨ k = "timestamp") :
    (toJson (LeanAgent.Message.system m)).getObjVal? k =
      (Json.mkObj [("role", toJson "system"), ("content", toJson m.content), ("timestamp", toJson m.timestamp)]).getObjVal? k := by
  rcases hk with rfl | rfl | rfl <;>
  · cases h1 : m.sections.isEmpty <;> cases h2 : m.toolsAdded.isEmpty <;> cases h3 : m.toolsRemoved.isEmpty <;>
      simp only [toJson, h1, h2, h3] <;> rfl

theorem sys_sections (m : SystemMessage) :
    (toJson (LeanAgent.Message.system m)).getObjVal? "sections" =
      (if m.sections.isEmpty then .error "property not found: sections"
       else .ok (obj (m.sections.toList.map encSection))) := by
  cases h1 : m.sections.isEmpty <;> cases h2 : m.toolsAdded.isEmpty <;> cases h3 : m.toolsRemoved.isEmpty <;>
    simp only [toJson, h1, h2, h3] <;> rfl

theorem sys_sectionOrder (m : SystemMessage) :
    (toJson (LeanAgent.Message.system m)).getObjVal? "sectionOrder" =
      (if m.sections.isEmpty then .error "property not found: sectionOrder"
       else .ok (toJson (m.sections.map (·.1)))) := by
  cases h1 : m.sections.isEmpty <;> cases h2 : m.toolsAdded.isEmpty <;> cases h3 : m.toolsRemoved.isEmpty <;>
    simp only [toJson, h1, h2, h3] <;> rfl

theorem sys_toolsAdded (m : SystemMessage) :
    (toJson (LeanAgent.Message.system m)).getObjVal? "toolsAdded" =
      (if m.toolsAdded.isEmpty then .error "property not found: toolsAdded"
       else .ok (toJson m.toolsAdded)) := by
  cases h1 : m.sections.isEmpty <;> cases h2 : m.toolsAdded.isEmpty <;> cases h3 : m.toolsRemoved.isEmpty <;>
    simp only [toJson, h1, h2, h3] <;> rfl

theorem sys_toolsRemoved (m : SystemMessage) :
    (toJson (LeanAgent.Message.system m)).getObjVal? "toolsRemoved" =
      (if m.toolsRemoved.isEmpty then .error "property not found: toolsRemoved"
       else .ok (toJson (m.toolsRemoved.map fun n => obj [("name", toJson n)]))) := by
  cases h1 : m.sections.isEmpty <;> cases h2 : m.toolsAdded.isEmpty <;> cases h3 : m.toolsRemoved.isEmpty <;>
    simp only [toJson, h1, h2, h3] <;> rfl


/-- The system message inside a message, if it is one. -/
def systemPart? : LeanAgent.Message → Option SystemMessage
  | .system s => some s
  | _ => none

theorem currentTools_map (msgs : Array LeanAgent.Message) (g : LeanAgent.Message → LeanAgent.Message)
    (hg : ∀ m, systemPart? (g m) = systemPart? m) :
    currentTools (msgs.map g) = currentTools msgs := by
  unfold currentTools
  simp only [Array.forIn_map, bind_pure]
  refine congrArg (fun f => Id.run (forIn msgs (#[] : Array Tool) f)) ?_
  funext a y
  have h := hg a
  cases a <;> cases hga : g _ <;> simp only [hga, systemPart?, reduceCtorEq, Option.some.injEq] at h ⊢ <;>
    first | (subst h; rfl) | rfl

theorem currentSections_map (msgs : Array LeanAgent.Message) (g : LeanAgent.Message → LeanAgent.Message)
    (hg : ∀ m, systemPart? (g m) = systemPart? m) :
    currentSections (msgs.map g) = currentSections msgs := by
  unfold currentSections
  simp only [Array.forIn_map, bind_pure]
  refine congrArg (fun f => Id.run (forIn msgs (#[] : Array (String × String)) f)) ?_
  funext a y
  have h := hg a
  cases a <;> cases hga : g _ <;> simp only [hga, systemPart?, reduceCtorEq, Option.some.injEq] at h ⊢ <;>
    first | (subst h; rfl) | rfl

theorem filterMap_map_congr {α : Type} (msgs : Array LeanAgent.Message) (g : LeanAgent.Message → LeanAgent.Message)
    (F : LeanAgent.Message → Option α) (hF : ∀ m, F (g m) = F m) : (msgs.map g).filterMap F = msgs.filterMap F := by
  rw [Array.filterMap_map]
  congr 1
  funext m
  exact hF m

/-- `currentSystemMessage` only looks at system messages. -/
theorem currentSystemMessage_map (msgs : Array LeanAgent.Message) (g : LeanAgent.Message → LeanAgent.Message)
    (hg : ∀ m, systemPart? (g m) = systemPart? m) :
    currentSystemMessage (msgs.map g) = currentSystemMessage msgs := by
  unfold currentSystemMessage
  rw [currentTools_map msgs g hg, currentSections_map msgs g hg, filterMap_map_congr msgs g _ ?_]
  intro a
  have h := hg a
  cases a <;> cases hga : g _ <;> simp only [hga, systemPart?, reduceCtorEq, Option.some.injEq] at h ⊢ <;>
    first | (subst h; rfl) | rfl


theorem assistant_role (a : AssistantMessage) : str (toJson (LeanAgent.Message.assistant a)) "role" = "assistant" := by
  cases h1 : a.errorMessage <;> cases h2 : a.rawStopReason <;> cases h3 : a.thinkingLevel <;>
    cases h4 : a.durationMs <;> simp only [toJson, h1, h2, h3, h4, opt, List.append_nil] <;> rfl

/-- Whether a system message's section names are distinct (true for other messages). -/
def distinctSections : LeanAgent.Message → Bool
  | .system s => decide (s.sections.toList.map (·.1)).Nodup
  | _ => true

end Session

/-- A system message with distinct section names reads back from its session JSON unchanged,
sections in their original order included: `sectionOrder` records the order that the `sections`
object (ordered by key) loses. -/
theorem Message.ofJson_system (m : SystemMessage) (h : (m.sections.toList.map (·.1)).Nodup) :
    Message.ofJson? (toJson (LeanAgent.Message.system m)) = some (.system m) := by
  have hrole : str (toJson (LeanAgent.Message.system m)) "role" = "system" := by
    unfold str; rw [Json.getObjValAs?, Json.getObjValD, sys_lookup m "role" (by simp)]; rfl
  have hcontent : field? (toJson (LeanAgent.Message.system m)) "content" = some (.str m.content) := by
    unfold field?; rw [sys_lookup m "content" (by simp)]; rfl
  have hts : ((toJson (LeanAgent.Message.system m)).getObjValAs? Nat "timestamp").toOption.getD 0 = m.timestamp := by
    rw [Json.getObjValAs?, Json.getObjValD, sys_lookup m "timestamp" (by simp)]; rfl
  have hsec : field? (toJson (LeanAgent.Message.system m)) "sections" =
      if m.sections.isEmpty then none
      else some (.obj (Std.TreeMap.Raw.ofList (m.sections.toList.map encSection) compare)) := by
    unfold field?; rw [sys_sections]; split <;> rfl
  have horder : ((toJson (LeanAgent.Message.system m)).getObjValAs? (Array String) "sectionOrder").toOption.getD #[] =
      m.sections.map (·.1) := by
    rw [Json.getObjValAs?, Json.getObjValD, sys_sectionOrder]
    split
    · rename_i he
      simp only [Array.isEmpty_iff] at he
      simp [he]; rfl
    · simp only [Except.toOption, Option.getD_some]
      rw [fromJson_toJson_strings]; rfl
  have htools : ((toJson (LeanAgent.Message.system m)).getObjValAs? (Array Json) "toolsAdded").toOption.getD #[] =
      m.toolsAdded.map toJson := by
    rw [Json.getObjValAs?, Json.getObjValD, sys_toolsAdded]
    split
    · rename_i he
      simp only [Array.isEmpty_iff] at he
      simp [he]; rfl
    · simp only [Except.toOption, Option.getD_some]
      rw [show toJson m.toolsAdded = Json.arr (m.toolsAdded.map toJson) from rfl, fromJson_arr_json]; rfl
  have hremoved : ((toJson (LeanAgent.Message.system m)).getObjValAs? (Array Json) "toolsRemoved").toOption.getD #[] =
      m.toolsRemoved.map fun n => obj [("name", toJson n)] := by
    rw [Json.getObjValAs?, Json.getObjValD, sys_toolsRemoved]
    split
    · rename_i he
      simp only [Array.isEmpty_iff] at he
      simp [he]; rfl
    · simp only [Except.toOption, Option.getD_some]
      rw [show toJson (m.toolsRemoved.map fun n => obj [("name", toJson n)]) =
        Json.arr ((m.toolsRemoved.map fun n => obj [("name", toJson n)]).map toJson) from rfl, fromJson_arr_json]
      simp only [Array.map_map]
      rfl
  have ht : (m.toolsAdded.filterMap fun t =>
      ((toJson t).getObjValAs? String "name").toOption.map fun name =>
        ({ name, description := str (toJson t) "description",
           parameters := (field? (toJson t) "parameters").getD (obj []) } : Tool)) = m.toolsAdded := by
    conv => rhs; rw [← Array.filterMap_some (xs := m.toolsAdded)]
    congr 1
  have hr : (m.toolsRemoved.map fun n => str (obj [("name", toJson n)]) "name") = m.toolsRemoved := by
    conv => rhs; rw [← Array.map_id m.toolsRemoved]
    congr 1
  simp only [Message.ofJson?, hrole, hcontent, hts, hsec, horder, htools, hremoved, Array.map_map,
    Array.filterMap_map, Function.comp_def, ht, hr]
  cases he : m.sections.isEmpty
  · simp only [Bool.false_eq_true, if_false]
    rw [Array.toList_map, orderSections_ofList _ h]
  · simp only [if_true]
    have : m.sections = #[] := by simpa using he
    rw [← this]

namespace Session

/-- A message after a JSON round trip, as a reloaded session reads it. -/
def reload (m : LeanAgent.Message) : LeanAgent.Message := (Message.ofJson? (toJson m)).getD m

theorem systemPart_reload (m : LeanAgent.Message) (hm : distinctSections m = true) :
    systemPart? (reload m) = systemPart? m := by
  cases m with
  | system s =>
    simp only [distinctSections, decide_eq_true_eq] at hm
    simp [reload, Message.ofJson_system s hm]
  | user c ts => simp [reload, Message.ofJson_user]
  | toolResult r => simp [reload, Message.ofJson_toolResult]
  | assistant a =>
    have : ∃ a', Message.ofJson? (toJson (LeanAgent.Message.assistant a)) = some (.assistant a') :=
      ⟨_, by simp only [Message.ofJson?, assistant_role]; rfl⟩
    obtain ⟨a', ha'⟩ := this
    simp [reload, ha', systemPart?]

end Session

/-- Reloading a transcript leaves the system prompt `currentSystemMessage` renders unchanged:
same text, same sections in the same order, same tools. This needs distinct section names in
each system message, which `systemPromptParts` and `promptUpdate` produce. -/
theorem currentSystemMessage_reload (msgs : Array LeanAgent.Message)
    (h : ∀ s, LeanAgent.Message.system s ∈ msgs → (s.sections.toList.map (·.1)).Nodup) :
    currentSystemMessage (msgs.map reload) = currentSystemMessage msgs := by
  let g : LeanAgent.Message → LeanAgent.Message := fun m => if distinctSections m then reload m else m
  have hmap : msgs.map reload = msgs.map g := by
    apply Array.map_congr_left
    intro m hm
    have : distinctSections m = true := by
      cases m with
      | system s => simpa [distinctSections] using h s hm
      | _ => rfl
    simp [g, this]
  rw [hmap]
  apply currentSystemMessage_map
  intro m
  simp only [g]
  split
  · exact systemPart_reload m (by assumption)
  · rfl

namespace Session

/-- The first system message `AgentSession.promptUpdate` builds, for cwd `/work` and the tools
`read` and `bash`, from the shipped `systemPromptParts`. -/
def shippedPrompt : LeanAgent.Message :=
  let (preamble, sections) := systemPromptParts "/work" ["read", "bash"]
  .system { content := preamble, sections := sections.map fun (k, v) => (k, some v) }

def sectionNames : Option LeanAgent.Message → Array String
  | some (.system s) => s.sections.map (·.1)
  | _ => #[]

/-- A system message as pi or an older lean-agent writes it: no `sectionOrder`. -/
def olderPrompt : Json := Json.mkObj [("role", toJson "system"), ("content", toJson "P"),
  ("sections", Json.mkObj [("tools", toJson "T"), ("rules", toJson "R"), ("cwd", toJson "C"),
    ("zeta", toJson "Z"), ("alpha", toJson "A")]),
  ("timestamp", toJson (0 : Nat))]

end Session

/-- The shipped prompt's sections read back in pi's order (`tools`, `rules`, `cwd`), not sorted. -/
theorem shipped_sections_order_kept :
    sectionNames (some shippedPrompt) = #["tools", "rules", "cwd"] ∧
    sectionNames (Message.ofJson? (toJson shippedPrompt)) = #["tools", "rules", "cwd"] := by
  decide +kernel

/-- Without `sectionOrder` (files written by pi or older lean-agent), known sections come back in
pi's prompt order and the others after them, by name. -/
theorem older_sections_order :
    sectionNames (Message.ofJson? olderPrompt) = #["tools", "rules", "cwd", "alpha", "zeta"] := by
  decide +kernel

/-! ## Choosing sessions for a working directory -/

/-- Every session `selectSessions` keeps for a cwd has that cwd in its header. `listSessions`
applies it, so `-c` and the resume picker only offer sessions of the current directory, and
`--session <id>` reports a session of another directory as one from a different project. -/
theorem selectSessions_cwd (cwd : String) (infos : Array SessionInfo) :
    ∀ i ∈ selectSessions (some cwd) infos, i.cwd = cwd := by
  intro i hi
  simp only [selectSessions, Array.mem_filter, beq_iff_eq] at hi
  exact hi.2

/-- No session of the cwd is lost: every listed session whose header names the cwd is kept. -/
theorem selectSessions_complete (cwd : String) (infos : Array SessionInfo) :
    ∀ i ∈ infos, i.cwd = cwd → i ∈ selectSessions (some cwd) infos := by
  intro i hi hc
  simp [selectSessions, hi, hc]

/-- Two different working directories share one session directory, because `encodeCwd` (pi's
encoding, kept for compatibility) maps both `/` and `-` to `-`. `selectSessions_cwd` makes this
harmless: sessions are told apart by the `cwd` in their header. -/
theorem encodeCwd_collision : "/a/b" ≠ "/a-b" ∧ encodeCwd "/a/b" = encodeCwd "/a-b" := by
  decide +kernel

end LeanAgentProofs
