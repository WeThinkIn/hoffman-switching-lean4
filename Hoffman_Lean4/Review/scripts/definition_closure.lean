import ReviewRoot
import Lean

/-!
Measure what a reader must unfold in a statement, separately from the proof.
Start at each audited type. Traverse local data and predicate definitions,
including structure fields. Do not traverse proof terms or external libraries.
Run from the repository root with `lake env lean`.
-/

open Lean Meta Elab Command

namespace ReadingMetric

/-- Proof status under a binder needs a local context. For instance, a
proof-valued field can still have a predicate in its declared type. -/
private partial def visit (names : IO.Ref NameSet) (term : Expr) : MetaM Unit := do
  if ← isProof term then return
  match term with
  | .const c _ => names.modify (·.insert c)
  | .app fn arg =>
    visit names fn
    visit names arg
  | .letE n ty val body _ =>
    visit names ty
    visit names val
    withLetDecl n ty val fun x => visit names (body.instantiate1 x)
  | .forallE n ty body bi | .lam n ty body bi =>
    visit names ty
    withLocalDecl n bi ty fun x => visit names (body.instantiate1 x)
  | .proj family _ body =>
    names.modify (·.insert family)
    visit names body
  | .mdata _ body => visit names body
  | _ => pure ()

private def references (ci : ConstantInfo) : MetaM (String × NameSet) := do
  let seen ← IO.mkRef ({} : NameSet)
  visit seen ci.type
  let env ← getEnv
  let label ← match ci with
    | .defnInfo _ | .opaqueInfo _ => do
      if ← isProp ci.type then pure "proof"
      else
        if let some v := ci.value? true then visit seen v
        if env.isProjectionFn ci.name then pure "projection"
        else if ← isMatcher ci.name then pure "matcher"
        else pure "definition"
    | .inductInfo info => do
      for ctor in info.ctors do seen.modify (·.insert ctor)
      pure (if (getStructureInfo? env ci.name).isSome then "structure" else "inductive")
    | .ctorInfo info => do
      seen.modify (·.insert info.induct)
      pure "constructor"
    | .recInfo info => do
      for ind in info.all do seen.modify (·.insert ind)
      pure "recursor"
    | .thmInfo _ => pure "theorem"
    | _ => throwError "Unexpected project declaration {ci.name}"
  return (label, ← seen.get)

private def projects : IO (Array Name × Array Name) := do
  let text ← IO.FS.readFile "Hoffman_Lean4/metadata/modules.json"
  let .ok modules := Json.parse text >>= Json.getArr?
    | throw (IO.userError "Invalid module inventory")
  let mut files := #[]
  let mut roots := #[]
  for m in modules do
    let .ok name := m.getObjValAs? String "name" | throw (IO.userError "No module name")
    let .ok thms := m.getObjValAs? (Array String) "endpoints"
      | throw (IO.userError "No theorem list")
    files := files.push name.toName
    roots := roots ++ thms.map String.toName
  return (files, roots)

private def traceTypes (files roots : Array Name) : MetaM Unit := do
  let env ← getEnv
  let mut done : NameSet := {}
  let mut stack := roots
  while let some name := stack.back? do
    stack := stack.pop
    if done.contains name then continue
    done := done.insert name
    let ci ← getConstInfo name
    let (kind, refs) ← references ci
    let includeName := !name.isInternal &&
      ["definition", "matcher", "structure", "inductive"].contains kind
    let mut project := #[]
    let mut external := #[]
    for child in refs do
      let some idx := env.getModuleIdxFor? child | throwError "No module for {child}"
      if files.contains env.header.moduleNames[idx.toNat]! then
        stack := stack.push child
        project := project.push child.toString
      else
        external := external.push child.toString
    let some idx := env.getModuleIdxFor? name | throwError "No source for {name}"
    IO.println (Json.mkObj [
      ("name", toJson name.toString), ("module", toJson env.header.moduleNames[idx.toNat]!.toString),
      ("kind", toJson kind), ("counted", toJson includeName),
      ("local", toJson (project.qsort (· < ·))),
      ("external", toJson (external.qsort (· < ·)))]).compress

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 8192 in
run_cmd do
  let (files, roots) ← projects
  liftTermElabM <| traceTypes files roots

end ReadingMetric
