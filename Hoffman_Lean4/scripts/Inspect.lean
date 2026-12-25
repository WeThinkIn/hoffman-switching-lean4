import ReviewRoot
import Lean

/-!
Read the joint environment. No statement in the proof imports this file.
Input paths and declaration names are relative to the repository root.
Each local constant is checked, even when it is private or generated.
-/

open Lean Elab Command

namespace Inspection

def kind : ConstantInfo → String
  | .thmInfo _    => "theorem"
  | .defnInfo _   => "definition"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _   => "constructor"
  | .recInfo _    => "recursor"
  | .axiomInfo _  => "axiom"
  | .quotInfo _   => "quotient"

def readModules : IO (Array Name) := do
  let input ← IO.FS.readFile "Hoffman_Lean4/metadata/modules.json"
  let .ok raw := Json.parse input >>= Json.getArr?
    | throw (IO.userError "Invalid module inventory")
  raw.mapM fun row => do
    let .ok name := row.getObjValAs? String "name"
      | throw (IO.userError "Missing module name")
    return name.toName

def check (env : Environment) (mods : Array Name) (mod : Name) : CommandElabM Json := do
  let some i := env.getModuleIdx? mod | throwError "Unimported module {mod}"
  let data := env.header.moduleData[i.toNat]!
  let mut entries := #[]
  for ci in data.constants do
    let n := ci.name
    if ci.isUnsafe then throwError "Unsafe constant {n}"
    if let .axiomInfo _ := ci then throwError "Local axiom {n}"
    let mut implementationOf := ""
    if ci.isPartial then
      let some logical := Compiler.isUnsafeRecName? n | throwError "Partial declaration {n}"
      let ok := data.constants.any fun info => match info with
        | .defnInfo d => d.safety == .safe && d.name == logical
        | _ => false
      unless ok do throwError "No safe logical counterpart for {n}"
      implementationOf := logical.toString
    let mut refs : Array String := #[]
    for d in ci.getUsedConstantsAsSet do
      if !ci.isPartial && (Compiler.isUnsafeRecName? d).isSome then
        throwError "Runtime helper {d} referenced from {n}"
      if let some idx := env.getModuleIdxFor? d then
        if mods.contains env.header.moduleNames[idx.toNat]! then refs := refs.push d.toString
    let axs ← collectAxioms n
    for ax in axs do
      unless [`Classical.choice, `Quot.sound, `propext].contains ax do
        throwError "Dependency {ax} in {n}"
    let loc ← findDeclarationRanges? n
    entries := entries.push (Json.mkObj [
      ("name", toJson n.toString), ("kind", toJson (kind ci)),
      ("internal", toJson n.isInternal), ("private", toJson (isPrivateName n)),
      ("line", toJson (loc.map (·.selectionRange.pos.line))),
      ("last", toJson (loc.map (·.range.endPos.line))),
      ("backend", toJson implementationOf),
      ("axioms", toJson ((axs.map Name.toString).qsort (· < ·))),
      ("references", toJson (refs.qsort (· < ·)))])
  let imports := data.imports.filterMap fun imp =>
    if mods.contains imp.module then some imp.module.toString else none
  return Json.mkObj [("module", toJson mod.toString),
    ("imports", toJson imports), ("declarations", .arr entries)]

set_option maxHeartbeats 24000000 in
run_cmd do
  let env ← getEnv
  let mods ← readModules
  unless mods.size == 78 && mods.toList.eraseDups.length == mods.size do
    throwError "Expected 78 distinct project modules"
  for mod in mods do
    let info ← check env mods mod
    IO.println info.compress

end Inspection
