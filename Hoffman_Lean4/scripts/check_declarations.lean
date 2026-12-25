import Lean

/-!
Compare the compiled supplement and the repository, module by module.
The two search paths share only the external Lake packages and Lean.
Use Expr.equal on the elaborated types and all available bodies, including
proof terms. The check is deliberately stronger than definitional equality.
-/

open Lean

private def fail {α : Type} (s : String) : IO α := throw (IO.userError s)

private def kind : ConstantInfo → String
  | .thmInfo _    => "theorem"
  | .defnInfo _   => "definition"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _   => "constructor"
  | .recInfo _    => "recursor"
  | .axiomInfo _  => "axiom"
  | .quotInfo _   => "quotient"

private def load (dir : System.FilePath) (deps : SearchPath)
    (modules : List Name) : IO Environment := do
  for mod in modules do
    let path := dir / ((mod.toString.replace "." "/") ++ ".olean")
    unless ← path.pathExists do fail s!"Missing local object: {path}"
  searchPathRef.set (dir :: deps)
  importModules #[{ module := `AllProofs }] {}

private def declarations (env : Environment) (mod : Name) : IO (Array ConstantInfo) := do
  let some idx := env.getModuleIdx? mod | fail s!"Module not reached by AllProofs: {mod}"
  return env.header.moduleData[idx.toNat]!.constants

def main (args : List String) : IO Unit := do
  let oldDir :: newDir :: other := args | fail "Expected ORIGINAL CURRENT MODULE..."
  let mods := other.map String.toName
  unless mods.length == 65 && mods.eraseDups.length == 65 && mods.contains `AllProofs do
    fail "Expected all 65 original modules including both import roots"
  let sysroot ← findSysroot
  let pkgRoot := (← IO.currentDir) / ".lake" / "packages"
  let folder := (pkgRoot.toString.replace "\\" "/") ++ "/"
  let deps := ((← searchPathRef.get).filter fun p =>
    (p.toString.replace "\\" "/").startsWith folder) ++ [sysroot / "lib/lean"]
  unless deps.length == 10 do fail "Use lake env lean with the nine external packages"
  let old ← load oldDir deps mods
  let current ← load newDir deps mods
  let mut total := 0
  let mut defs := 0
  let mut proofs := 0
  let mut opaqueBodies := 0
  let mut named := 0
  let mut allNames : NameSet := {}
  let mut theoremNames : NameSet := {}
  let mut definitionNames : NameSet := {}
  let mut reports := #[]
  for mod in mods do
    let before ← declarations old mod
    let after ← declarations current mod
    unless before.size == after.size do fail s!"Declaration count changed in {mod}"
    let mut seen : NameSet := {}
    for a in before do
      unless !seen.contains a.name do fail s!"Duplicate name {a.name}"
      seen := seen.insert a.name
      allNames := allNames.insert a.name
      let some b := after.find? (fun d => d.name == a.name)
        | fail s!"Missing declaration {a.name} in {mod}"
      unless kind a == kind b && a.levelParams == b.levelParams &&
          a.isUnsafe == b.isUnsafe && a.isPartial == b.isPartial do
        fail s!"Kind, universes or safety changed: {a.name}"
      unless Expr.equal a.type b.type do fail s!"Type changed: {a.name}"
      match a.value? true, b.value? true with
      | some v, some w =>
        unless Expr.equal v w do fail s!"Body changed: {a.name}"
        match a with
        | .thmInfo _ =>
          proofs := proofs + 1
          theoremNames := theoremNames.insert a.name
        | .defnInfo _ =>
          defs := defs + 1
          definitionNames := definitionNames.insert a.name
        | .opaqueInfo _ => opaqueBodies := opaqueBodies + 1
        | _ => fail s!"Unexpected body: {a.name}"
      | none, none => pure ()
      | _, _ => fail s!"Body availability changed: {a.name}"
      unless a.name.isInternal do named := named + 1
      total := total + 1
    reports := reports.push <| Json.mkObj [("module", toJson mod.toString),
      ("declarations", toJson before.size)]
  unless total > 0 && proofs > 0 && defs > 0 do fail "No declarations compared"
  IO.println (Json.mkObj [("modules", toJson mods.length), ("types", toJson total),
    ("noninternal_entries", toJson named),
    ("distinct_names", toJson allNames.toList.length),
    ("distinct_theorem_names", toJson theoremNames.toList.length),
    ("distinct_definition_names", toJson definitionNames.toList.length), ("definition_bodies", toJson defs),
    ("proof_bodies", toJson proofs), ("opaque_bodies", toJson opaqueBodies),
    ("comparison", toJson "Lean.Expr.equal"), ("by_module", .arr reports)]).compress
