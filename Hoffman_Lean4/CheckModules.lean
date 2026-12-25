import GoalRoot
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.Compiler.Old

/-! Read-only inspection of already compiled modules. This file is never
imported by the formalization and supplies no proof. -/
open Lean

set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let mut total := 0
  let mut thms := 0
  let mut modules := 0
  let mut used : NameSet := {}
  for name in env.header.moduleNames do
    if name.toString.startsWith "Hoffman" || name == `GoalRoot then
      let some idx := env.getModuleIdx? name | throwError "missing module {name}"
      let decls := env.header.moduleData[idx.toNat]!.constants
      let mut count := 0
      for ci in decls do
        if ci.isUnsafe then throwError "unsafe declaration {ci.name} in {name}"
        if ci.isPartial then
          -- Lean generates a separate runtime implementation for recursive
          -- definitions. Require the total logical definition in this module.
          let some fn := Compiler.isUnsafeRecName? ci.name
            | throwError "unexpected partial declaration {ci.name}"
          unless decls.any (fun entry => match entry with
            | .defnInfo info => info.name == fn && info.safety == .safe
            | _ => false) do
            throwError "missing total definition for {ci.name}"
          IO.println s!"BACKEND {ci.name} {name}"
        else
          -- This covers the type and the value, including opaque bodies.
          for dep in ci.getUsedConstantsAsSet do
            if (Compiler.isUnsafeRecName? dep).isSome then
              throwError "unexpected reference to backend {dep} in {ci.name}"
        match ci with
        | .axiomInfo _ => throwError "unexpected axiom {ci.name} in {name}"
        | .thmInfo _ => count := count + 1
        | _ => pure ()
        for ax in (← collectAxioms ci.name) do
          unless [ `propext, `Classical.choice, `Quot.sound ].contains ax do
            throwError "unexpected dependency {ax} in {ci.name}"
          used := used.insert ax
      total := total + decls.size
      thms := thms + count
      modules := modules + 1
      IO.println s!"MODULE {name} {decls.size} {count}"
  if total == 0 || thms == 0 then throwError "no local declarations found"
  IO.println s!"CHECKED {modules} {total} {thms} {used.toList}"

