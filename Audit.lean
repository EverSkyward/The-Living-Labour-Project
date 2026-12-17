import Praxis
import Lean

/- Keep this file outside Lean's `module` mode so transitive imports retain
   private declarations and proof bodies. The audit roots are precisely the
   Praxis modules in the real import closure of the Praxis entry point. -/
open Lean

private partial def importClosure (imports : Std.HashMap Name (Array Import))
    (pending : List Name) (seen : Std.HashSet Name) : Std.HashSet Name :=
  match pending with
  | [] => seen
  | m :: rest =>
    if seen.contains m then importClosure imports rest seen
    else
      let next := (imports.getD m #[]).toList.map (·.module)
      importClosure imports (next ++ rest) (seen.insert m)

private def axiomNames (names : Array Name) : Array String :=
  (names.map toString).qsort (· < ·)

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut imports : Std.HashMap Name (Array Import) := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    imports := imports.insert m data.imports
  unless imports.contains `Praxis do throwError "missing import: Praxis"
  let reachable := importClosure imports [`Praxis] {}
  let isProject (m : Name) := reachable.contains m && (`Praxis).isPrefixOf m
  let mut roots : Std.HashSet Name := {}
  let mut modules := #[]
  let mut theorems := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless isProject m do continue
    let direct := data.imports.filterMap fun imp =>
      if isProject imp.module then some (toString imp.module) else none
    modules := modules.push (Json.mkObj [("name", toJson (toString m)), ("imports", toJson direct)])
    for c in data.constants do
      let n := c.name
      if c.isUnsafe then throwError "unsafe constant: {n} ({m})"
      if let .axiomInfo _ := c then throwError "local axiom: {n} ({m})"
      if roots.contains n then continue
      roots := roots.insert n
      unless wasOriginallyTheorem env n do continue
      unless !isPrivateName n && !n.isInternalOrNum && !env.isProjectionFn n do continue
      unless Meta.allowCompletion env n do continue
      if ← Elab.Command.liftCoreM (Meta.isEqnThm n) then continue
      let some loc ← findDeclarationRangesCore? n | continue
      -- Generated lemmas such as `@[ext]` output may inherit a command's
      -- location without having a distinct source range for their identifier.
      if loc.selectionRange = loc.range then continue
      let axioms ← collectAxioms n
      theorems := theorems.push (Json.mkObj [
        ("module", toJson (toString m)), ("name", toJson (toString n)),
        ("line", toJson loc.selectionRange.pos.line), ("axioms", toJson (axiomNames axioms))])
  -- Use a single visited set across all roots, including private declarations,
  -- generated helpers, and constants that are not theorems.
  let (_, state) := ((roots.toArray.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected transitive axiom: {ax}"
  IO.println (Json.mkObj [
    ("modules", toJson modules), ("theorems", toJson theorems),
    ("constants", toJson roots.size), ("axioms", toJson (axiomNames state.axioms))]).compress
