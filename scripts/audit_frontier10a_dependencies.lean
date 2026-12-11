/-
# Frontier 10A proof dependency audit

From the Lean workspace, use
`lake env lean --run ../scripts/audit_frontier10a_dependencies.lean MODULE THEOREM ...`.
Use Lean 4.36 and the pinned Lake dependencies. The checker audits only the
explicitly supplied qualified theorem names. Success does not certify that
any other theorem exists or that a wider task is complete.
-/

import Lean

open Lean

/-- Follow all explicitly referenced constants, including types and opaque proof bodies. -/
def directDependencies (info : ConstantInfo) : Array Name := Id.run do
  let mut names := info.type.getUsedConstants
  if let some value := info.value? (allowOpaque := true) then
    names := names ++ value.getUsedConstants
  match info with
  | .inductInfo val => names := names ++ val.all.toArray ++ val.ctors.toArray
  | .ctorInfo val => names := names.push val.induct
  | .recInfo val =>
      names := names ++ val.all.toArray
      for rule in val.rules do
        names := (names.push rule.ctor) ++ rule.rhs.getUsedConstants
  | _ => pure ()
  return names

def forbiddenTokens : Array String :=
  #["Weil1948Inputs", "Part47o", "SingleProgressionTypeI", "circleIntegral"]

def hasToken (needle : String) (s : String) : Bool :=
  (s.splitOn needle).length > 1

def auditRoot (env : Environment) (root : Name) : IO Bool := do
  let mut queue := #[root]
  let mut visited : NameSet := ({} : NameSet).insert root
  let mut index := 0
  let mut hits := forbiddenTokens.map fun _ => (#[] : Array (Name × Name))
  let mut axioms : Array Name := #[]
  let modNames := env.allImportedModuleNames
  match env.find? root with
  | some (.thmInfo _) => pure ()
  | _ => throw (IO.userError s!"Audit root is not a verified theorem: {root}")
  while index < queue.size do
    let name := queue[index]!
    index := index + 1
    let some info := env.find? name
      | throw (IO.userError s!"Missing proof dependency in complete private import: {name}")
    let module := (env.getModuleIdxFor? name).map
      (fun idx => modNames[idx.toNat]!) |>.getD .anonymous
    for j in [:forbiddenTokens.size] do
      let token := forbiddenTokens[j]!
      if hasToken token name.toString || hasToken token module.toString then
        hits := hits.modify j (·.push (name, module))
    if let .axiomInfo _ := info then
      axioms := axioms.push name
    for dep in directDependencies info do
      if !visited.contains dep then
        visited := visited.insert dep
        queue := queue.push dep
  IO.println s!"{root}: {queue.size} reachable declarations"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let unexpected := axioms.filter fun name => !allowed.contains name
  IO.println s!"  kernel axiom declarations: {axioms}"
  for j in [:forbiddenTokens.size] do
    IO.println s!"  {forbiddenTokens[j]!}: {hits[j]!.size}"
    for (name, module) in hits[j]!.take 10 do
      IO.println s!"    {name} ({module})"
  return unexpected.isEmpty && hits.all (·.isEmpty)

/-- A complete import is required; exported-only imports may omit proof bodies. -/
def main (args : List String) : IO UInt32 := do
  let moduleName :: roots := args
    | throw (IO.userError "Usage: <module> <theorem> [<theorem> ...]")
  if roots.isEmpty then throw (IO.userError "At least one theorem is required")
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := moduleName.toName, importAll := true }] {}
    (level := .private)
  let mut ok := true
  for root in roots do
    if !(← auditRoot env root.toName) then ok := false
  return if ok then 0 else 1
