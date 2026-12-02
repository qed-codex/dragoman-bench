/-
Lists every constant that a compiled module adds to the environment, with the
facts needed to decide which ones are user-written targets.

Build with `lake build` in this directory, then run from the archive with its
build environment:
  lake env <path>/.lake/build/bin/listdecls [--signatures] <Module.Name> ...
With --signatures, each declaration with a source range also gets its
signature as Lean prints it, which includes section variables. With --uses,
each constant also lists the constants its type and value use, with the
module that defines each.
Prints one JSON object per line. All modules are imported together, so the
cost of loading Mathlib is paid once.
-/
import Lean
open Lean

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

def ppSig (env : Environment) (n : Name) : IO String := do
  let ctx : Core.Context := { fileName := "<listdecls>", fileMap := default,
                              options := Std.Format.format.width.set ({} : Options) 100 }
  let st : Core.State := { env }
  let (fmt, _) ← (PrettyPrinter.ppSignature n).toIO ctx st
  return fmt.fmt.pretty 100

unsafe def main (args : List String) : IO UInt32 := do
  let withSig := args.contains "--signatures"
  let withUses := args.contains "--uses"
  let args := args.filter (fun a => a != "--signatures" && a != "--uses")
  if args.isEmpty then
    IO.eprintln "usage: listdecls [--signatures] [--uses] <Module.Name> [<Module.Name> ...]"
    return 2
  let modNames := args.map String.toName
  initSearchPath (← findSysroot)
  -- Pretty-printing needs the notation and delaborator extensions, which are
  -- loaded only when the imported modules' initializers run.
  if withSig then enableInitializersExecution
  let env ← importModules (modNames.map fun m => { module := m }).toArray {} (trustLevel := 1024)
    (loadExts := withSig)
  let mut idxs : Std.HashMap Nat Name := {}
  for m in modNames do
    let some i := env.getModuleIdx? m | IO.eprintln s!"module not found: {m}"; return 3
    idxs := idxs.insert i.toNat m
  -- Instance attributes are read from each module's stored extension entries,
  -- so the extensions themselves need not be loaded.
  let mut instNames : Std.HashSet Name := {}
  for (i, _) in idxs.toList do
    for e in Meta.instanceExtension.ext.getModuleEntries env i do
      let entry := match e with
        | .global x => x
        | .scoped _ x => x
      if let some g := entry.globalName? then
        instNames := instNames.insert g
  let mut rows : Array (String × Nat × Nat × String) := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some mi := env.getModuleIdxFor? n | continue
    let some modName := idxs[mi.toNat]? | continue
    let ranges? := declRangeExt.find? (level := .server) env n
    let (line, col) := match ranges? with
      | some r => (r.range.pos.line, r.range.pos.column)
      | none => (0, 0)
    let obj := Json.mkObj [
      ("module", toJson modName.toString),
      ("name", toJson n.toString),
      ("user_name", toJson ((privateToUserName? n).getD n).toString),
      ("kind", toJson (kindOf ci)),
      ("line", toJson line),
      ("column", toJson col),
      ("has_range", toJson ranges?.isSome),
      ("private", toJson (isPrivateName n)),
      ("internal", toJson n.isInternal),
      ("projection", toJson (env.isProjectionFn n)),
      ("structure", toJson (isStructure env n)),
      ("instance", toJson (instNames.contains n)),
      ("aux_recursor", toJson (isAuxRecursor env n)),
      ("no_confusion", toJson (isNoConfusion env n)),
      ("matcher", toJson (Meta.isMatcherCore env n)),
      ("reserved", toJson (isReservedName env n)),
      ("level_params", toJson (ci.levelParams.map Name.toString)),
      ("end_line", toJson (ranges?.map (·.range.endPos.line) |>.getD 0)),
      ("end_column", toJson (ranges?.map (·.range.endPos.column) |>.getD 0))
    ]
    let obj := if withUses then
        let used := ci.getUsedConstantsAsSet.toList.map fun u =>
          let m := match env.getModuleIdxFor? u with
            | some i => env.allImportedModuleNames[i.toNat]!.toString
            | none => ""
          Json.arr #[toJson u.toString, toJson m]
        obj.setObjVal! "uses" (Json.arr used.toArray)
      else obj
    let obj ← if withSig && ranges?.isSome && !n.isInternal then
        pure (obj.setObjVal! "signature" (toJson (← ppSig env n)))
      else pure obj
    rows := rows.push (modName.toString, line, col, obj.compress)
  let lt := fun (a b : String × Nat × Nat × String) =>
    a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 &&
      (a.2.2.1 < b.2.2.1 || (a.2.2.1 == b.2.2.1 && a.2.2.2 < b.2.2.2)))))
  for r in rows.qsort lt do
    IO.println r.2.2.2
  return 0
