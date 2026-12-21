import Lean

open Lean

/-!
  export_kernel_deps.lean — Fast Lean 4 kernel dependency exporter (`trustLevel := 0`).

  Uses explicit `ConstantInfo.thmInfo` proof-term matching (never `value?` alone,
  which drops theorem proofs!) and a global **memoized** axiom-set cache so
  exporting hundreds of Mathlib-heavy theorems completes in seconds.
-/

private def kindOf : ConstantInfo → String
  | .thmInfo _    => "theorem"
  | .defnInfo _   => "def"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _  => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _   => "ctor"
  | .recInfo _    => "rec"
  | .quotInfo _   => "quot"

private def proofExpr? : ConstantInfo → Option Expr
  | .thmInfo t    => some t.value
  | .defnInfo d   => some d.value
  | .opaqueInfo o => some o.value
  | _             => none

private def dedupNames (xs : Array Name) : Array Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut out : Array Name := #[]
  for x in xs do
    if !seen.contains x then
      seen := seen.insert x
      out := out.push x
  return out

private structure AxState where
  cache   : Std.HashMap Name (Array Name) := {}
  inStack : Std.HashSet Name := {}

private def unionNames (a b : Array Name) : Array Name := Id.run do
  let mut s : Std.HashSet Name := {}
  let mut out : Array Name := #[]
  for x in a do
    if !s.contains x then s := s.insert x; out := out.push x
  for x in b do
    if !s.contains x then s := s.insert x; out := out.push x
  return out

private def fastDirectDeps (cinfo : ConstantInfo) : Array Name :=
  let t := cinfo.type.getUsedConstants
  match proofExpr? cinfo with
  | some v => t ++ v.getUsedConstants
  | none   => t

-- Iterative post-order DFS with global memoization across all exported constants
private partial def collectAxiomsMemo (env : Environment) (root : Name)
    (st : AxState) : (Array Name × AxState) :=
  if let some res := st.cache.get? root then
    (res, st)
  else Id.run do
    let mut cache := st.cache
    let mut stack : Array (Name × Bool) := #[(root, false)]
    let mut active : Std.HashSet Name := {}
    let mut localVisited : Std.HashSet Name := {}
    while !stack.isEmpty do
      let (n, expanded) := stack.back!
      stack := stack.pop
      if cache.contains n then
        continue
      if !expanded then
        if localVisited.contains n then
          continue
        localVisited := localVisited.insert n
        match env.find? n with
        | none => cache := cache.insert n #[]
        | some (.axiomInfo _) => cache := cache.insert n #[n]
        | some cinfo =>
          stack := stack.push (n, true)
          active := active.insert n
          let deps := fastDirectDeps cinfo
          for d in deps do
            if !cache.contains d && !localVisited.contains d then
              stack := stack.push (d, false)
      else
        active := active.erase n
        match env.find? n with
        | none => cache := cache.insert n #[]
        | some (.axiomInfo _) => cache := cache.insert n #[n]
        | some cinfo =>
          let mut acc : Array Name := #[]
          for d in fastDirectDeps cinfo do
            if let some ds := cache.get? d then
              acc := unionNames acc ds
          cache := cache.insert n acc
    return (cache.getD root #[], { st with cache := cache })

private def truncStr (s : String) (n : Nat) : String :=
  if s.length > n then (s.take n).toString ++ "…" else s

private def ppTypeString (env : Environment) (e : Expr) : IO String := do
  let opts := Options.empty.setBool `pp.unicode.fun true
  let ctx : Core.Context := { fileName := "<export>", fileMap := FileMap.ofString "", options := opts }
  let st : Core.State := { env := env }
  match ← (Meta.MetaM.run' (Meta.ppExpr e)).run ctx st |>.toBaseIO with
  | .ok (fmt, _) => pure (truncStr (fmt.pretty 120) 2000)
  | .error _     => pure (truncStr e.dbgToString 800)

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    IO.eprintln "Usage: export_kernel_deps.lean <ModuleName1> [ModuleName2 ...]"
    IO.Process.exit 1
  initSearchPath (← findSysroot)
  let modNames := args.toArray.map String.toName
  let imports := modNames.map fun m => { module := m : Import }
  let env ← importModules imports {} (trustLevel := 0)
  let allMods := env.allImportedModuleNames
  let mut targetIdxs : Array Nat := #[]
  let mut idxToMod : Std.HashMap Nat String := {}
  for i in [:allMods.size] do
    let mname := allMods[i]!
    if modNames.contains mname then
      targetIdxs := targetIdxs.push i
      idxToMod := idxToMod.insert i mname.toString
  IO.println "KERNEL_EXPORT_BEGIN"
  let mut count : Nat := 0
  let mut axState : AxState := {}
  for i in [:targetIdxs.size] do
    let mIdx := targetIdxs[i]!
    let mName := idxToMod.getD mIdx ""
    let modData := env.header.moduleData[mIdx]!
    for cinfo in modData.constants do
      let cname := cinfo.name
      let typeDeps := (dedupNames cinfo.type.getUsedConstants).map Name.toString
      let proofDeps := match proofExpr? cinfo with
        | some v => (dedupNames v.getUsedConstants).map Name.toString
        | none   => #[]
      let (axsRaw, nextSt) := collectAxiomsMemo env cname axState
      axState := nextSt
      let axioms := (axsRaw.map Name.toString).qsort (· < ·)
      let tyStr ← ppTypeString env cinfo.type
      let obj : Json := Json.mkObj [
        ("module", Json.str mName),
        ("name", Json.str cname.toString),
        ("kind", Json.str (kindOf cinfo)),
        ("isPrivate", Json.bool (isPrivateName cname)),
        ("isInternal", Json.bool cname.isInternalDetail),
        ("elaboratedType", Json.str tyStr),
        ("typeDeps", toJson typeDeps),
        ("proofDeps", toJson proofDeps),
        ("axioms", toJson axioms)
      ]
      IO.println obj.compress
      count := count + 1
  IO.println s!"KERNEL_EXPORT_END {count}"
