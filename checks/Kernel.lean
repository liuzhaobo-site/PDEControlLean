import LeanChecker
open Lean
set_option maxRecDepth 8192

private def ours (m : Name) := (`PDEControl).isPrefixOf m || (`TauCeti).isPrefixOf m

private def fullData (id : Name) : IO ModuleData := do
  let f ← findOLean id
  let server := OLeanLevel.server.adjustFileName f
  let hidden := OLeanLevel.private.adjustFileName f
  let files := if ← hidden.pathExists then #[f, server, hidden] else #[f]
  let parts ← readModuleDataParts files
  let some (header, _) := parts[0]? | throw <| IO.userError "missing header"
  unless header.isModule == (parts.size == 3) do throw <| IO.userError s!"missing or stale parts: {id}"
  IO.println s!"SPLIT|{id}|{header.isModule}"
  let some (body, _) := parts.back? | throw <| IO.userError "missing body"
  IO.println s!"MODULE|{id}|{body.constants.size}"
  return body

private structure Graph where
  nodes : NameSet := {}
  frontier : Array Import := #[]
  items : Array (Name × ConstantInfo) := #[]

private partial def visit (id : Name) : StateT Graph IO Unit := do
  if (← get).nodes.contains id then return
  let data ← fullData id
  modify fun g => { g with nodes := g.nodes.insert id, items := g.items ++ data.constants.map (id, ·) }
  for dep in data.imports do
    if ours dep.module then visit dep.module
    else modify fun g => { g with frontier := g.frontier.push dep }

private def renameProof (first next : ConstantInfo) (aliasName : Name) : IO ConstantInfo := do
  match first, next with
  | .thmInfo a, .thmInfo b =>
    if a.type == b.type && a.levelParams == b.levelParams then
      return .thmInfo { b with name := aliasName, all := [aliasName] }
    throw <| IO.userError s!"distinct statements at {b.name}"
  | _, _ => throw <| IO.userError s!"duplicate non-theorem at {next.name}"

private def checkGraph (g : Graph) : IO Unit := do
  let base ← importModules g.frontier {} (loadExts := false)
  if base.header.moduleNames.any ours then throw <| IO.userError "nonempty local base"
  let mut originals : Std.HashMap Name ConstantInfo := {}
  let mut work : Std.HashMap Name ConstantInfo := {}
  for (owner, item) in g.items do
    let n := item.name
    if item.isAxiom || item.isPartial || item.isUnsafe then throw <| IO.userError s!"invalid {n}"
    let mut target := item
    if let some old := originals[n]? then
      target ← renameProof old item (Name.str (`_localReplay ++ owner) n.toString)
      IO.println s!"LOCAL_DUPLICATE|{owner}|{n}"
    else
      originals := originals.insert n item
      if let some old := base.find? n then
        target ← renameProof old item (Name.str `_importReplay n.toString)
        IO.println s!"EXTERNAL_DUPLICATE|{n}"
    if work.contains target.name || (base.find? target.name).isSome then
      throw <| IO.userError s!"occupied replay name {target.name}"
    work := work.insert target.name target
  unless work.size == g.items.size do throw <| IO.userError "incomplete queue"
  let verified ← base.toKernelEnv.replay work
  for (key, expected) in work do
    let some got := verified.find? key | throw <| IO.userError s!"not replayed {key}"
    unless got.type == expected.type do throw <| IO.userError s!"type changed {key}"
  IO.println s!"modules={g.nodes.toList.length} constants={work.size} skipped=0 aliases={work.size-originals.size}"
  IO.println "PASS Lean kernel replay PDEControl"

#eval do
  let (_, graph) ← (visit `PDEControl).run {}
  checkGraph graph
