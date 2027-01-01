import PDEControl
import Lean.Util.CollectAxioms

open Lean Elab Command
set_option maxRecDepth 8192

private def inspectEntry (owner : Name) (entry : ConstantInfo) : CommandElabM Unit := do
  let id := entry.name
  if entry.isUnsafe || entry.isPartial || entry.isAxiom then
    throwError "forbidden declaration {owner}.{id}"
  let canonical ← getConstInfo id
  unless canonical.type == entry.type && canonical.levelParams == entry.levelParams do
    throwError "inconsistent import of {id}"
  let deps ← collectAxioms id
  let bad := deps.filter fun a => ! ([`Classical.choice, `Quot.sound, `propext].contains a)
  unless bad.isEmpty do throwError "unexpected dependencies of {id}: {bad}"
  let tag := if entry.isTheorem then "thm" else "other"
  IO.println s!"CHECK|{owner}|{tag}|{id}|{deps}"

run_cmd do
  let hdr := (← getEnv).header
  unless hdr.moduleNames.size == hdr.moduleData.size do throwError "inconsistent module table"
  let mut count := 0
  let mut total := 0
  let mut proofs := 0
  for i in [:hdr.moduleNames.size] do
    let id := hdr.moduleNames[i]!
    unless (`PDEControl).isPrefixOf id || (`TauCeti).isPrefixOf id do continue
    let some data := hdr.moduleData[i]? | throwError "missing module"
    let entries := data.constants
    IO.println s!"MODULE|{id}|{entries.size}"
    for item in entries do inspectEntry id item
    count := count + 1
    total := total + entries.size
    proofs := proofs + (entries.filter (·.isTheorem)).size
  unless proofs > 0 do throwError "no proofs inspected"
  IO.println s!"PASS modules={count} declarations={total} theorems={proofs} skipped_by_replay=0"
