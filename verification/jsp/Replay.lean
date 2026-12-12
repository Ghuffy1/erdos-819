import Lean
import Lean.Replay

/- Independent check harness. Input files are the actual compiled modules.
   Replay proof declarations on top of imported upstream libraries only. -/
open Lean
def project : List Name := [`Base, `Combine819, `Model, `Phase, `Seed819, `Slots819, `Tracks, `ROCore.AmplifiedSeed, `ROCore.Blocks, `ROCore.BufferResponse, `ROCore.Buffers, `ROCore.BuffersPacking, `ROCore.BuffersSchedule, `ROCore.Construction, `ROCore.Cyclic, `ROCore.Deployment, `ROCore.DigitFamily, `ROCore.DigitShift, `ROCore.DigitWords, `ROCore.Discount, `ROCore.EconomicalBuffers, `ROCore.FactorialTransfer, `ROCore.Matching, `ROCore.MatchingSlopes, `ROCore.MicroAddresses, `ROCore.Operators, `ROCore.PhaseDensity, `ROCore.PhaseLocal, `ROCore.PhaseMass, `ROCore.PhaseProduct, `ROCore.PhaseTable, `ROCore.PhaseTheorem, `ROCore.PrivateCoordinates, `ROCore.Recovery, `ROCore.Singer, `ROCore.Specialization, `ROCore.TagFibers, `ROCore.TagWords, `ROCore.Transfer, `ROCore.Universal, `ROCore.UniversalLaw, `Deficit, `Progressions, `Bounds, `TruncatedSums, `Interval, `TruncatedSums.AuditBridge]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let full ← importModules #[{ module := `TruncatedSums.AuditBridge }, {module := `Interval}] {} 0
  let mut external : NameSet := {}
  let mut payload : Std.HashMap Name ConstantInfo := {}
  let mut skip := 0
  for m in project do
    let some i := full.getModuleIdx? m | throw (IO.userError s!"missing {m}")
    let data := full.header.moduleData[i.toNat]!
    for imp in data.imports do
      if !project.contains imp.module then external := external.insert imp.module
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then skip := skip + 1
      payload := payload.insert ci.name ci
    IO.println s!"source {m} {data.constants.size}"
  let imports := external.toList.toArray.map fun n => ({module := n} : Import)
  let base ← importModules imports {} 0
  for m in project do
    if (base.getModuleIdx? m).isSome then throw (IO.userError s!"project module leaked into base {m}")
  let mut additions : Std.HashMap Name ConstantInfo := {}
  for (n,ci) in payload do
    if !base.contains n then additions := additions.insert n ci
  IO.println s!"project modules {project.length}, declarations {payload.size}, unsafe or partial {skip}, new {additions.size}"
  let rebuilt ← Lean.Environment.replay additions base
  for n in [`Truncated.erdos_819, `Truncated.attained, `Truncated.interval_implies_sharp,
            `Truncated.limit_half, `Truncated.lift_progressions, `E819.seed, `Review819.intended] do
    if base.contains n || !rebuilt.contains n then throw (IO.userError s!"missing replay {n}")
    let some (.thmInfo t) := rebuilt.find? n | throw (IO.userError s!"not a theorem {n}")
    let some (.thmInfo f) := full.find? n | throw (IO.userError s!"not found {n}")
    unless t.type == f.type do throw (IO.userError s!"type discrepancy {n}")
    IO.println s!"replayed {n}"
  IO.println "Kernel replay passed."
