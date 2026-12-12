import Lean
import TruncatedSums

/-! A read-only diagnostic, outside the proof modules. Report the declarations
reachable through types, proof terms and recursor rules. Check the three
standard axioms and the origin of the sole finite input. -/
open Lean Elab Command

private def visitExpr (e : Expr) (s : NameSet) : NameSet :=
  e.getUsedConstantsAsSet ++ s

private def children (ci : ConstantInfo) : NameSet := Id.run do
  let mut ds := visitExpr ci.type {}
  if let some v := ci.value? true then ds := visitExpr v ds
  match ci with
  | .inductInfo i => for n in i.all ++ i.ctors do ds := ds.insert n
  | .ctorInfo c => ds := ds.insert c.induct
  | .recInfo r =>
      for n in r.all do ds := ds.insert n
      for rule in r.rules do ds := visitExpr rule.rhs (ds.insert rule.ctor)
  | _ => pure ()
  return ds

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut queue := [`Truncated.erdos_819]
  let mut found : Std.HashSet Name := {}
  let mut ax : List Name := []
  let mut own := 0
  while !queue.isEmpty do
    let n := queue.head!
    queue := queue.tail!
    if found.contains n then continue
    found := found.insert n
    let some info := env.find? n | throwError "undeclared dependency {n}"
    if info.isUnsafe || info.isPartial then throwError "unsafe or partial dependency {n}"
    if let .axiomInfo _ := info then
      unless [`propext,`Classical.choice,`Quot.sound].contains n do
        throwError "unapproved axiom {n}"
      ax := n :: ax
    if (`Truncated).isPrefixOf n then own := own + 1
    for m in children info do
      if !found.contains m then queue := m :: queue
  unless ax.length == 3 && found.contains `E819.seed &&
      found.contains `Truncated.loss_mono && found.contains `Truncated.decode do
    throwError "unexpected proof closure"
  for n in [`E819.limit_f, `E819.all_scales, `E819.from_seed, `E819.upper, `E819.readout,
      `Truncated.from_oversized, `sorryAx] do
    if found.contains n then throwError "disallowed dependency {n}"
  logInfo m!"Verified dependency closure of {found.size} declarations, including {own} in Truncated."
  logInfo m!"Axioms {ax}. Finite input, decoding and thinning present. No external endpoint used."

