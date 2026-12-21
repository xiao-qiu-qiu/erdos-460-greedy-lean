import GreedyPublic

open Lean

set_option pp.proofs false
set_option pp.funBinderTypes true
set_option pp.fullNames true
set_option maxHeartbeats 0

#check Erdos460.oscillation
#print axioms Erdos460.oscillation
#check Erdos460.greedy_loss
#print axioms Erdos460.greedy_loss

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules : Array Name := #[
    `GreedyDefs,
    `GreedyScan,
    `GreedyWeights,
    `GreedyPeaks,
    `GreedyNeighbor,
    `GreedyBranch,
    `GreedySquares,
    `GreedySift,
    `GreedyRows,
    `GreedyLayer,
    `GreedyCutoff,
    `GreedyModulus,
    `GreedyOwner,
    `GreedySparse,
    `GreedyShift,
    `GreedyEarly,
    `GreedyMean,
    `GreedyMass,
    `GreedyExchange,
    `GreedyTail,
    `Erdos460,
    `GreedyFront,
    `GreedySwap,
    `GreedySecond,
    `GreedyAlign,
    `GreedyParity,
    `GreedyBill,
    `GreedyMiddle,
    `GreedySharp,
    `GreedyGain,
    `GreedyPublicTroughs,
    `GreedyPhase,
    `GreedyStability,
    `GreedyPool,
    `GreedyEven,
    `GreedyExact,
    `GreedyPublic]
  let mut found : NameSet := {}
  let mut count : Nat := 0
  let mut decls : Nat := 0
  let mut proofs : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless modules.contains mod do continue
    count := count + 1
    for info in data.constants do
      if let .axiomInfo _ := info then throwError "Postulate {info.name}"
      let deps ← collectAxioms info.name
      for ax in deps do
        unless allowed.contains ax do throwError "{info.name} uses {ax}"
        found := found.insert ax
      logInfo m!"Declaration {mod} {info.name} {deps}"
      decls := decls + 1
      if info.isTheorem then proofs := proofs + 1
    logInfo m!"Audited {mod} ({data.constants.size} declarations)"
  unless count == modules.size do throwError "Missing local modules"
  logInfo m!"{count} modules, {decls} declarations, {proofs} theorems"
  logInfo m!"Axiom union {found.toList}"
  for name in [``Erdos460.oscillation, ``Erdos460.greedy_loss] do
    let some (.thmInfo info) := env.find? name | throwError "Missing theorem {name}"
    unless info.levelParams.isEmpty do throwError "Universe parameters on {name}"
    let used := info.type.getUsedConstants
    for c in used do
      let some idx := env.getModuleIdxFor? c | throwError "Unknown constant {c}"
      let mod := env.header.moduleNames[idx.toNat]!
      unless #[`Init, `Lean, `Std, `Mathlib].any (·.isPrefixOf mod) do
        throwError "{name} mentions {c} from {mod} in its statement"
    logInfo m!"Native type {name} ({used.size} constants) {used.toList}"
