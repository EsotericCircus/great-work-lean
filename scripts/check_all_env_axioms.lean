import Lean
import GreatWorkLean
open Lean Elab Command

-- Every public theorem across all GreatWorkLean modules, with its axioms.
run_cmd liftTermElabM do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut bad : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let .thmInfo _ := ci then
      if let some i := env.getModuleIdxFor? n then
        let m := env.header.moduleNames[i.toNat]!
        if (`GreatWorkLean).isPrefixOf m && !n.isInternalDetail && !isPrivateName n
            && !(← Meta.isEqnThm n) then
          names := names.push n
  let sorted := names.qsort (fun a b => a.toString < b.toString)
  for n in sorted do
    let ax ← collectAxioms n
    unless ax.all (fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound) do
      bad := bad.push n
    logInfo m!"{n} : {ax.toList}"
  logInfo m!"TOTAL {sorted.size} BAD {bad.size} {bad.toList}"
