import Lean
import GreatWorkLean
open Lean Elab Command

-- Every public theorem across all GreatWorkLean modules, with its axioms,
-- plus an exact comparison tag separating user theorems from Lean compiler boilerplate.
private def isBoilerplateThm (env : Environment) (n : Name) : Bool :=
  env.isProjectionFn n ||
    let s := n.toString
    s.endsWith ".inj" || s.endsWith ".injEq" || s.endsWith ".sizeOf_spec" ||
      s.endsWith ".brecOn" || s.endsWith ".brecOn.eq" || s.endsWith ".eq_def" ||
      s.endsWith ".ofNat_ctorIdx"

run_cmd liftTermElabM do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut bad : Array Name := #[]
  let mut userNames : Array Name := #[]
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
    if isBoilerplateThm env n then
      logInfo m!"BOILERPLATE {n} : {ax.toList}"
    else
      userNames := userNames.push n
      logInfo m!"USER {n} : {ax.toList}"
  logInfo m!"USER_TOTAL {userNames.size} ENV_TOTAL {sorted.size} BAD {bad.size} {bad.toList}"
