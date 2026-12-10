import Lean

/-!
# Axiom audit command

Defines `allowedAxioms` and the `#ipra_axiom_audit` command so that both the full library audit
(`IPRADerivations.Checks.Axioms`) and targeted leaf audits can check that every imported
`IPRADerivations.*` declaration depends only on Lean's standard axioms `propext`, `Quot.sound`,
and `Classical.choice`.
-/

namespace LeanProofs.IPRA.Checks

open Lean Elab Command

/-- The axioms a declaration of the library may depend on. -/
def allowedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- `#ipra_axiom_audit` checks every declaration of the modules `IPRADerivations.*`. -/
elab "#ipra_axiom_audit" : command => do
  let env ← getEnv
  let ours := env.constants.map₁.fold (init := (#[] : Array Name)) fun acc c _ =>
    match env.getModuleIdxFor? c with
    | some i => if (`IPRADerivations).isPrefixOf env.header.moduleNames[i.toNat]! then acc.push c else acc
    | none => acc
  let mut used : NameSet := {}
  let mut offenders : Array Name := #[]
  for c in ours do
    let axs ← collectAxioms c
    used := axs.foldl (·.insert ·) used
    unless axs.all (allowedAxioms.contains ·) do offenders := offenders.push c
  let usedList := used.toArray.qsort Name.lt
  if offenders.isEmpty then
    logInfo m!"axiom audit: {ours.size} declarations of IPRADerivations; axioms used: {usedList}"
  else
    throwError "axiom audit failed: {offenders.size} declarations depend on an axiom other than {allowedAxioms}, \
      among them {(offenders.qsort Name.lt).toList.take 40}; all axioms used: {usedList}"

end LeanProofs.IPRA.Checks
