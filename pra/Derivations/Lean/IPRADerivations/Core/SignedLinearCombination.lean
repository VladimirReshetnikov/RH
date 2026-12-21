import IPRADerivations.Core.LinearCombination

set_option autoImplicit false

namespace LeanProofs.IPRA

open Lean

-- Preserve scalar coefficients and translate just the equation leaves.
private partial def liftSignedCertificate (e : Term) : MacroM Term := do
  match e with
  | `($a + $b) => `($(← liftSignedCertificate a) + $(← liftSignedCertificate b))
  | `($a - $b) => `($(← liftSignedCertificate a) - $(← liftSignedCertificate b))
  | `(-$a) => `(-$(← liftSignedCertificate a))
  | `($c * $a) => `($c * $(← liftSignedCertificate a))
  | `(($a)) => liftSignedCertificate a
  | _ => `(ZT.toZ_eq $e)

/-- `ipra_zlc h - 2 * g` runs `ipra_lc` on a combination of `ZT.eq` proofs.
Use the optional simp list to unfold local definitions as in `ipra_lc`. -/
syntax "ipra_zlc" (" [" Lean.Parser.Tactic.simpLemma,* "]")? ppSpace colGt term : tactic

macro_rules
  | `(tactic| ipra_zlc $[[$ls,*]]? $e:term) => do
    let cert ← liftSignedCertificate e
    `(tactic| ipra_lc $[[$ls,*]]? $cert:term)

end LeanProofs.IPRA
