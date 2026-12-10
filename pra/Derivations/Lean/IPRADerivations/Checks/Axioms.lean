import IPRADerivations
import IPRADerivations.Checks.AxiomCommand

/-!
# Axiom audit

Every declaration of the library is checked: each constant declared in a module `IPRADerivations.*`, whatever its
namespace, may depend only on Lean's standard axioms `propext`, `Quot.sound` and `Classical.choice`. In particular
no derivation depends on `sorryAx`, and none on an axiom declared in the library. The axioms of a declaration are
those reported by `#print axioms` (`Lean.collectAxioms`). The check fails the build and names the offending
declarations otherwise. Nothing has to be registered here when a theorem is added.
-/

#ipra_axiom_audit
