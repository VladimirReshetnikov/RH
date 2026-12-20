import IPRADerivations.Foundations.BoundedInduction

/-!
# Bounded induction in isolation

Keep this import separate from the combined tactic tests. The lightweight
import must leave ordinary local identifiers and integer projections alone.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Checks.BoundedInductionImports

open_ipra

private def reflexive {n : ℕ} (x : PTm n) := x ≐ x
ipra_bounded reflexive (x) as reflexiveCode reflexive_formula

-- The command's contextual keyword must still work as a binder name.
private example {n : ℕ} (as : PTm n) : reflexive as = (as ≐ as) := rfl

-- Rewriting projections back to a substituted integer would loop here.
private example {n m : ℕ} (σ : Fin n → PTm m) (u : ZT n) :
    Syn.subst σ u.pos + Syn.subst σ u.neg = (u.subst σ).pos + (u.subst σ).neg := by
  simp [ZT.subst]

end LeanProofs.IPRA.Checks.BoundedInductionImports
