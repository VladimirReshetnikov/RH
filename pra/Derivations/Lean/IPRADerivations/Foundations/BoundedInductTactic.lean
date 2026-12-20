import IPRADerivations.Core.InductTactics
import IPRADerivations.Foundations.BoundedInduction

/-!
# Bounded and quantifier-free induction tactics

This import keeps both tactic families available to existing clients.
For bounded induction alone, import `IPRADerivations.Foundations.BoundedInduction`.
It avoids installing the extra parser and simplification rules of
`Core.InductTactics` in downstream modules.
-/
