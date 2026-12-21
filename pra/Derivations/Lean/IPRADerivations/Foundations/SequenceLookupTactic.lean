import IPRADerivations.Foundations.MasterCertificate
import IPRADerivations.Core.EvalTactics

/-! # Reading entries of coded sequences -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations

open MasterCertificate (sequence_decode)

/-- `ipra_seq hi [body, subst_f]` decodes the entry on the left of an
iPRA equality. The goal determines the sequence, parameter, length and
index. Supply the index bound `hi` and any definitions or substitution
lemmas needed by `ipra_eval!`. Use `with [h]` for a parameter known to
equal a pair. Any remaining equality becomes the next goal. -/
syntax "ipra_seq " term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  (" with " "[" term,* "]")? : tactic

macro_rules
  | `(tactic| ipra_seq $hi $[[$ls,*]]? $[with [$es,*]]?) =>
    `(tactic| (
      refine (sequence_decode _ ?_).eqTrans ?_
      · exact $hi
      ipra_eval! $[[$ls,*]]? $[with [$es,*]]?))

end LeanProofs.IPRA.Foundations
