import IPRADerivations.Core.Evaluation
import IPRADerivations.Foundations.BoundedDecision
import IPRADerivations.Foundations.ModelCompleteness
import IPRADerivations.Foundations.NegativeTranslation
import IPRADerivations.Foundations.StandardModel.StandardBoundedNumerals
import IPRADerivations.Foundations.StandardModel.StandardNumeralEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryDerivability
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryModelDerivability
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HypothesisModelDerivability
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalConsistentContext
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalMaximalContext
import IPRADerivations.Checks.AxiomCommand

/-!
# Axiom audit of the means by which a derivation is shown to exist

The judgment `Γ ⊢[PRAAx] φ` is a proposition, and the reductions of the RH milestone pass to it
from weaker-looking statements by a small number of general means: a derivation in classical PRA
(the negative translation), truth at numerals and bounded case distinction, a maximal consistent
extension of a context, and truth in every countable model. This file imports exactly the modules
that state those means and the modules that apply them to the sentences `RiemannIPRA.RH`,
`RiemannIPRA.GRH` and `RiemannIPRA.ERH`, and
audits every declaration of every module so loaded: each may depend only on `propext`,
`Quot.sound` and `Classical.choice`.

The modules loaded are about fifty, against more than fifteen thousand for the whole library, so
this audit builds in minutes and does not need the rest of the library:

    lake build +IPRADerivations.Checks.ExistenceMeans

What it does not cover. It audits no criterion for RH: every statement that returns the judgment
for `RiemannIPRA.RH` from analytic hypotheses lives in a module whose import closure has thousands
of modules. Those are audited by `Checks/Axioms.lean`, which needs the whole library. Nothing here
proves an analytic statement.

The `#print axioms` lines below repeat, for reading, the result for the theorem behind each means.
The first seven are constructive; the maximal extension and the model theorem use choice.
-/

open LeanProofs.IPRA LeanProofs.IPRA.Foundations LeanProofs.IPRA.AnalyticNumberTheory.GRH

#ipra_axiom_audit

-- The number of library modules audited (48 when this was last edited). It is printed, not
-- checked, so that a new import in one of the modules above does not fail this file.
open Lean in
#eval show CoreM Unit from do
  let n := ((← getEnv).header.moduleNames.filter fun m =>
    m.getRoot == `IPRADerivations && !(`IPRADerivations.Checks).isPrefixOf m).size
  IO.println s!"library modules audited: {n}"

-- Truth at numerals and bounded case distinction.
#print axioms LeanProofs.IPRA.eval_eq
#print axioms StandardNumeralEvaluation.prove_eq_at_numerals
#print axioms BoundedDecision.bounded_decide
-- Classical PRA: the negative translation and its two conservation statements.
#print axioms NegativeTranslation.proof_translation
#print axioms NegativeTranslation.qf_conservative
#print axioms NegativeTranslation.retained_transfer
-- The RH sentence: derivable exactly when true in the standard model and classically derivable
-- from some numeral on.
#print axioms OrdinaryDerivability.derivable_iff
-- Bounded formulas at numerals.
#print axioms StandardBoundedNumerals.prove_bounded_at_numerals
-- A maximal consistent extension of a context.
#print axioms TerminalContext.extend
#print axioms TerminalContext.of_maximal
#print axioms TerminalContext.decide_formula
#print axioms TerminalContext.close
-- Truth in every countable model.
#print axioms ModelCompleteness.pra_of_models
#print axioms ModelCompleteness.pra_of_models_open
#print axioms ModelCompleteness.pra_of_nonstandard_and_standard
-- The RH sentence: derivable exactly when true in every countable model.
#print axioms OrdinaryModelDerivability.derivable_iff_models
#print axioms OrdinaryModelDerivability.derivable_iff_nonstandard
-- Any retained sentence, and the GRH and ERH sentences: derivable exactly when true in every
-- countable model.
#print axioms HypothesisModelDerivability.derivable_iff
#print axioms HypothesisModelDerivability.derivable_iff_open
#print axioms HypothesisModelDerivability.grh_iff_models
#print axioms HypothesisModelDerivability.erh_iff_models
