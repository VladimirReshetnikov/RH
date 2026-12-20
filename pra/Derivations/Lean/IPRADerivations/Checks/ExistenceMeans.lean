import IPRADerivations.Core.Evaluation
import IPRADerivations.Foundations.BoundedDecision
import IPRADerivations.Foundations.ModelCompleteness
import IPRADerivations.Foundations.Henkin.Threshold
import IPRADerivations.Foundations.NegativeTranslation
import IPRADerivations.Foundations.StandardModel.StandardBoundedNumerals
import IPRADerivations.Foundations.StandardModel.StandardNumeralEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryDerivability
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryModelDerivability
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.HypothesisModelDerivability
import IPRADerivations.Foundations.MaximalContexts.Closure
import IPRADerivations.Checks.AxiomCommand

/-!
# Axiom audit of the means by which a derivation is shown to exist

The judgment `Γ ⊢[PRAAx] φ` is a proposition. Several methods can establish it.
These include negative translation from classical PRA, truth at numerals,
bounded case distinction, maximal consistent extensions, compactness for
directed bounds, and truth in every countable model. This file also checks
their applications to `RiemannIPRA.RH`, `RiemannIPRA.GRH` and `RiemannIPRA.ERH`.

The audit covers every declaration of each loaded library module. It permits
only `propext`, `Quot.sound` and `Classical.choice`. Run this small audit with

    lake build +IPRADerivations.Checks.ExistenceMeans

The analytic criteria for RH require the full library audit in `Checks/Axioms.lean`.

The `#print axioms` lines below repeat, for reading, the result for the theorem behind each means.
The first seven are constructive; the maximal extension and the model theorem use choice.
-/

open LeanProofs.IPRA LeanProofs.IPRA.Foundations LeanProofs.IPRA.AnalyticNumberTheory.GRH

#ipra_axiom_audit

-- The number of library modules audited. It is printed, not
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
#print axioms MaximalContexts.extend
#print axioms MaximalContexts.of_maximal
#print axioms MaximalContexts.decide_formula
#print axioms MaximalContexts.close
-- Henkin witnesses and compactness for directed bounds.
#print axioms ModelCompleteness.henkin_extend
#print axioms ModelCompleteness.modelOfHenkin_realized
#print axioms Henkin.uniform
#print axioms Henkin.threshold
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
