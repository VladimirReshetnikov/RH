import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingRankReading
import IPRADerivations.Foundations.StandardModel.StandardNumeralEvaluation

/-!
# Closed numeral instances of the marked rank formula

The standard-model evaluator and the evaluator used by the object
numeral proofs agree on each PR term. This permits a numeral instance
of the marked rank formula to be proved by finite computation.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalMarkedRankNumerals

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (value)
open LeanProofs.ConciseIPRA.PTm (succ)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalRankNullityCriterion (rank)
open TerminalFillingPolynomialRows (coefficientTable commonHorizon)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingDiagramGrid (increasingPolynomials markedFullRank)
open TerminalFillingProductAction (retainedFillingCount)

open scoped Fm

set_option autoImplicit false

variable {k : ℕ}

theorem term_value_eq_ev (t : PTm k) (e : Fin k → ℕ) : termValue t e = PTm.ev e t :=
  LeanProofs.IPRA.Foundations.StandardNumeralEvaluation.term_value_eq_ev t e

/-- Equality at a fixed valuation gives an object derivation of the
closed substitution by those numerals. -/
theorem prove_eq_at_numerals (s t : PTm k) (e : Fin k → ℕ) (h : termValue s e = termValue t e) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Syn.subst (fun i => num (e i)) s ≐ Syn.subst (fun i => num (e i)) t :=
  LeanProofs.IPRA.Foundations.StandardNumeralEvaluation.prove_eq_at_numerals s t e h

theorem prove_marked_full_rank_at_numerals (D P b d count : PTm k) (e : Fin k → ℕ)
    (h : naturalTerms.Holds (markedFullRank D P b d count) e) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] (markedFullRank D P b d count).subst (fun i => num (e i)) := by
  let F := diagramPolynomials D P d count
  let H := commonHorizon (increasingPolynomials D d) F b d (retainedFillingCount D d) count
  let R := rank (transpose (coefficientTable F b d count H) count (succ H)) (succ H) count
  change termValue R e = termValue count e at h
  exact prove_eq_at_numerals R count e h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalMarkedRankNumerals
