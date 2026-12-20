import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorCoefficientTable
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorComputedApproximation

/-!
# Reading the finite quartic Taylor coefficient table

The original Horner fold interprets the table in the centered variable.
Adding the report's anchor to the query gives the same value as the
shifted computed approximation.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorTableReading

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (evaluate)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardGaussian (readGaussian readGaussian_congr)
open StandardGaussianFiniteFolds (bufferPolynomial read_evaluate)
open GaussianGridRootBudget (eval_shifted_eq_eval_centered)
open QuarticTaylorCoefficientTable
open QuarticTaylorCoefficientError (computedCoefficient)
open QuarticTaylorCoefficientProgram (scheduledCoefficientF)
open QuarticTaylorApproximation (anchor terms)
open QuarticTaylorComputedApproximation (computedApproximant coefficientPrecision)
open FiniteCauchyApproximation (shifted)
open scoped Fm

variable {n : ℕ}

/-- Every actual stored entry reads as the computed coefficient of its
displayed degree. -/
theorem read_entry (N m J s i : PTm n) (e : Fin n → ℕ) (hi : termValue i e < termValue N e) :
    readGaussian (entry (table N m J s) i) e =
      computedCoefficient (termValue m e) (termValue J e) (termValue s e)
        (termValue N e-(termValue i e+1)) :=
  GaussianTaylorRows.read_entry scheduledCoefficientF N m J s i e hi

/-- The standard polynomial of the actual table has the intended
coefficient of each retained degree, with no positive-degree reversal. -/
theorem bufferPolynomial_eq (N m J s : PTm n) (e : Fin n → ℕ) :
    bufferPolynomial (table N m J s) e =
      shifted (computedCoefficient (termValue m e) (termValue J e) (termValue s e))
        0 (termValue N e) :=
  GaussianTaylorRows.bufferPolynomial_eq scheduledCoefficientF N m J s e

/-- The actual PR4 table output, evaluated with the existing Horner
program on a centered input. -/
theorem read_compiled_evaluation (N m J s x : PTm n) (e : Fin n → ℕ) :
    readGaussian (evaluate (ConciseIPRA.PTm.app tableF ![N,m,J,s]) x) e =
      (shifted (computedCoefficient (termValue m e) (termValue J e) (termValue s e))
        0 (termValue N e)).eval (readGaussian x e) := by
  have h : ([] : List (Fm PTm n)) ⊢[PRAAx]
      evaluate (ConciseIPRA.PTm.app tableF ![N,m,J,s]) x ≐ evaluate (table N m J s) x := by
    ipra_congr (evaluate (var 0) (var 1) : PTm 2) with [table_at N m J s,.eqRefl _]
  rw [readGaussian_congr e h,read_evaluate,bufferPolynomial_eq]

/-- At the checked Taylor degree and precision the literal table's
Horner evaluation is the computed approximant at the uncentered point. -/
theorem read_computed_approximant (N m J s k x : PTm n) (e : Fin n → ℕ)
    (hN : termValue N e = terms (4*termValue m e+1) (termValue J e) (termValue k e))
    (hs : termValue s e = coefficientPrecision (4*termValue m e+1) (termValue J e) (termValue k e)) :
    readGaussian (evaluate (ConciseIPRA.PTm.app tableF ![N,m,J,s]) x) e =
      (computedApproximant (termValue m e) (termValue J e) (termValue k e)).eval
        (readGaussian x e+(anchor (termValue J e) : ℂ)) := by
  rw [read_compiled_evaluation,hN,hs,computedApproximant,
    eval_shifted_eq_eval_centered _ (anchor (termValue J e) : ℂ),add_sub_cancel_right]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorTableReading
