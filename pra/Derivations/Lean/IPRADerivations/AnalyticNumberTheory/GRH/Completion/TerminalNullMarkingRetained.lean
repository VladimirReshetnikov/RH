import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkingEvaluation

/-! The signed combination of the marked evaluations is the original
retained filling polynomial at its own horizon, including every zero slot. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open TerminalFillingPolynomialRows (degree_le_common_left)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open GaussianPolynomialDeterminantTerms (cell subst_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : Family n)

def retainedFilling (i : PTm n) := entry (increasingPolynomials a.diagram a.count) i

def retainedVector (q F W i : PTm n) :=
  polynomialVector q F W
    (fillingPolynomial (retainedFilling a i) a.radix a.count)
    (fillingHorizon (retainedFilling a i) a.radix a.count)

def retainedRow (q i : PTm n) :=
  combinedRow q (basisWeights q a.basisChange i a.size) a.coefficients a.allCoefficients
    a.size a.extent i

theorem retained_horizon (i : PTm n) (hi : Γ ⊢[PRAAx] lt i a.retained) :
    Γ ⊢[PRAAx] le (fillingHorizon (retainedFilling a i) a.radix a.count) a.horizon :=
  degree_le_common_left (increasingPolynomials a.diagram a.count)
    (diagramPolynomials a.diagram a.marking a.count a.size) a.radix a.count a.retained a.size i hi

theorem retained_evaluation (p F S H J i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (fit : Γ ⊢[PRAAx] le (a.fieldDegree p J) F) (hi : Γ ⊢[PRAAx] lt i a.retained)
    (eq : Γ ⊢[PRAAx] retainedRow a (pw p (succ H)) i) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] retainedVector a q F (pw p J) i ≐ evaluateRows p F S H J a.radix a.extent
      (basisWeights q a.basisChange i a.size) a.coefficients a.size a.extent :=
  (evaluate_table_row p F S H J a.radix a.extent (increasingPolynomials a.diagram a.count)
    a.count a.retained a.horizon i hp (Common.one_le_succ _) a.extent_bound fit hi
    (retained_horizon a i hi)).eqSymm.eqTrans
      (row_of_combination _ _ _ _ _ _ _ _ _ _ _ _ a.retained _ hp (Common.one_le_succ _)
        a.extent_bound fit eq)

#print axioms retained_horizon
#print axioms retained_evaluation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
