import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChangeDerivative

/-! Read a term of the changed row at the original filling horizon, with its signed coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)
open TerminalSourceFamilyTable (horizon)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open RationalIntegerNormalization (normalize)
open RationalFiniteFubini (subst_row subst_column)
open TerminalJetChain (column_pair pairing pushes pullback_at adjoint_scale covariant)
open TerminalJetChain (pulls value_eq)
open TerminalFillingTraceLabelCounts (traceHeightSum degreeCounts)
open TerminalJetDivisibility (coordinates factorialTerms coefficient)
open TerminalFillingKronecker (totalDegree)
open GaussianRationalHorner (qzero)
open RationalSupMetric (rowDenominator)
open TerminalJetDivisibility (coordinates_at subst_coefficient)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalAlgebra (multiply_associative multiply_commutative)
open RationalSignedCommonDenominator (represented_normalize)
open TerminalJetExponential (rationalJet rational_body_at)
open RationalArithmetic (multiply_guard)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode sequence_length)
open TerminalFillingPolynomialProduct (fillingHorizon)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1) (A : PTm 2) (s d U : PTm 1) (G : PTm 2)

theorem changed_summand (i v : PTm 1) (hv : Γ ⊢[PRAAx] lt v a.fullWords) :
    let F := inst2 A v (var 0 : PTm 1)
    Γ ⊢[PRAAx] inst2 (GaussianRationalFubini.rowBody
      (TerminalJetChain.second (a.rawJets A s d U G) a.pivotMatrix)) v (pairT i (var 0)) ≐
        multiply (fstT (changeProduct a.records a.Q a.base a.fullBase i v))
          (rowJet A s d U G v (succ (fillingHorizon F (succ d) s)) (var 0)) := by
  intro F
  refine (GaussianRationalFubini.row_entry _ _ _ _).eqTrans ?_
  rw [TerminalJetChain.second_at,a.pivot_at]
  exact multiply_congr (.eqRefl _) (a.raw_at A s d U G v hv)

#print axioms changed_summand

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
