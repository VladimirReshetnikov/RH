import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChangeAction

/-! The changed derivative row and its natural unpadded retained-word entries. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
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

def rawJets :=
  applyRows (jetFunctional d U G) (fillingMatrix A s d) (commonWidth A s d a.fullWords)

def changedRow :=
  changeJets a.pivotMatrix (fillingMatrix A s d) (jetFunctional d U G) a.words a.fullWords
    (commonWidth A s d a.fullWords)

theorem changed_at (i : PTm 1) (hi : Γ ⊢[PRAAx] lt i a.words) :
    Γ ⊢[PRAAx] entry (a.changedRow A s d U G) i ≐
      RationalFiniteFubini.row (TerminalJetChain.second (a.rawJets A s d U G) a.pivotMatrix)
        i a.fullWords (var 0) :=
  action_table_at _ _ _ _ _ hi

theorem raw_at (v : PTm 1) (hv : Γ ⊢[PRAAx] lt v a.fullWords) :
    let F := inst2 A v (var 0 : PTm 1)
    Γ ⊢[PRAAx] inst2 (a.rawJets A s d U G) v (var 0) ≐
      rowJet A s d U G v (succ (fillingHorizon F (succ d) s)) (var 0) := by
  intro F
  let c := factorialTerms (TerminalJetDivisibility.exponents d U) U
  let J := commonWidth A s d a.fullWords
  have width := width_covered A s d a.fullWords v hv
  have tail := jet_tail (Γ := Γ) F s d c G (monus J (succ (fillingHorizon F (succ d) s)))
    (var 0 : PTm 1)
  simp only [jetWidth,slot_inst] at tail
  have h := row_jet_value (Γ := Γ) A s d U G v J (var 0 : PTm 1)
  unfold rawJets
  rw [apply_rows_at,slot_inst]
  rw [slot_inst] at h
  exact h.eqTrans ((RationalSumSegments.sum_congr _ (eq_add_of_le width) (.eqRefl _)).eqTrans tail)

#print axioms changed_at
#print axioms raw_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
